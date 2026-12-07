package bergdb.core;

import java.io.File;
import java.io.IOException;
import java.io.RandomAccessFile;
import java.nio.ByteBuffer;
import java.nio.channels.FileChannel;
import java.nio.channels.FileLock;
import java.nio.file.Files;

import bergdb.pub.util.SyncLevel;
import bergdb.stream.AppendOnlyStream;
import bergdb.stream.FileStream;
import bergdb.stream.FileStreamIo;
import bergdb.stream.MemoryStream;

/**
 * The probe of bergdb 036-02: does a byte reach the stream after a failed read? A database
 * with a write buffer of 1 MB and a buffer time of 1 hour, so that a transaction that is not
 * synced stays in the buffer, and eviction at every chance, so that a get reads the stream.
 * It puts 2,000 keys, syncs, puts one key more (buffered), then makes a get whose read of
 * the stream fails, and counts the bytes that reach the stream after the failure; then
 * close() or stop(), and a restart on a copy of the stream. Test code; nothing of it is in
 * java/.
 *
 * <p>From the repository's root, after java/build.sh:</p>
 * <pre>
 *   mkdir -p java/build/036-02
 *   javac -d java/build/036-02 -cp java/build/bergdb.jar \
 *       items/036-todo/02-flush-after-failed-read/FlushAfterFailedRead.java
 *   java -ea -cp java/build/036-02:java/build/bergdb.jar bergdb.core.FlushAfterFailedRead
 * </pre>
 */
public class FlushAfterFailedRead {

    static final int KEYS = 2000;

    /** What fails, and how. */
    enum Fault { READ_IO, READ_UNCHECKED, READ_ERROR, READ_CORRUPT, APPEND_IO }

    /**
     * A MemoryStream whose reads or appends fail as set; counts the bytes that it takes
     * after the first failure.
     */
    static final class Probe implements AppendOnlyStream {
        final MemoryStream inner = new MemoryStream();
        volatile Fault fault = null;
        volatile long lengthAtFailure = -1;
        volatile long bytesAfter = 0;
        volatile String threadsAfter = "";

        public long getLength() { return inner.getLength(); }
        public long getFirstPos() { return inner.getFirstPos(); }

        private synchronized void failed() {
            if (lengthAtFailure < 0) lengthAtFailure = inner.getLength();
        }

        public void read(long position, byte[] dest, int destOffset, int length)
                throws IOException {
            final Fault f = fault;
            if (f == Fault.READ_IO || f == Fault.READ_UNCHECKED || f == Fault.READ_ERROR) {
                failed();
                if (f == Fault.READ_IO) throw new IOException("probe: a read fails");
                if (f == Fault.READ_UNCHECKED) throw new IllegalStateException("probe: unchecked");
                throw new Error("probe: an Error in a read");
            }
            inner.read(position, dest, destOffset, length);
            if (f == Fault.READ_CORRUPT && length > 8) {
                failed();
                dest[destOffset + length - 1] ^= 0x55;     // a checksum error
            }
        }

        public void append(byte[] source, int sourceOffset, int length) throws IOException {
            if (fault == Fault.APPEND_IO) {
                failed();
                throw new IOException("probe: an append fails");
            }
            inner.append(source, sourceOffset, length);
            synchronized (this) {
                if (lengthAtFailure >= 0) {
                    bytesAfter += length;
                    if (!threadsAfter.contains(Thread.currentThread().getName())) {
                        threadsAfter += Thread.currentThread().getName() + " ";
                    }
                }
            }
        }

        public void pretruncate(long position) throws IOException { inner.pretruncate(position); }
        public void close() throws IOException { inner.close(); }
    }

    static String key(int i) { return "/k" + (10000 + i); }

    static Db start(AppendOnlyStream s, int bufferTime) {
        DbBuilder b = Db.builder();
        b.testSetupExceptStream();
        b.stream("main", s, 1000 * 1000, bufferTime);
        Db db = b.maxNodeSize8().evictionSchedule(Eviction.Schedule.EVERY, 1).start();
        db.setStartupDistance(1000);
        return db;
    }

    static void fill(Db db) {
        for (int i = 0; i < KEYS; i += 10) {
            Trans.Builder tb = db.trans();
            for (int j = i; j < i + 10; j++) tb.put(key(j), "v" + j);
            db.execute(tb.build());
        }
    }

    static String name(Throwable e) {
        return e.getClass().getSimpleName()
                + (e.getCause() != null ? "(" + e.getCause().getClass().getSimpleName() + ")" : "");
    }

    /** One run on a Probe: 'end' 0 close(), 1 stop() and a wait for its close, then close(). */
    static void memory(Fault fault, int end) throws Exception {
        Probe s = new Probe();
        Db db = start(s, 3600 * 1000);
        fill(db);
        db.sync(SyncLevel.ORDINARY);
        db.execute(db.trans().put("/buffered", "b").build());
        final long buffered = db.internal().getMainStream().getLength() - s.getLength();
        s.fault = fault;
        String thrown = "nothing";
        try {
            if (fault == Fault.APPEND_IO) {
                db.sync(SyncLevel.ORDINARY);
            } else {
                DbUtil.get(db, key(KEYS / 2));
            }
        } catch (Throwable e) {
            thrown = name(e);
        }
        if (fault != Fault.APPEND_IO) s.fault = null;
        final long afterCall = s.bytesAfter;
        final boolean storageFailed = db.internal().storageFailed();
        if (end == 1) {
            db.stop();
            long until = System.nanoTime() + 30L * 1000 * 1000 * 1000;
            while (!db.internal().isClosed() && System.nanoTime() < until) Thread.sleep(5);
        }
        String closeThrew = "nothing";
        try {
            db.close();
        } catch (Throwable e) {
            closeThrew = name(e);
        }
        Db db2 = start(s.inner.copy(), 10);
        final String restart = DbUtil.getString(db2, "/buffered");
        db2.close();
        System.out.println(fault + (end == 1 ? ", stop()" : ", close()") + ": the call threw "
                + thrown + ", storage failed " + storageFailed + "; buffered " + buffered
                + " bytes; after the failure the stream took " + afterCall
                + " before the call returned, " + s.bytesAfter + " in all (" + s.threadsAfter.trim()
                + "); close() threw " + closeThrew + "; restart: /buffered = " + restart);
    }

    static volatile boolean failDevice = false;

    /** FileStreamIo with no forces, whose read channels fail while failDevice is set. */
    static final class FailIo extends FileStreamIo {
        protected void forceFile(File file, RandomAccessFile handle, Force why) {}
        protected void forceDirectory(File directory) {}
        protected FileChannel openRead(File file) throws IOException {
            return new FailChannel(super.openRead(file));
        }
    }

    static final class FailChannel extends FileChannel {
        private final FileChannel ch;
        FailChannel(FileChannel ch) { this.ch = ch; }
        public int read(ByteBuffer dst, long position) throws IOException {
            if (failDevice) throw new IOException("probe: the device fails a read");
            return ch.read(dst, position);
        }
        public int read(ByteBuffer dst) throws IOException { return ch.read(dst); }
        public long read(ByteBuffer[] dsts, int offset, int length) throws IOException {
            return ch.read(dsts, offset, length);
        }
        public int write(ByteBuffer src) throws IOException { return ch.write(src); }
        public long write(ByteBuffer[] srcs, int offset, int length) throws IOException {
            return ch.write(srcs, offset, length);
        }
        public int write(ByteBuffer src, long position) throws IOException {
            return ch.write(src, position);
        }
        public long position() throws IOException { return ch.position(); }
        public FileChannel position(long p) throws IOException { ch.position(p); return this; }
        public long size() throws IOException { return ch.size(); }
        public FileChannel truncate(long size) throws IOException { ch.truncate(size); return this; }
        public void force(boolean metaData) throws IOException { ch.force(metaData); }
        public long transferTo(long position, long count,
                java.nio.channels.WritableByteChannel target) throws IOException {
            return ch.transferTo(position, count, target);
        }
        public long transferFrom(java.nio.channels.ReadableByteChannel src, long position,
                long count) throws IOException {
            return ch.transferFrom(src, position, count);
        }
        public java.nio.MappedByteBuffer map(MapMode mode, long position, long size)
                throws IOException {
            return ch.map(mode, position, size);
        }
        public FileLock lock(long position, long size, boolean shared) throws IOException {
            return ch.lock(position, size, shared);
        }
        public FileLock tryLock(long position, long size, boolean shared) throws IOException {
            return ch.tryLock(position, size, shared);
        }
        protected void implCloseChannel() throws IOException { ch.close(); }
    }

    /** A stream over another whose reads fail above it while 'fault' is set. */
    static final class Above implements AppendOnlyStream {
        final AppendOnlyStream inner;
        volatile Fault fault = null;
        Above(AppendOnlyStream inner) { this.inner = inner; }
        public long getLength() { return inner.getLength(); }
        public long getFirstPos() { return inner.getFirstPos(); }
        public void read(long position, byte[] dest, int destOffset, int length)
                throws IOException {
            final Fault f = fault;
            if (f == Fault.READ_IO) throw new IOException("probe: a read fails above the stream");
            if (f == Fault.READ_UNCHECKED) throw new IllegalStateException("probe: unchecked");
            inner.read(position, dest, destOffset, length);
        }
        public void append(byte[] source, int sourceOffset, int length) throws IOException {
            inner.append(source, sourceOffset, length);
        }
        public void pretruncate(long position) throws IOException { inner.pretruncate(position); }
        public void close() throws IOException { inner.close(); }
    }

    /** One run on a FileStream: the device fails the read (null), or a layer above it. */
    static void file(Fault above) throws Exception {
        File dir = Files.createTempDirectory("bergdb-036-02").toFile();
        try {
            FileStream fs = new FileStream(dir, new FailIo());
            Above a = new Above(fs);
            Db db = start(a, 3600 * 1000);
            fill(db);
            db.sync(SyncLevel.ORDINARY);
            db.execute(db.trans().put("/buffered", "b").build());
            final long length = fs.getLength();
            final long buffered = db.internal().getMainStream().getLength() - length;
            if (above == null) failDevice = true; else a.fault = above;
            String thrown = "nothing";
            try {
                DbUtil.get(db, key(KEYS / 2));
            } catch (Throwable e) {
                thrown = name(e);
            }
            failDevice = false;
            a.fault = null;
            final long after = fs.getLength() - length;
            try {
                db.close();
            } catch (Throwable e) {
                thrown += ", close() threw " + name(e);
            }
            Db db2 = start(new FileStream(dir), 10);
            final String restart = DbUtil.getString(db2, "/buffered");
            db2.close();
            System.out.println("FileStream, " + (above == null ? "the device fails the read"
                    : above + " above FileStream") + ": the call threw " + thrown + "; buffered "
                    + buffered + " bytes; FileStream took " + after + " after the failure;"
                    + " restart: /buffered = " + restart);
        } finally {
            for (File f : dir.listFiles()) f.delete();
            dir.delete();
        }
    }

    /** A get fails beside a writer of 90 KB records (buffer time 50 ms), in 'runs' runs. */
    static void beside(int runs) throws Exception {
        int with = 0;
        long most = 0;
        for (int r = 0; r < runs; r++) {
            final Probe s = new Probe();
            final Db db = start(s, 50);
            fill(db);
            db.sync(SyncLevel.ORDINARY);
            final byte[] v = new byte[90 * 1000];
            Thread w = new Thread() {
                public void run() {
                    try {
                        for (int i = 0; i < 400; i++) {
                            v[0] = (byte) i;
                            db.execute(db.trans().put("/big" + (i % 7), v).build());
                        }
                    } catch (Throwable e) {
                        // The database has failed; the writer ends.
                    }
                }
            };
            w.start();
            Thread.sleep(5 + (r * 7) % 40);
            s.fault = Fault.READ_IO;
            try {
                DbUtil.get(db, key((r * 13) % KEYS));
            } catch (Throwable e) {
                // Expected: DbFailedException.
            }
            s.fault = null;
            w.join();
            try {
                db.close();
            } catch (Throwable e) {
                // Reported before.
            }
            if (s.bytesAfter > 0) with++;
            most = Math.max(most, s.bytesAfter);
            Db db2 = start(s.inner.copy(), 10);
            db2.close();
        }
        System.out.println("A get fails beside a writer, " + runs + " runs: in " + with
                + " the stream took bytes after the failure, at most " + most
                + "; every restart started");
    }

    public static void main(String[] args) throws Exception {
        for (Fault f : Fault.values()) {
            memory(f, 0);
        }
        memory(Fault.READ_IO, 1);
        file(null);
        file(Fault.READ_IO);
        file(Fault.READ_UNCHECKED);
        beside(30);
    }
}
