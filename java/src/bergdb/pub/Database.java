package bergdb.pub;

import bergdb.pub.util.DbException;
import bergdb.pub.util.DbFailedException;
import bergdb.pub.util.IllegalDbStateException;
import bergdb.pub.util.Job;
import bergdb.pub.util.SyncLevel;

/**
 * <p>A started BergDB database, which {@link DatabaseBuilder#start()} gives: its connections
 * read and write (connection(), newConnection()), its settings and maintenance apply to the
 * whole database, and stop() or close() ends it. What concerns the whole API is in the
 * package's guide: {@linkplain bergdb.pub##threads Threads},
 * {@linkplain bergdb.pub##errors Errors}, {@linkplain bergdb.pub##durability What a crash
 * keeps} (with the write buffer and the buffer time), {@linkplain bergdb.pub##files The files
 * and the directory} (with a backup of a running database and a full disk), and
 * {@linkplain bergdb.pub##interrupts Interrupts}.</p>
 * 
 * <p><b>Stop or close each Database</b> that is started, as close() for a file or a socket:
 * nothing else stops it, not even the garbage collector (bergdb 005-55). A Database that is
 * not stopped keeps its storage threads, its open files, its write buffer and its memory
 * until the JVM exits. What it has committed is still written within the buffer time (the
 * package's {@linkplain bergdb.pub##durability What a crash keeps}), as
 * after any commit; at the exit of the JVM, what is buffered and not yet written is lost, as
 * in a crash, which the database tolerates. stop() returns at once; close() waits until the
 * database is closed. Database is AutoCloseable (bergdb 005-59), so a try-with-resources
 * block closes it when the block ends, also when the block throws:</p>
 * <pre>
 * try (Database db = Factory.database().memory().start()) {
 *     db.connection().put("/a.txt", "Hello world!");
 * }
 * </pre>
 *
 * <p><b>What a started database holds</b> (bergdb 026-07; 020-24-10, U10-2). From its start
 * until it closes, a database holds one thread, three open files (a file database) and its
 * write buffer. The buffer is 64 KiB of heap at the start, whatever the database's data,
 * startup distance and cache budget. It grows with the write rate, up to 10 MB, when writes
 * come faster than the storage takes them, and shrinks back to 64 KiB after 2 seconds with
 * nothing to write. So a small started database holds about 0.7 MB of heap (a file database;
 * a memory database about 1.7 MB, its stream included), and up to 10 MB more while it writes
 * fast. A closed database releases its buffer (close()). The heap that the rest of the
 * database needs: setStartupDistanceInMb() and DatabaseBuilder.cacheSizeInMb().</p>
 *
 * <p><b>Settings.</b> A setting that changes the stream's bytes, the retain duration and the
 * startup distance, is kept in the stream: its call commits a small transaction of the
 * database's own with it, a start reads it, and a restart keeps it (bergdb 015-87). A setting
 * that does not, the cache size, lasts for the run.</p>
 *
 * @author Frans Lundberg
 */
public interface Database extends AutoCloseable {

    /**
     * Returns information about the startup of this database.
     */
    public StartupInfo getStartupInfo();

    /**
     * <p>Stops the database and closes it properly, without waiting (bergdb 005-35): no
     * transaction or read starts after this method, and a transaction whose commit has begun
     * completes. Every transaction that has returned is then written and the files are
     * closed, in the background, typically within a second, also when the program returns
     * from main right after this method. This method returns at once; close() also waits
     * until the database is closed, and reports a failed flush or storage close (bergdb
     * 005-73, F5). The background close runs in a thread that a return from main waits for,
     * and System.exit() does not: after stop(), System.exit() can lose transactions that
     * have returned, as a crash does, and so can stop() in a shutdown hook (bergdb 020-24-10,
     * U10-4). Before System.exit(), and in a shutdown hook, call close(). Call sync() before
     * stop() when the transactions must be durable when stop() returns: with a file storage,
     * sync() waits until they are forced to the device. Only the first call of this method
     * has an effect; it may be called several times, from threads that do not
     * synchronize.</p>
     *
     * <p>A call that runs in another thread at the stop, and has not begun its commit, is
     * refused: it throws IllegalDbStateException, nothing of it is written, and the database
     * has not failed (bergdb 020-24-03, U3-1). That holds for an rw() whose action runs: the
     * action's next read throws it, or the commit does, and rw() throws it. It holds for a
     * put(), a delete() or a WBuilder's execute() that has not reached its commit, also when
     * the database's own reads before the commit (of the keys it writes, of the old values
     * whose index entries it deletes) meet the storage as it closes, whose StreamIoException
     * is then the cause (bergdb 028-83; 031-08, UA-10). It holds for maintain() too: a call
     * that the stop comes into ends with it, and the parts that it ran before are kept as a
     * transaction that has returned is: the stop's final flush writes them, and what it does
     * not make durable, as at an I/O error, close() reports (bergdb 028-90).
     * And it holds for a read: get(), exists(), useIndex(), and a scan's iterator at its next
     * read from the database, which hasNext() or next() makes after the values it read before
     * (U3-5). A read that loads from the storage as the storage closes may throw another
     * DbException instead, a StreamIoException; the database has not failed then either. A
     * sync() at a stop: see sync().</p>
     *
     * <p>After this method, also once the database has closed, every read and every
     * transaction, through any connection, setRetainDuration(), setStartupDistanceInMb(),
     * deleteIndex() and an IndexBuilder's start() throw IllegalDbStateException and change
     * nothing. The other calls are taken: close(), stop() again, sync() (see sync()),
     * setCacheSizeInMb(), which only sets the value, the getters, which give the last
     * values, connection(), newConnection() and indexJob() (bergdb 020-24-15, U15-3). What
     * happens to a database that is never stopped: the class comment; to its directory: the
     * package's {@linkplain bergdb.pub##files The files and the directory}.</p>
     */
    public void stop();
    
    /**
     * <p>Stops the database as stop() does, and waits until it is closed (bergdb 005-59).
     * Every transaction that has returned is then written, with a file storage forced to the
     * device, the files are closed, and the storage threads have ended; also when stop() or
     * another close() began the close. It waits for a transaction whose commit has begun,
     * not for another call that runs, such as an rw() whose action runs: that call is
     * refused, as stop() says (bergdb 020-24-03, U3-1). After this method, the calls that
     * stop() refuses are refused, and the others are taken, as after stop(); sync() returns,
     * unless the close failed (bergdb 020-24-15, U15-3). It is safe to call it several times,
     * also after stop(), and from different threads. A closed database has released its
     * write buffer, also one closed in the background after stop(): a closed Database that
     * the application still references holds little heap (bergdb 020-24-10, U10-3).
     * </p>
     * 
     * <p>This is AutoCloseable's close(), without its checked exception: a try-with-resources
     * block calls it when the block ends, also when the block throws.
     * A failed final flush or storage close throws StreamIoException, also after stop()
     * or an earlier close() (bergdb 005-73, F5). So does an earlier failure of the storage
     * that no call has reported, such as a failed write of the storage thread while the
     * application made no call (bergdb 019-09): the transactions that were buffered are
     * lost. A close of a database that has failed (a call threw DbFailedException) returns
     * normally, as that failure was reported.
     * </p>
     */
    public void close();

    /**
     * Gets the calling thread's connection to the database: the same object at each call in
     * a thread, and a different one in each thread. Each call sets the connection's requested
     * lookup time to Time.MAX, the latest state ({@link Connection#setLookupTime(Time)}),
     * also while a caller reads a frozen or an earlier state through it: code that reads at a
     * lookup time keeps the connection it set it on, or uses one from newConnection() (bergdb
     * 020-24-03, U3-8). The database holds the calling threads weakly: the connection of a
     * thread that has ended goes once the thread is no longer referenced and the collector has
     * taken it, at a later call of connection() (bergdb 015-60).
     *
     * @throws IllegalStateException
     *             If another thread is in a call of the thread's connection, as for its
     *             setLookupTime(): a connection is used by one thread at a time (the package's
     *             {@linkplain bergdb.pub##threads Threads}; bergdb 021-22).
     */
    public Connection connection();

    /**
     * Creates a new connection to the database, one that no other call of newConnection() or
     * connection() returns. Its requested lookup time is Time.MAX, the latest state
     * (Connection.setLookupTime()). For a second connection in a thread, such as a reader at
     * another lookup time; a thread's own connection is connection()'s (Connection).
     */
    public Connection newConnection();

    /**
     * Waits until the last committed transaction has been stored durably according to the
     * ordinary
     * durability rules.
     * Durably means that a crash or a power loss keeps it; damage to the files may not: a
     * last stream file that is deleted or cut while the database is stopped loses it without
     * an error (the package's {@linkplain bergdb.pub##files The files}; bergdb 020-24-08,
     * U8-1).
     * 
     * @throws DbException
     *             if the database is faulty, or if the thread is interrupted while it waits
     *             (a StreamIoException whose cause is an InterruptedIOException): the
     *             transaction stays committed, the database goes on, and the thread's
     *             interrupt
     *             flag is set (bergdb 005-46). Or if the database is stopping or stopped
     *             (stop()) and the transaction is not yet durable: a StreamIoException
     *             ("Storage is closing."), the database has not failed, and close() still
     *             writes the transaction (bergdb 020-24-03, U3-3). If it is durable, this
     *             method returns, also then: after close(), or after stop() once the
     *             database has closed, every transaction is durable, unless the close
     *             failed (bergdb 020-24-10, U10-6).
     * @throws DbFailedException
     *             If the storage has failed: the database fails (see above).
     */
    public void sync();
    
    /**
     * Waits until the last committed transaction has been stored durably according to the
     * specified sync level.
     * 
     * @throws DbException
     *             if the database is faulty, or if the thread is interrupted while it waits,
     *             as for sync().
     * @throws DbFailedException
     *             If the storage has failed: the database fails (see above).
     * @throws IllegalArgumentException
     *             If syncLevel is null (bergdb 020-25).
     */
    public void sync(SyncLevel syncLevel);

    /**
     * <p>Returns the current time of the database clock.
     * The returned time is guaranteed to be less than
     * the transaction time of any currently executing transaction (if any transaction is
     * executing)
     * and less than the transaction time of any future transaction.
     * The returned time is also guaranteed to be greater than or equal to the transaction 
     * time of the last completed transaction.</p>
     *
     * <p>These promises are for this started database: a time that currentTime() returned
     * holds for the session that returned it. After a restart, with a clock that stands
     * still (a test clock) or was set back, a transaction can get a time at or before a time
     * that currentTime() returned before the restart, and a read at that time then sees that
     * transaction (bergdb 018-04, Q5; 028-74). A time that holds across restarts is the time
     * of a transaction that was committed and is durable (Transaction.getTime(), after
     * Transaction.sync()): every later transaction, also after a restart, gets a later
     * time.</p>
     */
    public Time currentTime();

    /**
     * Returns the minimum duration for which data should be available for historic lookups:
     * the retain duration kept in the stream, as the last setRetainDuration() set it, or
     * Duration.MAX (forever) if it was never called.
     */
    public Duration getRetainDuration();

    /**
     * <p>Sets the retain duration of the database: the time for which earlier states of the
     * database should stay available for lookups. A new database keeps old states forever
     * (Duration.MAX) until this method is called. Duration.MAX is a valid setting: it keeps
     * old states available forever, and the stream then grows without bound, also when data
     * is deleted. The retain duration can be decreased later, also while the database is
     * running.</p>
     *
     * <p>The value is kept in the stream ("Settings" in the class comment; bergdb 015-87), so
     * it need not, and cannot, be given to the DatabaseBuilder. The new value is in force when
     * the method returns. A call with the value in force writes nothing. Like any
     * transaction, it is written to storage soon after the method returns, and a crash
     * before it is durable (sync()) can undo it: the restart then has the value before the
     * call, and reclaim cuts by that value (bergdb 020-24-06, U6-3).</p>
     *
     * <p>If the retain duration is increased, the duration available for lookups increases
     * until it equals or exceeds the retain duration set. getFirstAvailableLookupTime() gives
     * the time span available for lookups now.</p>
     *
     * <p>A finite duration makes the database reclaim stream space: it rewrites live values
     * that are stored in the front of the stream, and then cuts the front. This costs writes
     * and space. Measured with the default settings (2026-10-13, see bergdb 011-04, "Level 3
     * cost"): when the duration is short, the write efficiency (user bytes divided by stream
     * bytes written) is 23 to 38 percent lower than without reclaim, and the stream kept is
     * several times the data accessible within the duration (store efficiency 0.09 to 0.75,
     * depending on value size and update pattern). The cost is lower for a long duration.</p>
     *
     * <p>Reclaim works in iterations, not as the duration passes (bergdb 011-04): one
     * begins at
     * a commit when the stream has grown by more than twice the startup distance
     * (getStartupDistanceInMb()) since the last one began, and a quarter of the duration has
     * passed since then. At the commits that follow, it rewrites the live values stored
     * before its cut point, a part at each, at most a quarter of what the stream has grown
     * by since it began. When it has rewritten them all, its end is older than the retain
     * duration and the startup section has moved past it, the stream is cut at its cut point
     * and getFirstAvailableLookupTime() moves; until then every earlier state stays
     * readable. So however short the duration, nothing is cut before the stream has grown by
     * about four times the startup distance in a small database, after about 200 MB of puts
     * with the default 50 MB and 20 to 30 MB with 5 MB (measured, bergdb 020-24-03, U3-9),
     * and by more in a database with much live data, which the first iteration rewrites. A
     * smaller startup distance cuts sooner. A database that is not written to does none of
     * this by itself; maintain() lets the application ask for it (bergdb 024-32).</p>
     *
     * <p>What stays on disk follows from that (bergdb 020-24-06, U6-2): the stream from the
     * last cut point on, which is where the iteration before the cut one began. That is
     * about the stream written within the retain duration plus that of one or two
     * iterations, and an iteration spans at least twice the startup distance, the stream of a
     * quarter of the duration, and four times the live data, which it rewrites at a quarter
     * of the stream's growth. Measured with small values and 3 s retained: 22 to 31 MB at a
     * startup distance of 5 MB and 3.5 MB of stream a second; about 100 MB at 50 MB and that
     * rate; 200 to 340 MB at 50 MB and 35 MB a second; 750 to 1,100 MB with a million live
     * keys (92 MB of puts). So the retain duration bounds what stays readable, not the size
     * on disk, and a smaller startup distance keeps less.</p>
     *
     * @param duration
     *            The duration for which earlier states stay available for lookups.
     * @throws IllegalArgumentException  If duration is null or shorter than one second.
     * @throws IllegalDbStateException  If the database is stopping or stopped, as a
     *     transaction does; the retain duration is then unchanged.
     * @throws DbFailedException  If the database has failed, as a transaction does; the
     *     retain duration is then unchanged.
     */
    public void setRetainDuration(Duration duration);

    /**
     * <p>Returns the startup distance setting in MB (mega = 1000000, rounded): the target
     * size of the startup section, not the section's present length.</p>
     */
    public int getStartupDistanceInMb();

    /**
     * <p>Sets the startup distance, the target size of the startup section: the part of the
     * stream that a start reads (bergdb 005-49), while the database runs (bergdb 005-53).
     * A new database has 50 MB. This method is the only way to set another: call it right
     * after start(), also the start that creates the database; DatabaseBuilder has no method
     * for it (bergdb 028-13). The value is clamped to 5 to 1000 MB, and
     * getStartupDistanceInMb() then gives the value set. The new setting is in force when
     * the method returns. It is kept in the stream ("Settings" in the class comment), with a
     * small transaction of the database's own (a KV of 4 bytes), as the setting the database
     * was created with is; a call with the setting in force writes nothing. Like any
     * transaction, it is written to storage soon after the method returns, and a crash
     * before it is durable (sync()) can undo it: the restart then has the setting before
     * the call (bergdb 020-24-06, U6-3).</p>
     *
     * <p>The startup section follows the setting as transactions are committed: after a
     * decrease, each commit writes more of the index, in proportion to its size, and no
     * commit writes the whole of it; the section is near the new setting after stream of
     * about 1.4 times the index changed since the startup position (bergdb 007-06, 007-07).
     * Without commits it does not move. After an increase, commits write less of the index
     * until the section has grown to the setting. A larger distance writes fewer bytes a put
     * and starts more slowly. With a finite retain duration it also paces reclaim: a larger
     * distance cuts later and keeps more on disk (setRetainDuration(); bergdb 020-24-06,
     * U6-2).</p>
     *
     * <p>A small startup distance can decrease database startup time, while a larger
     * startup distance can improve the overall database performance. For a low-end PC with
     * 0.5 GB of RAM, a value of 5 is reasonable, while a database of 10 million keys or more
     * may use 200 to 1000 (bergdb 005-38). At the default, 50, startup took about 0.6 s with
     * 100,000 keys of 1000-byte values and 1.4 s with 1 million keys of 100-byte values,
     * written by single puts, with the stream in the operating system's file cache, on a
     * fast SSD (measured 2026-10-13, before eviction; bergdb 011-04). A start's time grows
     * with the transactions it reruns and the index nodes it reads, so with more keys: with
     * 10 to 50 million keys of small values, a warm start takes about 62 to 104 ms a
     * megabyte of its startup section, 3 to 5 s at 50 (bergdb 006-19, 007-05); measure a
     * start with your own data. A start reruns each transaction of its startup section
     * whole, so a transaction larger than the startup distance makes every start read all
     * of it, also after small transactions after it, until about twice the startup distance
     * has been written after it: at a startup distance of 5, after one transaction of 200 MB
     * a start took 2.7 to 3.1 s, and 0.07 s once 10 MB more had been written (bergdb
     * 020-24-13, U13-7).</p>
     *
     * <p>The startup distance, not the cache budget (DatabaseBuilder.cacheSizeInMb()), sets
     * the heap that a database needs. What the database must keep in memory, the index
     * nodes changed since its startup position, which eviction never takes, is about 2 to 3
     * times the startup distance of heap (bergdb 006-19), and a start needs about twice the
     * startup distance of heap above what the running database needs, whatever the budget
     * (bergdb 019-45). A new user's catalogue of 2 million objects, 4.9 GB of stream, with a
     * budget of 4 MB (bergdb 020-24-04, U4-2): at the default 50, the heap held 110 to 160 MB
     * after a start; the start failed with an OutOfMemoryError in a heap of 256 MB and ran in
     * 384 MB. At 5, it held 21 to 42 MB and ran in 96 MB. So for a small heap set a small
     * startup distance; the budget comes on top of what must be kept. A start reads the
     * stream's setting, so a database that is to run in a small heap gets its small setting
     * right after the start that creates it, and keeps it. The write buffer comes on top of
     * both (the class comment, "What a started database holds").</p>
     *
     * @param startupDistanceInMb  The startup distance in megabytes (mega = 1000000),
     *     clamped to 5 to 1000.
     * @throws IllegalDbStateException  If the database is stopping or stopped, as a
     *     transaction does; the setting is then unchanged.
     * @throws DbFailedException  If the database has failed, as a transaction does.
     */
    public void setStartupDistanceInMb(int startupDistanceInMb);

    /**
     * <p>Returns the cache size setting in MB (mega = 1000000, rounded): the budget of the
     * database's cache, not the memory the cache holds now.</p>
     */
    public int getCacheSizeInMb();

    /**
     * <p>Sets the cache size indicator in MB, the budget of the database's cache, while the
     * database runs (bergdb 005-52), as {@link DatabaseBuilder#cacheSizeInMb(int)} does at
     * start, clamped the same way. The new budget is in force when the method returns. After
     * a decrease the database evicts what it holds above the budget in batches of at most
     * 2 ms, which this call and the database's commits and reads start, until the memory it
     * holds is at most the budget, also if no call follows; reads may wait for a batch
     * meanwhile, at most 2 ms each. A commit's own reads of the keys it writes do not wait,
     * and the commit runs one batch at its end (bergdb 005-52); the memory held may rise by
     * what those reads load until then. What the database must keep in memory is never
     * evicted and may exceed the budget, as DatabaseBuilder.cacheSizeInMb() says. After an
     * increase, the cache grows as data is read.</p>
     *
     * <p>The setting is for this run only: it changes no byte of the stream, so it is not
     * kept there ("Settings" in the class comment), and a restart takes the builder's value,
     * or its default. After stop() the method only sets the value, which getCacheSizeInMb()
     * then gives; it evicts nothing.</p>
     *
     * @param cacheSizeInMb  The cache size indicator in megabytes (mega = 1000000).
     */
    public void setCacheSizeInMb(int cacheSizeInMb);

    /**
     * <p>Returns the first (earliest) lookup time that is available for a read now; a read at
     * an earlier lookup time throws LookupTimeNotAvailableException.</p>
     *
     * <p>Before reclaim's first cut, so always in a database whose retain duration was never
     * finite, it is Time.units(0), 1970-01-01 00:00:00 UTC: every state is readable (bergdb
     * 020-24-06, U6-7). It moves only when reclaim decides a cut, which it does at a commit
     * when the retain duration is finite (setRetainDuration() says when): without commits it
     * stays, also over a restart, and states older than the retain duration stay readable
     * meanwhile. The commits include the database's own for the user indexes, which run in
     * the background: the steps of an index's build (IndexBuilder) and of the removal of a
     * deleted index's entries (deleteIndex()), which a stop ends and the next start resumes
     * if they had not ended (bergdb 028-83). While such a job runs, the time can move with
     * no commit of the application's: between a read of it and a close(), and right after a
     * start.</p>
     *
     * <p>Within a run, the time only moves forward. A restart after a crash can give an
     * earlier
     * time (bergdb 020-24-06, U6-4): reclaim moves the time when it decides a cut, and cuts
     * the stream only when the record of that decision is durable; a crash before then can
     * lose that record, and the stream is then as it was: the restart gives the time before
     * the decision, and every state from it is readable and right. A restart after stop() or
     * close() keeps the time: the start gives the time that the getters give after close(),
     * and an index job that the start resumes may then move it, as above.</p>
     *
     * <p>The time can move while a read is running: a read that was accepted may then fail
     * with LookupTimeNotAvailableException, if it needs data that was removed; the database
     * and other reads are not affected. The database guarantees that lookups work for every
     * time in [now - retain duration, now] when the time is moved; a read that runs longer
     * than that may expire. Retry such a read with a later lookup time.</p>
     */
    public Time getFirstAvailableLookupTime();
    
    /**
     * <p>Gives the database time for its maintenance now, within a budget (bergdb 031-04): the
     * application's call for the database's maintenance while it is idle. Calling it is
     * optional: the maintenance goes on while the application uses the database, at its
     * commits, whether this method is called or not. In Frans Lundberg's words (2026-11-10):
     * "maintenance should be performed while doing other operations on the database, so the
     * user explicitly calling maintain() should be optional, not a requirement on the user
     * that she must call maintain."</p>
     * 
     * <p>What it is for: a database that is not used does no work by itself, so with a
     * finite retain duration (setRetainDuration()) the stream space of deleted and
     * overwritten data comes back only as the application commits more. An application that
     * has deleted much and then writes little or nothing can call this method when it is
     * idle, to have the space back without writes of its own. The calls rewrite the live
     * data once, in parts, and the space comes back once the retain duration has passed
     * since that pass ended. A pass costs about the live data that it rewrites, not the
     * stream: a part's cost is what its record writes and a quarter of what its step reads,
     * and data deleted before the pass is not read again, so a pass takes about the live
     * data divided by the budget's bytes in calls, at most about getStreamSize() divided by
     * them; after a mass delete a few calls do it, and the calls after them mostly wait for
     * the cut (bergdb 031-08, UA-4: 5 to 13 calls of maintain(100) wrote, where
     * getStreamSize() divided by 100 kB gave 77 to 563). Calls after the cut do little or
     * nothing until the application writes again. With the retain duration forever (the
     * default) there is nothing to do.</p>
     * 
     * <p>What a later write costs: a call made after any write of the application's, one put
     * of a byte among them, begins a new pass when no earlier one runs or waits for its cut,
     * and the calls that follow rewrite the whole live data again, in parts within each
     * call's budget. After one put of 1 byte into a database at rest, 10 calls of
     * maintain(1000) wrote 4.4 MB at 20,000 keys of 100 bytes, and 3 calls of
     * maintain(100000) wrote 31.9 MB at 100,000 keys of 200 bytes, the stream kept about the
     * same before and after (bergdb 028-75). So the calls are worth making after the
     * application has deleted or overwritten much data, not as a routine after each small
     * write. A call does not tell how much it gave back.</p>
     * 
     * <p>A pass's cut needs a meta block of the stream after the pass's start, and the
     * stream has one every 200,000 bytes; when none has come by the time the cut is due, a
     * call writes up to the next one (a part of up to 200 kB). So the calls keep at least
     * about 200 kB after a pass that ends so: a database whose stream is smaller grows to
     * about 200 kB by them, also a new or nearly empty one (a new database with no value,
     * 704 bytes, keeps 199,728 bytes after four calls; bergdb 028-83; 031-08, UA-8).</p>
     * 
     * <p>The budget is an indication of the work allowed in the call, in cost units: a unit
     * is about the work of writing 1 kB to the stream. It is clamped to 100 to 100,000. The
     * database may use less than the budget, or none, depending on its state, and may go
     * past it by one part's work: the call runs parts while it has used less than the
     * budget, and a part is never split. Most parts are small, but a part's step copies
     * whole values, the last of them whatever its size, up to a value's largest, 8 MiB
     * (Limits, L4), and a part that writes the index nodes that wait in memory writes those
     * of at least one whole transaction. So the budget bounds the number of parts in a call,
     * not the bytes that a call writes: one call of the least budget, about 100 kB, can write
     * a whole value of 8 MiB beyond it (bergdb 031-08, UA-5: 8,462,864 bytes in one call of
     * maintain(100)). How the cost is counted may change between releases.
     * The work runs in parts, each a transaction of the database's own, with its own time and
     * one record, as a commit has (bergdb 031-06): a commit waits for the part that runs, and
     * reads go on.</p>
     * 
     * <p>How long a call takes (bergdb 031-04, Q9; 031-08, UA-7). The call gives way to
     * commits: before each part, and again once it holds the database's write lock, it waits
     * while another thread's commit waits for that lock, and goes on when none does. So a
     * commit waits for at most one part of the call, and the call itself waits as long as
     * commits come without a pause: beside threads that commit without a pause, a call may
     * not return until they pause or the database stops (in bergdb 031-08, no call of
     * maintain(100) returned in 10 s beside 8 threads that committed without a pause, where
     * 33 million returned with none). An interrupt does not end that wait (the package's
     * {@linkplain bergdb.pub##interrupts Interrupts}). What a caller can rely on: the call
     * returns once it has used its budget or has
     * nothing more to do, counting only the moments when no commit waits; it holds no lock
     * while it waits. Its time has no bound while commits come without a pause: call it
     * when the application is idle, as above, from a thread whose wait holds up no other
     * work, and never inside an rw() action, which then lasts as long as the call and may
     * outlive the retain duration (Connection.rw(); bergdb 010-R7; 031-08, UA-3).</p>
     * 
     * @param budget  The work allowed in this call, in cost units of about 1 kB written.
     * @throws IllegalDbStateException  If the database is stopping or stopped, as a
     *     transaction does; also when the stop comes during the call, which then ends, the
     *     database not failed, the parts that it ran before kept as returned transactions
     *     are: what the stop's final flush does not make durable, close() reports (stop();
     *     bergdb 028-83, 028-90).
     * @throws DbFailedException  If the database has failed, as a transaction does.
     * @throws bergdb.pub.util.DbException  If the database takes no more transactions (its
     *     top node ordinals or its times are used up), as a transaction is refused; nothing
     *     more is written then. Or if the thread is interrupted during a sync of a cut's
     *     table, or was before it, as a call made with the flag set: a StreamIoException
     *     whose cause is an InterruptedIOException, the parts that ran written (the package's
     *     {@linkplain bergdb.pub##interrupts Interrupts}; bergdb 028-90).
     */
    public void maintain(int budget);
    
    /**
     * The size of the stream kept, in bytes: from the first position that reclaim has not cut
     * to the stream's end (bergdb 031-04). Exact, and free to call. The storage may hold a
     * little more: a file storage drops whole files, and the files of a cut that reclaim has
     * decided go only once the stream is durable past the record that decided it, at a later
     * transaction's commit or maintain() call, or at the next start, not at a sync(); a
     * database stopped or idle after that record keeps them until then, up to the stream of
     * an iteration of reclaim (bergdb 031-08, UA-1 and UB-1). Which commit makes the cut
     * follows the write buffer's timing, so the files on disk can differ between runs of the
     * same actions while the stream, and this size, are the same. With a finite retain
     * duration it holds the live data, the states that the duration keeps readable, and what
     * reclaim has not yet given back; in a database not written to for longer than the retain
     * duration, what it holds beyond the live data is what maintain() can give back, and
     * after maintain()'s calls at least about 200 kB, also in a new or nearly empty database
     * (maintain()).
     */
    public long getStreamSize();

    /**
     * A builder of a user index of the name (bergdb 020-10, section 3.1; see IndexBuilder).
     * Whether an index of the name exists is checked at the builder's start(), not here.
     * 
     * @param indexName  The index's name: 1 to 255 UTF-8 bytes, without '/', whitespace
     *     (Character.isWhitespace) or a lone surrogate. "primary" is a name like any other.
     * @throws IllegalArgumentException  If 'indexName' is not such a name.
     */
    public IndexBuilder indexBuilder(String indexName);

    /**
     * Deletes the index in one transaction: when this returns, the index is gone at every
     * later lookup time and its name is free; its entries are removed in the background, in
     * transactions of the database's own, which a stop ends and the next start resumes; as
     * any commit, they may let reclaim cut (getFirstAvailableLookupTime()). A
     * build of the index ends, FAILED with the reason "deleted": its job's join() throws
     * IndexBuildException. A scan at a lookup time when the index was active still works,
     * until reclaim's cut passes that time. Like any transaction, the deletion is written to
     * storage soon after this returns, and a crash before it is durable (sync()) can undo it:
     * the index is then there again, as before the call.
     * 
     * @throws NoSuchIndexException  If there is no index of the name.
     * @throws bergdb.pub.util.DbException  If the deletion's transaction is refused; then
     *     nothing changed.
     */
    public void deleteIndex(String indexName);
    
    /**
     * The job of the index's build in this process: the one IndexBuilder.start() returned,
     * or the one a start resumed; for an index that was active at the start, a job whose
     * status is ACTIVE with count 0, which join() returns at once. If the build failed in
     * this process, the job's join() throws an IndexBuildException each time it is called,
     * as on the job that start() returned, and its getStatus() gives FAILED (Job.join()).
     * 
     * @throws NoSuchIndexException  If there is no index of the name now.
     */
    public Job indexJob(String indexName);
}
