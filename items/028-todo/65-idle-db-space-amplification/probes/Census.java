package bergdb.core;

import java.util.Arrays;
import java.util.Collections;
import java.util.HashMap;
import java.util.IdentityHashMap;
import java.util.Map;
import java.util.Set;
import bergdb.dag.GetMany;
import bergdb.dag.KeyNode;
import bergdb.dag.Kvt;
import bergdb.dag.Node;
import bergdb.dag.ValueNode;

/**
 * bergdb 028-65: what the stream kept holds, from the first available position to the end,
 * record by record (NodeStream's TransIterator), in bytes: the records' top nodes, key nodes
 * and value nodes (and delete nodes), each live or not, the records' own bytes (header, end,
 * got-dirty list, padding), and the rest (meta blocks and the fill, L - fp less the records).
 * A key node is live if it is a node of the state at L0 (the walk of 028-75's exactLive(),
 * done here so that it runs on main's jar): its stream position is one of theirs. A value
 * node is live if it is the last in the stream kept for its key and the key is live. Call
 * with nothing else running on the database. With -Dcensus.records=true, a line a record:
 * its position, startup pos, size, key node bytes (dead ones), value node bytes (copies).
 */
final class Census {
    long keyGone; // dead key nodes whose node (id) is not in the state: dropped, not replaced
    long kept, records, recordBytes, top, keyLive, keyDead, valLive, valDead, copies, del, n;
    static final boolean RECORDS = Boolean.getBoolean("census.records");
    long liveIndex, liveValues; // the state's key nodes and value nodes, at their written size

    static Census of(Db db) {
        final Census c = new Census();
        synchronized (db.internal().getWriteLock()) {
            c.run(db);
        }
        return c;
    }

    private void run(Db db) {
        // The state at L0: its key nodes (reachable index nodes) and the size of its values.
        final GetMany g = db.newGetMany();
        final bergdb.dag.PointerFollower f0 = db.internal().nodeCollection().maintenance();
        final Set<Node> nodes = Collections.newSetFromMap(new IdentityHashMap<Node, Boolean>());
        g.gd.pointerFollower = new bergdb.dag.PointerFollower() {
            public Node followPointer(Node predecessor, int pointerIndex, bergdb.dag.OpData op) {
                final Node x = f0.followPointer(predecessor, pointerIndex, op);
                if (x != null && x.isIndexNode()) nodes.add(x);
                return x;
            }
            public RuntimeException cycle(String message) {
                return f0.cycle(message);
            }
        };
        g.lookupTime = Long.MAX_VALUE;
        final Set<String> liveKeys = new java.util.HashSet<>();
        g.stopCondition = new GetMany.StopCondition() {
            public int handleKvt(Kvt kvt) {
                liveValues += StoredValueNode.getByteSizeLong(kvt.value, kvt.key);
                liveKeys.add(Arrays.toString(kvt.key));
                return GetMany.StopCondition.CONTINUE;
            }
            public void eod() {
            }
        };
        db.getMany(g);
        final java.util.HashSet<Long> liveKeyPos = new java.util.HashSet<>(), liveIds = new java.util.HashSet<>();
        for (Node x : nodes) {
            if (x instanceof KeyNode) {
                liveIndex += StoredKeyNode.getByteSize((KeyNode) x);
                liveKeyPos.add(x.getSpos());
                liveIds.add(x.getId());
            }
        }
        // The stream kept, record by record.
        final long fp = db.getFirstAvailablePos(), len = db.getStreamLength();
        kept = len - fp;
        final Map<String, Long> lastVal = new HashMap<>();
        NodeStream.TransIterator ti = db.internal().nodeStream().createTransIteratorFromExactStartupPos(
                fp == 0 ? bergdb.storage.RecoverableStream.META_BLOCK_SIZE : fp);
        while (ti.next()) {
            final StoredTrans t = ti.getStoredTrans();
            records++;
            final long size = ti.transBuffer.length;
            long nodeBytes = 0, rk = 0, rkd = 0, rv = 0, rc = 0;
            for (StoredNode s : t.nodes) {
                n++;
                if (s instanceof StoredTopNode) {
                    final int b = StoredTopNode.getByteSize(((StoredTopNode) s).getNode());
                    top += b;
                    nodeBytes += b;
                } else if (s instanceof StoredKeyNode) {
                    final KeyNode k = ((StoredKeyNode) s).getNode();
                    final int b = StoredKeyNode.getByteSize(k);
                    if (liveKeyPos.contains(k.getSpos())) keyLive += b; else { keyDead += b; rkd += b; if (!liveIds.contains(k.getId())) keyGone += b; }
                    rk += b;
                    nodeBytes += b;
                } else {
                    final StoredValueNode v = (StoredValueNode) s;
                    final ValueNode vn = v.getValueNode();
                    final int b = StoredValueNode.getByteSize(vn, v.getKey());
                    nodeBytes += b;
                    rv += b;
                    if (v.isCopy()) rc += b;
                    if (vn.isDelete()) {
                        del += b;
                    } else {
                        if (v.isCopy()) copies += b;
                        lastVal.put(Arrays.toString(v.getKey()), (long) b);
                        valDead += b; // moved to live below if it is the last of a live key
                    }
                }
            }
            recordBytes += size - nodeBytes;
            if (RECORDS) System.out.println("    record at " + t.tpos + " sp " + t.startupPos + " size " + size + " key nodes " + rk
                    + " (dead " + rkd + ") values " + rv + " (copies " + rc + ")");
        }
        for (Map.Entry<String, Long> e : lastVal.entrySet()) {
            if (liveKeys.contains(e.getKey())) {
                valDead -= e.getValue();
                valLive += e.getValue();
            }
        }
    }

    long live() { return liveIndex + liveValues; }

    long rest() { return kept - top - keyLive - keyDead - valLive - valDead - del - recordBytes; }

    public String toString() {
        return String.format("kept %d = values live %d + values dead %d (copies of all values %d) + deletes %d"
                + " + key nodes live %d + key nodes dead %d (of nodes not in the state %d) + top nodes %d + records' own %d (%d records)"
                + " + meta blocks and fill %d; state: values %d, key nodes %d, live %d; kept/live %.2f",
                kept, valLive, valDead, copies, del, keyLive, keyDead, keyGone, top, recordBytes, records, rest(),
                liveValues, liveIndex, live(), kept / (double) live());
    }
}
