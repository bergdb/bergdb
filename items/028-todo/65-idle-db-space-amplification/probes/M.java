package bergdb.core;

import java.lang.reflect.InvocationTargetException;
import java.lang.reflect.Method;

/**
 * bergdb 031-04's shim, so that one probe runs on main and on the prototype: a call is
 * maintain(B) on the prototype (B from -Dbudget, 100 by default), maintain() on main. In
 * package bergdb.core; compiled with the probes against either jar.
 *
 * bergdb 028-65: exact(d), the live stream bytes by 028-75's prototype's Reclaim.exactLive()
 * (its prototype.diff), by reflection, -1 on a jar without it; builder(), the node size from
 * -Dns (8, 14, or 30 by default).
 */
final class M {
    static final int B = Integer.getInteger("budget", 100);
    static final Method BUDGETED = method("maintain", int.class), PLAIN = method("maintain");
    static final boolean MAIN = BUDGETED == null;

    private M() {}

    private static Method method(String name, Class<?>... types) {
        try {
            return Db.class.getMethod(name, types);
        } catch (NoSuchMethodException e) {
            return null;
        }
    }

    /** One call; true if it wrote, or on main if it returned true. */
    static boolean call(Db d) {
        return call(d, B);
    }

    /** One call with the budget b (ignored on main). */
    static boolean call(Db d, int b) {
        final long l = d.getStreamLength();
        try {
            if (BUDGETED != null) {
                BUDGETED.invoke(d, b);
                return d.getStreamLength() != l;
            }
            return (Boolean) PLAIN.invoke(d) || d.getStreamLength() != l;
        } catch (InvocationTargetException e) {
            if (e.getCause() instanceof RuntimeException) throw (RuntimeException) e.getCause();
            if (e.getCause() instanceof Error) throw (Error) e.getCause();
            throw new RuntimeException(e.getCause());
        } catch (IllegalAccessException e) {
            throw new RuntimeException(e);
        }
    }

    static final Method EXACT = exactMethod();

    private static Method exactMethod() {
        try {
            Method m = Reclaim.class.getDeclaredMethod("exactLive");
            m.setAccessible(true);
            return m;
        } catch (NoSuchMethodException e) {
            return null;
        }
    }

    /** The live stream bytes (value nodes and key nodes of the state at L0), or -1. */
    static long exact(Db d) {
        if (EXACT == null) return -1;
        try {
            synchronized (d.internal().getWriteLock()) {
                return (Long) EXACT.invoke(d.internal().reclaim());
            }
        } catch (ReflectiveOperationException e) {
            throw new RuntimeException(e);
        }
    }

    /** The node size of -Dns on a builder. */
    static DbBuilder ns(DbBuilder b) {
        String ns = System.getProperty("ns", "");
        if (ns.equals("8")) b.maxNodeSize8();
        if (ns.equals("14")) b.maxNodeSize14();
        return b;
    }

    /** a (bergdb 031-04), w (031-03), or Long.MIN_VALUE on main. */
    static long appW(Db d) {
        try {
            return Reclaim.class.getDeclaredField("appA").getLong(d.internal().reclaim());
        } catch (ReflectiveOperationException e) {
            // main, or 031-03
        }
        try {
            return Reclaim.class.getDeclaredField("appW").getLong(d.internal().reclaim());
        } catch (ReflectiveOperationException e) {
            return Long.MIN_VALUE;
        }
    }
}
