package bergdb.pub.util;

/**
 * <p>Thrown when the database has failed, as the package's {@linkplain bergdb.pub##errors
 * Errors} says: its environment failed (an I/O error or corrupt data in the storage, an
 * Error such as an OutOfMemoryError) or a bug, in a read, a transaction or a sync, or a
 * transaction failed after its checks, after which a transaction is never rolled back.
 * BergDB checks everything that may refuse a transaction before the transaction changes
 * anything; such a refusal leaves the database as it was ({@link DbException}). The cause
 * is that failure; for a call refused after it, the first one. The call that met an Error
 * throws the Error itself, and the later calls this exception with the Error as the cause
 * (bergdb 019-10). After a failure the database refuses every later transaction and read
 * with this exception, and the application should end its process; what the next start
 * recovers, and which calls still work, "Errors" says (bergdb 005-01, 005-30).</p>
 *
 * <p>A read whose lookup time has expired (LookupTimeNotAvailableException) does not fail
 * the database, nor does a read that runs while the database is stopping.</p>
 */
public class DbFailedException extends IllegalDbStateException {
    private static final long serialVersionUID = 1L;

    /** Creates the exception with the given message and cause. */
    public DbFailedException(String message, Throwable cause) {
        super(message);
        initCause(cause);
    }
}
