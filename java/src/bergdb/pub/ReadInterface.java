package bergdb.pub;

import bergdb.pub.util.DbException;


/**
 * An interface common to both RwEnvironment and to Connection that makes it possible to
 * create composable methods for reading data that can be used both for read-only operations 
 * and for read-write transactions.
 * 
 * @author Frans Lundberg
 */
public interface ReadInterface {
    
    /**
     * Checks whether a key-value entry with the given key exists.
     *
     * @throws IllegalArgumentException
     *             If key does not follow the allowed format, or is null, as for get(), in
     *             a connection and in an rw-transaction alike (bergdb 019-05).
     * @throws bergdb.pub.util.LookupTimeNotAvailableException  As Connection.get(): the
     *             read's lookup time is before the first available lookup time, or became so
     *             while it ran (bergdb 020-24-06, U6-6).
     * @see Connection#exists(String)
     */
    public boolean exists(String key) throws DbException;
    
    /**
     * Gets the value at the key as an object of 'clazz', or null if no entry exists for the
     * key, as Connection.get() does: a class other than String, byte[], DbObject and Object
     * is a Data Object class, or a primitive, its wrapper or an array class for a value put
     * as one (bergdb 020-09). A byte[] returned is the database's own array: do not change
     * it (Connection.get(); bergdb 015-47).
     *
     * @throws ObjectCreationException  As Connection.get().
     * @throws DataFormatException  As Connection.get(), for a value read as a String that
     *             is not well-formed UTF-8 (bergdb 021-06).
     * @throws IllegalArgumentException  If key does not follow the allowed format, or is
     *             null, or if clazz is null, as for Connection.get() (bergdb 020-25).
     * @throws bergdb.pub.util.LookupTimeNotAvailableException  As Connection.get(): the
     *             read's lookup time is before the first available lookup time, or became so
     *             while it ran (bergdb 020-24-06, U6-6).
     * @see Connection#get(String, Class)
     */
    public <TYPE> TYPE get(String key, Class<TYPE> clazz);
}
