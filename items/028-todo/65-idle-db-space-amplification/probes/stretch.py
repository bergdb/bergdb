# bergdb 028-65: sums a Census's records (-Dcensus.records=true) by stretch of the pass: a, its
# records (pStart to pEnd) whose startup pos is before pStart; b, the others; c, pEnd to pSafe;
# d, after pSafe. Args: file pStart pEnd pSafe [the line that starts the phase, LiveProbe's];
# without it, the records before the file's first census line (IdleShapeProbe's).
import re, sys
f, ps, pe, pf = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
start = sys.argv[5] if len(sys.argv) > 5 else None
on = start is None
agg = {}
for line in open(f):
    if start and line.startswith(start): on = True; continue
    if start and on and line.startswith('  census:'): continue
    if start and on and not line.startswith(' '): break
    m = re.match(r'\s+record at (\d+) sp (\d+) size (\d+) key nodes (\d+) \(dead (\d+)\) values (\d+) \(copies (\d+)\)', line)
    if not m:
        if on and 'census:' in line and not start: break
        continue
    if not on: continue
    p, sp, size, k, kd, v, c = map(int, m.groups())
    part = 'a pass, sp before pStart' if p < pe and sp < ps else 'b pass, sp after pStart' if p < pe else 'c pEnd to pSafe' if p < pf else 'd after pSafe'
    a = agg.setdefault(part, [0]*6)
    for i, x in enumerate((1, size, k, kd, v, c)): a[i] += x
for part in sorted(agg):
    a = agg[part]
    print('%-26s records %4d bytes %10d key nodes %10d (dead %10d) values %9d (copies %9d)' % (part, *a))
