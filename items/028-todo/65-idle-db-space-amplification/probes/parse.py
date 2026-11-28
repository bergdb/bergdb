# bergdb 028-65: reads the output of sweep.sh into rows (idle(path), live(path)) for the tables
# of the readme; python3 -c 'import parse; ...' from this directory.
import re, sys
def idle(path):
    rows=[]; cur=None
    for line in open(path):
        m=re.match(r'n (\d+) segs (\d+) val (\d+) ns (\d+) sd (\d+) rounds (\d+): .*?in the last 20 R; last work (-?\d+); kept (\d+) kB', line)
        if m:
            cur=dict(n=int(m[1]),segs=int(m[2]),val=int(m[3]),ns=int(m[4]),sd=int(m[5]),rounds=int(m[6]))
            cur['last20']=int(re.search(r'(\d+) kB in the last 20 R',line)[1]); cur['lastwork']=int(m[7])
            continue
        m=re.search(r"kept/twin ([\d.]+)", line)
        if m and cur is not None: cur['twin']=float(m[1]); continue
        if line.startswith('  census:') and cur is not None:
            d={k:int(v) for k,v in re.findall(r"(values live|values dead|deletes|key nodes live|key nodes dead|top nodes|records' own|meta blocks and fill) (\d+)",line)}
            m=re.search(r'kept (\d+) =',line); cur['kept']=int(m[1])
            m=re.search(r'live (\d+); kept/live ([\d.]+)',line); cur['live']=int(m[1]); cur['ratio']=float(m[2])
            cur.update(d); rows.append(cur); cur=None
    return rows
def live(path):
    rows=[]; case=None; ph=None
    for line in open(path):
        m=re.match(r'== LiveProbe (\d+) (\d+) (\d+) (\d+) ns (\d+)', line)
        if m: case=dict(keys=int(m[1]),vb=int(m[2]),sd=int(m[4]),ns=int(m[5])); continue
        if line.startswith('  census:'):
            r=dict(case); r['phase']=ph
            m=re.search(r'kept (\d+) =',line); r['kept']=int(m[1])
            m=re.search(r'live (\d+); kept/live ([\d.]+)',line); r['live']=int(m[1]); r['ratio']=float(m[2])
            r['kdead']=int(re.search(r'(\d+) key nodes dead',line)[1]) if False else int(re.search(r'key nodes dead (\d+)',line)[1])
            r['vdead']=int(re.search(r'values dead (\d+)',line)[1])
            r['own']=int(re.search(r"records' own (\d+)",line)[1])
            r['wrote']=wrote
            rows.append(r); continue
        m=re.match(r'(.*?): kept before (\d+), calls (\d+) wrote (\d+)', line)
        if m:
            p=m[1]
            ph = 'fill' if 'filled' in p else 'put1' if 'one put' in p else 'ow0.1' if '0.1 of' in p else 'ow0.3' if '0.3 of' in p else 'ow1.0' if '1.0 of' in p else 'del90' if '90 %' in p else 'del-all-but-50'
            wrote=int(m[4])
    return rows
