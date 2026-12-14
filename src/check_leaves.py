"""Review-only check for A006614. Python 3.12, standard library.
Place a006614.py and leaves.tsv beside this file. No SAT or DRAT run.
Checks the fixed three-root extract. D means unresolved by input UP.
"""
from collections import Counter, defaultdict
from csv import DictReader
from hashlib import sha256
from pathlib import Path
import a006614

def require(test, detail):
    if not test:
        raise ValueError(detail)

def compile_up(clauses):
    # Work only on clauses whose literal just became false. Test all
    # their literals directly, without the production XOR/count routine.
    index = defaultdict(list)
    units = []
    for c in clauses:
        require(c and len(set(c)) == len(c), c)
        if len(c) == 1:
            units.append(c[0])
        for lit in c:
            index[-lit].append(c)

    def conflict(extra):
        queue = units + extra
        known = set()
        while queue:
            x = queue.pop()
            if -x in known:
                return True
            if x in known:
                continue
            known.add(x)
            for c in index[x]:
                live = [y for y in c if -y not in known]
                if not live:
                    return True
                if len(live) == 1 and live[0] not in known:
                    queue.append(live[0])
        return False
    return conflict

def main():
    data = Path(__file__).with_name('leaves.tsv').read_bytes()
    require(sha256(data).hexdigest() == '6db97ab9a6a55385476904ab263455e90b63b2dd7bdc56c853144fc5eadc586a', 'table identity')
    rows = list(DictReader(data.decode('ascii').splitlines(), delimiter='\t'))
    require(len(rows) == 1085 and {r['proof_id'] for r in rows} ==
            {f'{i:06d}.p' for i in range(865,1950)}, 'IDs')
    require({r['case'] for r in rows} == {'7','8','9'}, 'cases')
    for k in (7,8,9):
        root = a006614.make_case(k).dimacs()
        header, body = root.split(b'\n',1)
        _, _, nv, nc = header.split()
        print(k, header.decode(), sha256(root).hexdigest())
        clauses = [list(map(int, c.split())) for c in body.splitlines()]
        require(len(clauses)==int(nc) and all(c.pop()==0 for c in clauses), 'DIMACS')
        conflict = compile_up(clauses)
        pool = set()
        modes = Counter()
        for row in rows:
            if row['case'] != str(k):
                continue
            p = row['prefix']
            require(0 < len(p) <= 208 and set(p) <= {'0','1'} and p not in pool, p)
            pool.add(p)
            lits = [j if b=='1' else -j for j,b in enumerate(p,49)]
            # Reconstruct the prefixed formula by appending only unit clauses.
            head = b'p cnf %s %d\n' % (nv, int(nc)+len(p))
            leaf = head + body + b''.join(b'%d 0\n' % x for x in lits)
            require(sha256(leaf).hexdigest() == row['cnf_sha256'], row['proof_id'])
            mode = 'U' if conflict(lits) else 'D'
            require(row['mode']==mode, row['proof_id'])
            modes[mode] += 1
        end = 0
        for p in sorted(pool):
            width = 1 << (208-len(p))
            require(int(p,2)*width == end, p)
            end += width
        require(end==1<<208, 'endpoint')
        depth = max(map(len,pool))
        merges = 0
        while pool != {''}:
            child = max(pool,key=len)
            parent = child[:-1]
            require(child and parent not in pool, child)
            pool.remove(parent+'0')
            pool.remove(parent+'1')
            pool.add(parent)
            merges += 1
        print(k, dict(modes), 'depth',depth,'merges',merges)
    print('PASS for digests, partitions and unit propagation only. No D proof checked.')

if __name__ == '__main__':
    main()
