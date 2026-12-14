"""Small tests extracted from the original smoke and reduced suites."""
from itertools import product, combinations, combinations_with_replacement
from pathlib import Path
import subprocess
import sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from a006614 import make_formula, Formula


def run(program, *args):
    return subprocess.run(
        [str(program), *map(str, args)], capture_output=True, text=True,
        stdin=subprocess.DEVNULL, timeout=15, check=False,
    )


def oracle(rows, columns, first, other):
    """Enumerate unordered supports without the encoder's symmetry constraints."""
    head = set(range(first))
    supports = [set(s) for s in combinations(range(columns), other) if len(head.intersection(s)) <= 3]
    choose = combinations if other > 3 else combinations_with_replacement
    return any(
        all(len(a & b) <= 3 for a, b in combinations(body, 2))
        for body in choose(supports, rows - 1)
    )


def solve_fixture(work, kissat, dims, units=()):
    formula = make_formula(*dims)
    formula.clauses.extend([lit] for lit in units)
    base = work / "test"
    cnf, proof = base.with_suffix(".cnf"), base.with_suffix(".drat")
    if proof.exists():
        proof.unlink()
    formula.write(str(base))
    result = run(kissat, "-q", cnf, proof)
    return cnf, proof, result


def require_status(result, sat):
    code, line = (10, "s SATISFIABLE") if sat else (20, "s UNSATISFIABLE")
    assert result.returncode == code, result
    assert [s for s in result.stdout.splitlines() if s.startswith("s ")] == [line]


def sat(clauses):
    """Independent tiny DPLL: used only for truth tables, not target matrices."""
    clauses = [set(c) for c in clauses]
    while True:
        if not clauses:
            return True
        if any(not c for c in clauses):
            return False
        units = [next(iter(c)) for c in clauses if len(c) == 1]
        if not units:
            break
        x = units[0]
        clauses = [c-{-x} for c in clauses if x not in c]
    x = next(iter(min(clauses, key=len)))
    return sat(clauses+[{x}]) or sat(clauses+[{-x}])


def truth_tables():
    observations = 0
    for n in range(6):
        for k in range(-1, n+2):
            f = Formula(n)
            f.at_most(list(range(1, n+1)), k)
            for values in product((False, True), repeat=n):
                units = [[i if bit else -i] for i, bit in enumerate(values, 1)]
                assert sat(f.clauses+units) == (sum(values) <= k)
                observations += 1
        f = Formula(n)
        outputs = f.thresholds(list(range(1, n+1)), 3)
        for values in product((False, True), repeat=n):
            units = [[i if bit else -i] for i, bit in enumerate(values, 1)]
            for j, output in enumerate(outputs, 1):
                expected = sum(values) >= j
                for desired in (False, True):
                    extra = [] if type(output) is bool else [[output if desired else -output]]
                    actual = sat(f.clauses+units+extra) if type(output) is not bool else output == desired
                    assert actual == (desired == expected)
                    observations += 1
    for n in range(4):
        f = Formula(2*n)
        f.less_equal(list(range(1, n+1)), list(range(n+1, 2*n+1)))
        for a, b in product(range(1 << n), repeat=2):
            values = f"{a:0{n}b}{b:0{n}b}" if n else ""
            units = [[i if bit == "1" else -i] for i, bit in enumerate(values, 1)]
            assert sat(f.clauses+units) == (a <= b)
            observations += 1
    bits = [1, -1, 2, 2, True, False]
    for k in range(8):
        f = Formula(2)
        f.at_most(bits, k)
        for a, b in product((False, True), repeat=2):
            units = [[1 if a else -1], [2 if b else -2]]
            assert sat(f.clauses+units) == (2+2*b <= k)
    for a, b in product((1, -1, 2, -2, True, False), repeat=2):
        f = Formula(2)
        z = f.conjunction(a, b)
        for values in product((False, True), repeat=2):
            value = lambda x: x if type(x) is bool else values[abs(x)-1] == (x > 0)
            units = [[i if bit else -i] for i, bit in enumerate(values, 1)]
            if type(z) is bool:
                assert z == (value(a) and value(b))
            else:
                for desired in (False, True):
                    assert sat(f.clauses+units+[[z if desired else -z]]) == (desired == (value(a) and value(b)))
    # Exact deficit equality over all possible count histograms, not row ordering.
    for counts in product(range(16), repeat=3):
        n0, n1, n2 = counts
        n3 = 15-n0-n1-n2
        if n3 >= 0:
            s = 8+n1+2*n2+3*n3
            assert (s >= 48) == (3*n0+2*n1+n2 <= 5)
    return observations


