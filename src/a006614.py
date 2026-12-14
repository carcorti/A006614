"""Reduced, covering weight-113 CNFs for A006614 (Carlo Corti).

See outputs/reduce.md for the mathematical premises and orbit argument.
Cells retain IDs 1..256. A prefix fixes cells 49..256 in row-major order.
No solver is invoked by this module. Standard library only.
"""

import argparse
from itertools import combinations
import os
from pathlib import Path
from tempfile import TemporaryDirectory

MARKS = ((1, 0, 2, 4), (1, 1, 1, 4), (1, 1, 2, 3), (1, 2, 0, 4),
         (1, 2, 1, 3), (1, 2, 2, 2), (2, 0, 1, 4), (2, 1, 0, 4),
         (2, 1, 1, 3), (3, 0, 0, 4))
DEPTH = 208


def neg(literal):
    return not literal if type(literal) is bool else -literal


class Formula:
    """Existential CNF counters. Boolean constants are distinct from literal 1."""

    def __init__(self, cells):
        self.cursor = cells + 1
        self.clauses = []

    def fresh(self):
        value = self.cursor
        self.cursor += 1
        return value

    def add(self, *clause):
        result = []
        seen = set()
        for literal in clause:
            if type(literal) is bool:
                if literal:
                    return
                continue
            if -literal in seen:
                return
            if literal not in seen:
                result.append(literal)
                seen.add(literal)
        self.clauses.append(result)

    def conjunction(self, a, b):
        if type(a) is bool:
            return b if a else False
        if type(b) is bool:
            return a if b else False
        if a == b:
            return a
        if a == -b:
            return False
        z = self.fresh()
        self.add(-z, a)
        self.add(-z, b)
        self.add(z, -a, -b)
        return z

    def threshold_step(self, a, b, c):
        """Return z iff a OR (b AND c), including constant boundaries."""
        if a is True or b is True and c is True:
            return True
        if b is False or c is False:
            return a
        if a is False:
            return self.conjunction(b, c)
        z = self.fresh()
        self.add(neg(a), z)
        self.add(neg(b), neg(c), z)
        self.add(-z, a, b)
        self.add(-z, a, c)
        return z

    def thresholds(self, bits, k):
        previous = [True] + [False] * k
        for bit in bits:
            previous = [True] + [self.threshold_step(previous[j], bit, previous[j-1])
                                  for j in range(1, k+1)]
        return previous[1:]

    def at_most(self, bits, k):
        """Sequential implication counter; auxiliary existence iff sum<=k."""
        bits = list(bits)
        k -= sum(bit is True for bit in bits)
        bits = [bit for bit in bits if type(bit) is not bool]
        if k < 0:
            self.add()
            return
        if k >= len(bits):
            return
        if k == 0:
            for bit in bits:
                self.add(neg(bit))
            return
        previous = [False] * k
        for i, bit in enumerate(bits):
            self.add(neg(bit), neg(previous[-1]))
            if i == len(bits)-1:
                break
            current = [self.fresh() if j <= i else False for j in range(k)]
            self.add(neg(bit), current[0])
            for j in range(k):
                self.add(neg(previous[j]), current[j])
                if j:
                    self.add(neg(bit), neg(previous[j-1]), current[j])
            previous = current

    def exactly(self, bits, count):
        self.at_most(bits, count)
        self.at_most([neg(b) for b in bits], len(bits)-count)

    def less_equal(self, less, greater):
        """MSB-first lex order, with prefix-equality implications."""
        equal = True
        for i, (a, b) in enumerate(zip(less, greater, strict=True)):
            self.add(neg(equal), neg(a), b)
            if i+1 < len(less):
                following = self.fresh()
                self.add(neg(equal), a, b, following)
                self.add(neg(equal), neg(a), neg(b), following)
                equal = following

    def dimacs(self):
        lines = [f"p cnf {self.cursor-1} {len(self.clauses)}\n"]
        lines.extend(" ".join(map(str, cl)) + (" " if cl else "") + "0\n"
                     for cl in self.clauses)
        return "".join(lines).encode("ascii")

    def write(self, base):
        Path(str(base)+".cnf").write_bytes(self.dimacs())


def build(rows, columns, weights, fixed, groups, deficit=None):
    f = Formula(rows*columns)
    cells = [[i*columns+j+1 for j in range(columns)] for i in range(rows)]
    for i, row in enumerate(fixed):
        for j, bit in enumerate(row):
            f.add(cells[i][j] if bit == "1" else -cells[i][j])
            cells[i][j] = bit == "1"
    for row, weight in zip(cells, weights, strict=True):
        f.exactly(row, weight)
    for a, b in combinations(cells, 2):
        f.at_most([f.conjunction(x, y) for x, y in zip(a, b, strict=True)], 3)
    for i in range(rows-1):
        if weights[i] == weights[i+1]:
            f.less_equal(cells[i+1], cells[i])
    start = 0
    for length in groups:
        for j in range(start, start+length-1):
            f.less_equal([r[j+1] for r in cells], [r[j] for r in cells])
        start += length
    if deficit is not None:
        missing = [neg(t) for row in cells[len(fixed):]
                   for t in f.thresholds(row[:8], 3)]
        f.at_most(missing, deficit)
    return f


def make_formula(rows, columns, first_weight, other_weight):
    """Small-fixture API: heavy-row normalization, no target-specific cuts."""
    if not (2 <= rows <= 16 and 4 <= columns <= 16 and
            0 <= other_weight <= first_weight <= columns):
        raise ValueError("unsupported fixture dimensions/profile")
    return build(rows, columns, [first_weight]+[other_weight]*(rows-1),
                 ["1"*first_weight+"0"*(columns-first_weight)],
                 (first_weight, columns-first_weight))


def fixed_rows(case):
    if type(case) is not int or not 0 <= case < len(MARKS):
        raise ValueError("case must be an integer in 0..9")
    third = "".join("1"*k+"0"*(n-k) for n, k in zip((3, 5, 4, 4), MARKS[case]))
    return ["1111111100000000", "1110000011110000", third]


def validate_prefix(prefix):
    if not isinstance(prefix, str) or len(prefix) > DEPTH or set(prefix)-{"0", "1"}:
        raise ValueError("prefix must contain 0..208 binary digits")
    return prefix


def make_case(case, prefix=""):
    fixed = fixed_rows(case)
    validate_prefix(prefix)
    h = fixed[2][:8].count("1")
    f = build(16, 16, [8]+[7]*15, fixed, (3, 5, 4, 4), deficit=h+2)
    for cell, bit in enumerate(prefix, 49):
        f.add(cell if bit == "1" else -cell)
    return f


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path, help="new .cnf file, never replaced")
    p.add_argument("--case", type=int, required=True, choices=range(10))
    p.add_argument("--prefix", default="", help="binary values for cells 49 onward")
    a = p.parse_args()
    try:
        validate_prefix(a.prefix)
        if a.output.suffix != ".cnf" or os.path.lexists(a.output):
            raise ValueError("destination must be a new .cnf file")
        body = make_case(a.case, a.prefix).dimacs()
        with TemporaryDirectory(dir=a.output.parent) as directory:
            temporary = Path(directory)/"f.cnf"
            temporary.write_bytes(body)
            os.link(temporary, a.output)
    except (OSError, ValueError) as error:
        p.exit(1, f"Generation failed: {error}\n")


if __name__ == "__main__":
    main()
