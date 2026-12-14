"""Public checks and optional fresh refutations for A006614."""
from collections import Counter
import csv
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

if not __debug__:
    raise SystemExit("Enable assertions")
sys.path.insert(0, str(Path("check").resolve()))
from proof import digest, native_limits, verify
from witness import verify as witness
from small import oracle, require_status, solve_fixture, truth_tables
from a006614 import make_case, make_formula


def inventory():
    def walk(directory):
        for p in sorted(directory.iterdir()):
            assert not p.is_symlink(), p
            if p.is_dir():
                if p != Path(".git"):
                    yield from walk(p)
            elif p != Path("SHA256.txt"):
                assert p.is_file(), p
                yield f"{digest(p)}  {p}\n"
    assert "".join(walk(Path("."))).encode() == Path("SHA256.txt").read_bytes(), "inventory mismatch"


def data():
    rows = ["".join(str(1-(u & v).bit_count()%2) for v in range(1, 16))
            + str(int(u == 15)) for u in range(1, 16)] + ["1101000100000011"]
    witness(rows, 112)
    words = [int(r, 2) for r in rows]
    hist = Counter((a & b).bit_count() for a, b in combinations(words, 2))
    assert hist == {1:4, 2:1, 3:115}
    matrix = "\n".join(rows) + "\n"
    assert matrix in Path("paper/A006614_v3.tex").read_text()
    a = Path("data/a006614.txt").read_bytes()
    header = """# A006614 documentary extremal witness for n = 16.
# Scientific author: Carlo Corti.
# Header columns are n, a(n), and witness weight.
# The next n rows each contain n binary entries.
# The matrix avoids an all-one block on two rows and four columns.
# It proves the lower bound; the three-root exclusion proves optimality.
16 113 112
"""
    assert a == (header + matrix + "\n").encode()
    terms = [14,21,26,32,41,48,56,67] + [m+1 for m in (73,81,92,105,112)]
    assert Path("data/b006614.txt").read_bytes() == (
        "".join(f"{n} {x}\n" for n,x in enumerate(terms,4)) + "\n").encode()
    print("Witness and table PASS. The upper bound requires the exclusions.")


def table(path):
    with open(path, newline="") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def evidence():
    times = table("data/times.tsv")
    assert [int(r["segment"]) for r in times] == list(range(13,27))
    assert round(sum(float(r["elapsed_s"]) for r in times)) == 44423
    assert round(sum(float(r[k]) for r in times for k in ("user_s","system_s"))) == 44229
    assert times[-1]["required_total"] == "1085"
    leaves = table("src/leaves.tsv")
    assert sorted(r["proof_id"] for r in leaves) == [f"{i:06}.p" for i in range(865,1950)]
    for case,d,u,depth in [(7,31,32,34),(8,426,407,43),(9,99,90,54)]:
        group = [r for r in leaves if int(r["case"]) == case]
        assert Counter(r["mode"] for r in group) == {"D":d, "U":u}
        assert max(len(r["prefix"]) for r in group) == depth
    native = [r for r in leaves if r["mode"] == "D"]
    logs = table("data/native.tsv")
    assert [r["proof_id"] for r in logs] == [r["proof_id"] for r in native]
    assert all(r["exit"] == "0" for r in logs)
    return native


def backward(root, checker_hash, body, solver=None):
    with TemporaryDirectory(dir=root) as tmp:
        cnf, proof, log = (Path(tmp)/name for name in ("f.cnf", "p.drat", "v.log"))
        cnf.write_bytes(body)
        if solver:
            result = subprocess.run([solver, "--sat", "--no-color", "--time=600", cnf, proof],
                                    capture_output=True, text=True, timeout=610,
                                    stdin=subprocess.DEVNULL, preexec_fn=native_limits)
            require_status(result, False)
        else:
            proof.write_bytes(b"1 0\n0\n")
        receipt = verify(cnf, proof, root/"drat-trim", log, 600,
                         expected_hash=sha256(body).hexdigest(), expected_size=len(body),
                         expected_checker_hash=checker_hash)
        assert receipt["status"] == "VERIFIED_UNSAT"
        assert receipt["checker_mode"] == "default backward UNSAT"


def main(mode, kissat):
    assert mode in ("check", "sample", "reproduce")
    inventory()
    data()
    native = evidence()
    assert truth_tables() == 910
    for script in ("check/check_reduce.py", "check/check_pair.py", "src/check_leaves.py"):
        subprocess.run([sys.executable, "-B", script], check=True)
    with TemporaryDirectory(prefix="a006614-") as tmp:
        root = Path(tmp)
        subprocess.run(["make", "all", "BUILD_DIR="+tmp], check=True)
        checker_hash = digest(root/"drat-trim")
        backward(root, checker_hash, b"p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n")
        print("Bounded checks PASS including a two-variable DRAT test.")
        if mode == "check":
            return
        solver = Path(shutil.which(kissat) or kissat).resolve()
        assert digest(solver) == "21da5d984e38b74f620f14c62442f834f27b9158decdb722540d97f98aac93a1"
        for first in range(5):
            for other in range(first+1):
                dims = (3, 4, first, other)
                _, _, solved = solve_fixture(root, solver, dims)
                require_status(solved, oracle(*dims))
        backward(root, checker_hash, make_formula(6,8,6,5).dimacs(), solver)
        print("15 small comparisons and fresh 6 x 8 proof PASS.")
        if mode == "sample":
            return
        for i, row in enumerate(native, 1):
            body = make_case(int(row["case"]), row["prefix"]).dimacs()
            assert sha256(body).hexdigest() == row["cnf_sha256"]
            backward(root, checker_hash, body, solver)
            print(i, row["proof_id"], "verified", flush=True)
        assert len(native) == 556
        print("All 529 UP and 556 fresh DRAT exclusions verified.")


if __name__ == "__main__":
    main(*sys.argv[1:])
