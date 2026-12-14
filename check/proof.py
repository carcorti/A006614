"""Verify a reduced A006614 case/prefix against a regenerated exact CNF."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import resource
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from a006614 import make_case

PROOF_CAP = 128 * 1024**2
RAM_CAP = 32 * 1024**3
# Kissat's default bounded variable addition can introduce fresh proof variables.
# Bound native signed-int arithmetic and maxVar-indexed storage independently
# of the DIMACS input domain. A syntactically allowed extension still needs RAT.
VARIABLE_CAP = 1 << 20
BACKWARD = "c detected empty clause; start verification via backward checking"


def digest(path):
    if not path.is_file():
        raise ValueError(f"expected a regular file: {path}")
    checksum = sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            checksum.update(chunk)
    return checksum.hexdigest()


def check_verdict(log, returncode, *, timeout=None):
    statuses = []
    backward = False
    errors = False
    # Universal newlines handle the checker's CR-prefixed progress and verdict lines.
    with log.open(encoding="ascii", newline=None) as lines:
        for record in lines:
            line = record.rstrip("\n")
            if line.startswith("s "):
                statuses.append(line)
            backward |= line == BACKWARD
            errors |= line.startswith((
                "c ERROR", "c MEMOUT", "c illegal literal",
                "c WARNING: wrong binary prefix", "c WARNING: early EOF",
                "c WARNING: parsing mismatch",
            ))
    if timeout is not None and returncode == 0 and statuses == ["s TIMEOUT"] and not errors:
        raise subprocess.TimeoutExpired("drat-trim (native time limit)", timeout)
    if returncode != 0 or statuses != ["s VERIFIED"] or not backward or errors:
        raise ValueError(f"no verified backward refutation; checker exit {returncode}; see {log}")


def unit_conflict(formula):
    """Independent input-only unit propagation, including an initial empty clause.

    No proof bytes or checker output can make this path accept. Each queued
    literal is forced by a remaining unit of the exact hash-bound input.
    """
    clauses = [list(map(int, line.split()[:-1]))
               for line in formula.decode("ascii").splitlines()[1:]]
    occurrences = {}
    counts, parity, satisfied, queue = [], [], [], []
    for i, clause in enumerate(clauses):
        if not clause:
            return True
        counts.append(len(clause))
        value = 0
        for literal in clause:
            value ^= literal
            occurrences.setdefault(literal, []).append(i)
        parity.append(value)
        satisfied.append(False)
        if len(clause) == 1:
            queue.append(clause[0])
    assigned = set()
    while queue:
        literal = queue.pop()
        if -literal in assigned:
            return True
        if literal in assigned:
            continue
        assigned.add(literal)
        for i in occurrences.get(literal, ()):
            satisfied[i] = True
        for i in occurrences.get(-literal, ()):
            if satisfied[i]:
                continue
            counts[i] -= 1
            parity[i] ^= -literal
            if counts[i] == 0:
                return True
            if counts[i] == 1:
                queue.append(parity[i])
    return False


def native_limits():
    resource.setrlimit(resource.RLIMIT_AS, (RAM_CAP, RAM_CAP))
    resource.setrlimit(resource.RLIMIT_FSIZE, (PROOF_CAP, PROOF_CAP))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


def proof_domain(path, variables):
    """Reject truncated/oversized integer encodings before the native C parser.

    Fresh DRAT variables are admitted up to VARIABLE_CAP, including identifiers
    absent from the input. This is a numeric/grammar preflight, never a proof
    check. Native backward RAT verification remains mandatory.
    """
    if type(variables) is not int or not 1 <= variables <= VARIABLE_CAP:
        raise ValueError("input variable count outside supported numeric domain")
    with path.open("rb") as stream:
        # Match the retained checker's first-12-byte grammar heuristic, including
        # ASCII d-first proofs and binary d-first clauses with small literals.
        prefix = stream.read(12)
        ascii_bytes = b"\n\r -0123456789cd"
        comment = prefix.startswith(b"c ")
        binary = any(byte not in ascii_bytes and not
                     (i >= 2 and comment and 65 <= byte <= 122)
                     for i, byte in enumerate(prefix))
        stream.seek(0)
        if not binary:
            for line in stream:
                tokens = line.split()
                if not tokens or tokens[0] == b"c":
                    continue
                if tokens[0] == b"d":
                    tokens = tokens[1:]
                if not tokens or tokens[-1] != b"0":
                    raise ValueError("incomplete ASCII proof clause")
                for token in tokens[:-1]:
                    if re.fullmatch(rb"-?[1-9][0-9]*", token) is None or abs(int(token)) > VARIABLE_CAP:
                        raise ValueError("proof literal outside supported numeric domain")
            return "ascii"
        data = (byte for block in iter(lambda: stream.read(1024**2), b"") for byte in block)
        for action in data:
            if action not in (97, 100):
                raise ValueError("invalid binary proof action")
            while True:
                value = shift = 0
                while True:
                    byte = next(data, None)
                    if byte is None:
                        raise ValueError("truncated binary proof")
                    value |= (byte & 127) << shift
                    if value > 2*VARIABLE_CAP+1 or shift > 28:
                        raise ValueError("proof literal outside supported numeric domain")
                    if byte < 128:
                        break
                    shift += 7
                if value == 0:
                    break
                if value < 2:
                    raise ValueError("invalid binary proof literal")
        return "binary"


def verify(cnf, proof, checker, log, timeout, *, expected_hash, expected_size,
           expected_checker_hash):
    """Run the checker on a private, hash-checked copy of the exact formula."""
    if not cnf.is_file() or cnf.stat().st_size != expected_size:
        raise ValueError("CNF does not have the expected file size")
    with cnf.open("rb") as stream:
        formula = stream.read(expected_size + 1)
    if sha256(formula).hexdigest() != expected_hash:
        raise ValueError("CNF SHA-256 does not match the expected formula")
    if not proof.is_file() or proof.stat().st_size > PROOF_CAP:
        raise ValueError("expected a regular DRAT file of at most 128 MiB")

    proof = proof.resolve()
    checker = checker.resolve()
    checker_hash = digest(checker)
    if checker_hash != expected_checker_hash:
        raise ValueError("checker SHA-256 does not match the trusted build")
    proof_hash = digest(proof)
    if unit_conflict(formula):
        # The native predecessor has distinct initial-UNSAT exits, including
        # exit 1 for an empty input clause. Prove this case independently.
        with log.open("x", encoding="ascii") as output:
            output.write("Input-only unit propagation: contradiction\n")
        if digest(proof) != proof_hash or digest(checker) != checker_hash:
            raise ValueError("proof or checker changed during verification")
        return {"status": "VERIFIED_UNSAT", "cnf_sha256": expected_hash,
                "proof_sha256": proof_hash, "checker_sha256": checker_hash,
                "checker_log_sha256": digest(log), "checker_exit": None,
                "checker_mode": "independent input unit propagation",
                "timeout_seconds": timeout}
    if proof.stat().st_size == 0:
        raise ValueError("empty proof without an input unit contradiction")
    proof_format = proof_domain(proof, int(formula.splitlines()[0].split()[2]))
    with TemporaryDirectory(prefix="a006614-proof-") as directory:
        checked_cnf = Path(directory) / "f.cnf"
        checked_cnf.write_bytes(formula)
        # A trailing -I leaves this checker at binMode=-1 and disables comment
        # skipping. ASCII uses its matching autodetection; only binary is forced.
        command = [str(checker), str(checked_cnf), str(proof)]
        if proof_format == "binary":
            command.append("-i")
        command.extend(["-t", str(min(timeout+5, 2_147_483_647))])
        with log.open("xb") as output:
            result = subprocess.run(
                command, stdin=subprocess.DEVNULL, stdout=output,
                stderr=subprocess.STDOUT, timeout=timeout, check=False,
                preexec_fn=native_limits,
            )
        check_verdict(log, result.returncode, timeout=timeout)
        if digest(checked_cnf) != expected_hash:
            raise ValueError("checked CNF changed during verification")
    if digest(proof) != proof_hash or digest(checker) != checker_hash:
        raise ValueError("proof or checker changed during verification")

    return {
        "status": "VERIFIED_UNSAT",
        "cnf_sha256": expected_hash,
        "proof_sha256": proof_hash,
        "checker_sha256": checker_hash,
        "checker_log_sha256": digest(log),
        "checker_exit": result.returncode,
        "checker_mode": "default backward UNSAT",
        "timeout_seconds": timeout,
    }


def parse_digest(value):
    if re.fullmatch(r"[0-9a-fA-F]{64}", value) is None:
        raise argparse.ArgumentTypeError("expected a SHA-256 digest of 64 hex digits")
    return value.lower()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cnf", type=Path)
    parser.add_argument("proof", type=Path)
    parser.add_argument("log", type=Path, help="new file for checker output")
    parser.add_argument("--checker", type=Path, required=True, help="trusted DRAT-trim build")
    parser.add_argument("--checker-sha256", type=parse_digest, required=True,
                        help="independently recorded SHA-256 of the trusted checker build")
    parser.add_argument("--timeout", type=int, required=True,
                        help="checker subprocess wall time limit in seconds")
    parser.add_argument("--case", type=int, required=True, choices=range(10))
    parser.add_argument("--prefix", default="")
    args = parser.parse_args()
    if not 1 <= args.timeout <= 2_147_483_647:
        parser.error("--timeout must be a positive signed 32-bit integer")
    try:
        formula = make_case(args.case, args.prefix).dimacs()
        result = verify(
            args.cnf, args.proof, args.checker, args.log, args.timeout,
            expected_hash=sha256(formula).hexdigest(), expected_size=len(formula),
            expected_checker_hash=args.checker_sha256,
        )
        result.update(case=args.case, prefix=args.prefix)
    except subprocess.TimeoutExpired:
        parser.exit(1, f"Proof verification timed out; see {args.log}\n")
    except (OSError, ValueError) as error:
        parser.exit(1, f"Proof verification failed: {error}\n")
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
