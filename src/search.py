"""Bounded manual A006614 search groups with certified, resumable cell partitions.

Carlo Corti. Linux/Python standard library. No campaign starts on import.
init/status/recover/run are separate operations. No b-file is edited.
"""

import argparse
from copy import deepcopy
import fcntl
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import time

from a006614 import make_case, DEPTH

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"check"))
from cover import audit, partition, require, required_roots, NODE_CAP, COVER_ID, SCHEMA
from proof import digest, verify, native_limits, PROOF_CAP
from witness import read_model, verify as witness_verify

DISK_CAP = 64*1024**3
STATE_CAP = 16*1024**2
KISSAT_HASH = "21da5d984e38b74f620f14c62442f834f27b9158decdb722540d97f98aac93a1"
TRANSIENT = ("f.cnf", "p.drat", "s.log", "v.log", "next", "w.tmp")
SERVICE_RESERVE = 30


class BudgetExpired(Exception):
    pass


def alarm(signum, frame):
    raise BudgetExpired("group wall-clock budget expired")


def identity(kissat, checker):
    require(digest(kissat) == KISSAT_HASH, "Kissat must be the pinned 4.0.4 build")
    sources = ("src/a006614.py", "src/search.py", "check/proof.py", "check/cover.py",
               "check/witness.py", "check/drat-trim.c", "Makefile")
    return {"sources": {p: digest(ROOT/p) for p in sources},
            "kissat_sha256": digest(kissat), "checker_sha256": digest(checker),
            "python": sys.version}


def unique(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "duplicate JSON key")
        result[key] = value
    return result


def load(work):
    path = work/"state"
    require(path.is_file() and not path.is_symlink() and path.stat().st_size <= STATE_CAP,
            "state file/cap")
    return json.loads(path.read_text(encoding="ascii"), object_pairs_hook=unique,
                      parse_constant=lambda _: require(False, "nonfinite JSON"))


def store(work, state):
    body = (json.dumps(state, sort_keys=True, indent=2, allow_nan=False)+"\n").encode("ascii")
    require(len(body) <= STATE_CAP, "state capacity reached")
    with (work/"next").open("xb") as stream:
        stream.write(body)
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(work/"next", work/"state")
    sync_directory(work)


def sync_directory(work):
    fd = os.open(work, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def publish_witness(work, rows, *, replace_uncommitted=False):
    """Publish verified matrix bytes durably before any state can refer to them."""
    witness_verify(rows, 113)
    require(replace_uncommitted or not (work/"w113.txt").exists(), "witness already exists")
    with (work/"w.tmp").open("xb") as output:
        output.write(("\n".join(rows)+"\n").encode("ascii"))
        output.flush()
        os.fsync(output.fileno())
    os.replace(work/"w.tmp", work/"w113.txt")
    sync_directory(work)
    return digest(work/"w113.txt")


def inventory(work):
    total = 0
    for path in work.iterdir():
        require(path.is_file() and not path.is_symlink() and path.stat().st_nlink == 1,
                "unsafe work-directory member")
        require(path.name in ("state", "lock", "prior", "w113.txt")+TRANSIENT or
                re.fullmatch(r"[0-9]{6}\.[pl]", path.name) is not None, "unknown work member")
        total += path.stat().st_size
    require(total <= DISK_CAP, "aggregate disk cap exceeded")
    return total


def fresh(identity_record, *, three_roots=False):
    state = {"schema": "A006614-reduced-1", "identity": identity_record,
            "checker_sha256": identity_record["checker_sha256"], "next": 0,
            "active": None, "witness_sha256": None,
            "frontier": [{"case": c, "prefix": "", "receipt": None} for c in range(10)]}
    if three_roots:
        state.update(schema=SCHEMA, cover=COVER_ID, prior_sha256=None)
    return state


def adopted(state, current, previous_hash):
    """Pure successor construction; caller must authenticate/audit old bytes."""
    require(required_roots(state) == tuple(range(10)), "adopt requires legacy state")
    previous = deepcopy(current)
    previous["sources"]["src/search.py"] = "546f78afc1efa95b28986fc52c8c444dd6244b2896acc883eb291ce428afc27a"
    previous["sources"]["check/cover.py"] = "ebbfe66e800beb07c291c3c9d83f5e4741d8f5b3ac271fbef9cb35dfbe239878"
    previous["sources"]["Makefile"] = "f9351d9539083a4ba8fbb6e47ef729c07bacd7fdeeff596992d8ff8046c735bb"
    require(state["identity"] == previous, "adopt requires accepted R07 identity")
    require(state.get("active") is None and state.get("witness_sha256") is None,
            "cannot adopt interrupted or concluded state")
    require(isinstance(previous_hash, str) and
            re.fullmatch(r"[0-9a-f]{64}", previous_hash), "expected previous state hash")
    result = deepcopy(state)
    result.update(schema=SCHEMA, cover=COVER_ID, prior_sha256=previous_hash,
                  identity=deepcopy(current))
    return result


def adopt(work, state, current, previous_hash, generator=make_case):
    """Explicit one-time R07 transition. Never invoked by run or recovery."""
    require(not any((work/p).exists() for p in TRANSIENT), "unclean adopt input")
    body = (work/"state").read_bytes()
    require(sha256(body).hexdigest() == previous_hash, "previous checkpoint changed")
    successor = adopted(state, current, previous_hash)
    audit(work, state, generator, current["checker_sha256"])
    prior = work/"prior"
    if prior.exists():
        require(prior.is_file() and not prior.is_symlink() and prior.stat().st_nlink == 1
                and prior.read_bytes() == body, "existing prior differs; STOP")
    else:
        with prior.open("xb") as stream:
            stream.write(body)
            stream.flush()
            os.fsync(stream.fileno())
        sync_directory(work)
    store(work, successor)
    return successor


def split(state, index):
    leaf = state["frontier"][index]
    require(leaf["receipt"] is None and len(leaf["prefix"]) < DEPTH,
            "cannot split a certified or fully fixed leaf")
    require(len(state["frontier"]) < NODE_CAP, "frontier capacity reached")
    state["frontier"][index:index+1] = [
        {"case": leaf["case"], "prefix": leaf["prefix"]+b, "receipt": None}
        for b in "01"]
    partition(state["frontier"])


def clean_transient(work):
    for name in TRANSIENT:
        path = work/name
        if path.exists():
            require(path.is_file() and not path.is_symlink(), "unsafe transient")
            path.unlink()


def recover(work, state):
    """Explicitly discard only interrupted/uncommitted service output."""
    # Consolidate a positive result BEFORE discarding its only raw SAT model.
    if state["witness_sha256"] is None:
        final = work/"w113.txt"
        rows = None
        if final.exists():
            try:
                candidate = final.read_text(encoding="ascii").splitlines()
                witness_verify(candidate, 113)
                with final.open("rb") as payload:
                    os.fsync(payload.fileno())
                state["witness_sha256"] = digest(final)
            except ValueError:
                # Legacy uncommitted partial final: salvage the full solver model.
                rows = read_model(work/"s.log")
                witness_verify(rows, 113)
        else:
            for name in ("w.tmp", "s.log"):
                if (work/name).exists():
                    try:
                        candidate = (read_model(work/name) if name == "s.log" else
                                     (work/name).read_text(encoding="ascii").splitlines())
                        witness_verify(candidate, 113)
                    except ValueError:
                        continue  # Uncommitted incomplete output proves no witness.
                    rows = candidate
                    break
        if rows is not None:
            if (work/"w.tmp").exists():
                (work/"w.tmp").unlink()
            state["witness_sha256"] = publish_witness(work, rows, replace_uncommitted=True)
    else:
        require(digest(work/"w113.txt") == state["witness_sha256"], "witness identity")
        witness_verify((work/"w113.txt").read_text(encoding="ascii").splitlines(), 113)
    kept = {r["receipt"]["file"] for r in state["frontier"] if r["receipt"] is not None}
    kept |= {name[:6]+".l" for name in list(kept)}
    for path in work.iterdir():
        if re.fullmatch(r"[0-9]{6}\.[pl]", path.name) and path.name not in kept:
            path.unlink()
    clean_transient(work)
    state["active"] = None
    store(work, state)


def run_group(work, state, kissat, checker, seconds, solve_slice, check_slice,
              generator=make_case, max_attempts=NODE_CAP, *, deadline=None,
              reserve=SERVICE_RESERVE):
    """Small tests may substitute a disclosed formula generator; CLI never does."""
    # main passes its original absolute deadline, including startup/audit time.
    if deadline is None:
        deadline = time.monotonic()+seconds  # Direct small-fixture API only.
    require(state["active"] is None and not any((work/p).exists() for p in TRANSIENT),
            "interrupted work: use recover explicitly")
    require(state["witness_sha256"] is None, "a witness is already recorded")
    for _ in range(max_attempts):
        roots = required_roots(state)
        pending = [i for i, leaf in enumerate(state["frontier"])
                   if leaf["receipt"] is None and leaf["case"] in roots]
        if not pending:
            return "ALL_CERTIFIED"
        if deadline-time.monotonic() <= solve_slice+check_slice+reserve:
            return "TIME_RESERVE"
        # Reserve proof, solver log, checker log and both atomic state copies.
        if inventory(work)+3*PROOF_CAP+2*STATE_CAP+1024**2 > DISK_CAP:
            return "DISK_RESERVE"
        if state["next"] >= NODE_CAP:
            return "RECEIPT_CAPACITY"
        i = pending[0]
        leaf = state["frontier"][i]
        state["active"] = {"case": leaf["case"], "prefix": leaf["prefix"]}
        store(work, state)
        formula = generator(leaf["case"], leaf["prefix"]).dimacs()
        (work/"f.cnf").write_bytes(formula)
        command = [str(kissat), "--sat", "--no-color", f"--time={solve_slice}",
                   str(work/"f.cnf"), str(work/"p.drat")]
        timed_out = False
        with (work/"s.log").open("xb") as log:
            try:
                solved = subprocess.run(command, stdin=subprocess.DEVNULL, stdout=log,
                                        stderr=subprocess.STDOUT, timeout=solve_slice,
                                        preexec_fn=native_limits, check=False)
                code = solved.returncode
            except subprocess.TimeoutExpired:
                timed_out, code = True, None
        require((work/"s.log").stat().st_size <= PROOF_CAP, "solver log cap")
        lines = (work/"s.log").read_text(encoding="ascii").splitlines()
        statuses = [s for s in lines if s.startswith("s ")]
        stop = None
        def subdivide():
            if len(state["frontier"]) >= NODE_CAP or len(leaf["prefix"]) >= DEPTH:
                return "PARTITION_LIMIT"
            split(state, i)
            return None
        if code == 10:
            require(statuses == ["s SATISFIABLE"], "contradictory SAT status")
            rows = read_model(work/"s.log")
            state["witness_sha256"] = publish_witness(work, rows)
        elif code == 20:
            require(statuses == ["s UNSATISFIABLE"], "contradictory UNSAT status")
            try:
                receipt = verify(work/"f.cnf", work/"p.drat", checker, work/"v.log",
                                 check_slice, expected_hash=sha256(formula).hexdigest(),
                                 expected_size=len(formula),
                                 expected_checker_hash=state["checker_sha256"])
            except subprocess.TimeoutExpired:
                # Solver's UNSAT alone closes nothing; keep coverage by splitting.
                stop = subdivide()
            else:
                require((work/"v.log").stat().st_size <= 4*1024**2, "checker log cap")
                name = f"{state['next']:06d}"
                require(not (work/(name+".p")).exists() and not (work/(name+".l")).exists(),
                        "uncommitted receipt files: recover explicitly")
                for path in (work/"p.drat", work/"v.log"):
                    with path.open("rb") as payload:
                        os.fsync(payload.fileno())
                os.rename(work/"p.drat", work/(name+".p"))
                os.rename(work/"v.log", work/(name+".l"))
                receipt["file"] = name+".p"
                leaf["receipt"] = receipt
                state["next"] += 1
        else:
            require(timed_out or code in (0, -signal.SIGXFSZ),
                    f"unexpected solver exit {code}; interrupted evidence retained")
            # A hard external cutoff can catch an incomplete SAT/UNSAT summary.
            # It still closes nothing; trust no verdict without the required exit.
            require(not statuses or statuses == ["s UNKNOWN"] or timed_out and
                    statuses in (["s SATISFIABLE"], ["s UNSATISFIABLE"]), "unexpected solver status")
            stop = subdivide()
        state["active"] = None
        store(work, state)
        clean_transient(work)
        if state["witness_sha256"] is not None:
            return "WITNESS"
        if stop:
            return stop
    return "NODE_BUDGET"


def report(work, state, generator, checker_hash):
    done = audit(work, state, generator, checker_hash)
    return _summary(work, state, done)


def _summary(work, state, done):
    """Only after audit (and, within run, native verification of every new receipt).

    The exclusive operator lock/stable-file contract lets main reuse that audit;
    it never samples or omits validation of pre-existing certified leaves.
    """
    partition(state["frontier"])
    roots = required_roots(state)
    if state["witness_sha256"] is not None:
        require(digest(work/"w113.txt") == state["witness_sha256"], "witness identity")
        witness_verify((work/"w113.txt").read_text(encoding="ascii").splitlines(), 113)
        return {"status": "CHECKED_WITNESS", "a16": 114}
    pending = sum(r["receipt"] is None and r["case"] in roots for r in state["frontier"])
    result = {"status": ("CERTIFIED_COVER" if state["schema"] == SCHEMA else
                         "CERTIFIED_ALL_ROOTS") if pending == 0 else "INCOMPLETE",
            "a16": 113 if pending == 0 else None,
            "verified_leaves": done, "pending_leaves": len(state["frontier"])-done,
            "interrupted": state["active"] is not None or any((work/p).exists() for p in TRANSIENT),
            "native_receipts": "hash/log readback, not a fresh native proof replay"}
    if state["schema"] == SCHEMA:
        selected = [r for r in state["frontier"] if r["case"] in roots]
        result.update(cover=COVER_ID, required_roots=list(roots),
                      required_verified_leaves=sum(r["receipt"] is not None for r in selected),
                      required_pending_leaves=pending,
                      outside_cover_pending_leaves=result["pending_leaves"]-pending)
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("operation", choices=("init", "status", "recover", "run", "adopt"))
    p.add_argument("work", type=Path)
    p.add_argument("--kissat", type=Path, required=True)
    p.add_argument("--checker", type=Path, required=True)
    p.add_argument("--checker-sha256", required=True)
    p.add_argument("--previous-state-sha256", help="required only for explicit R07 adoption")
    p.add_argument("--seconds", type=int, help="run group wall budget, 10..3600 seconds")
    p.add_argument("--solve-slice", type=int, help="native solve limit, default120 seconds")
    p.add_argument("--check-slice", type=int, help="native check limit, default60 seconds")
    p.add_argument("--reserve", type=int, help="per-node service allowance, default30 seconds, range1..600")
    p.add_argument("--nodes", type=int, help="maximum attempted nodes per group, default4096")
    a = p.parse_args()
    work = state = None
    try:
        require((a.operation == "adopt") == (a.previous_state_sha256 is not None),
                "adopt alone requires --previous-state-sha256")
        if a.operation == "run":
            a.solve_slice = 120 if a.solve_slice is None else a.solve_slice
            a.check_slice = 60 if a.check_slice is None else a.check_slice
            a.reserve = SERVICE_RESERVE if a.reserve is None else a.reserve
            a.nodes = NODE_CAP if a.nodes is None else a.nodes
            require(a.seconds is not None and 10 <= a.seconds <= 3600 and
                    1 <= a.solve_slice <= 600 and 1 <= a.check_slice <= 600 and
                    1 <= a.reserve <= 600 and
                    1 <= a.nodes <= NODE_CAP and
                    a.seconds > a.solve_slice+a.check_slice+a.reserve, "run time bounds")
            deadline = time.monotonic()+a.seconds
            signal.signal(signal.SIGALRM, alarm)
            signal.setitimer(signal.ITIMER_REAL, max(0.001, deadline-time.monotonic()))
        require(digest(a.checker) == a.checker_sha256, "trusted checker hash mismatch")
        current = identity(a.kissat, a.checker)
        if a.operation != "run":
            require(all(x is None for x in (a.seconds, a.solve_slice, a.check_slice, a.nodes, a.reserve)),
                    "time/slice/reserve/node options are only valid for run")
        if a.operation == "init":
            a.work.mkdir(parents=False, exist_ok=False)
        work = a.work.resolve(strict=True)
        require(work.is_dir() and not a.work.is_symlink(), "work must be a real directory")
        # Inventory precedes opening lock so a symlink can never redirect output.
        inventory(work)
        with (work/"lock").open("a+b") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            group_stop = None
            if a.operation == "init":
                state = fresh(current, three_roots=True)
                store(work, state)
            else:
                state = load(work)
                if a.operation == "adopt":
                    state = adopt(work, state, current, a.previous_state_sha256)
                require(state["identity"] == current, "source/tool/runtime identity changed")
                if a.operation != "adopt":
                    audit(work, state, make_case, current["checker_sha256"])
                if a.operation == "recover":
                    recover(work, state)
                elif a.operation == "run":
                    group_stop = run_group(work, state, a.kissat.resolve(), a.checker.resolve(),
                                           a.seconds, a.solve_slice, a.check_slice, generator=make_case,
                                           max_attempts=a.nodes,
                                           deadline=deadline, reserve=a.reserve)
            # All old receipts were audited once above; all new receipts passed
            # verify before commit. No second full proof readback is necessary.
            outcome = _summary(work, state, sum(r["receipt"] is not None for r in state["frontier"]))
            if group_stop is not None:
                outcome["group_stop"] = group_stop
            print(json.dumps(outcome, sort_keys=True))
    except BudgetExpired as error:
        signal.setitimer(signal.ITIMER_REAL, 0)
        print(json.dumps({"status": "INTERRUPTED", "a16": None, "group_stop": "WALL_BUDGET",
                          "recovery_required": None if work is None or state is None else
                          (state.get("active") is not None or
                           any((work/p).exists() for p in TRANSIENT))}, sort_keys=True))
        print(f"STOP: {error}. Inspect status; explicit recover may be required.", file=sys.stderr)
        raise SystemExit(124)
    except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as error:
        p.exit(1, f"STOP: {error}\n")
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)


if __name__ == "__main__":
    main()
