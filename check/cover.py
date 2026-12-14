"""Independent prefix-cover/readback checks for the ten A006614 roots.

No solver is invoked. Native receipts are audited, not replayed or trusted
solely because a frontier record says UNSAT. Input-unit cases are recomputed.
"""

from hashlib import sha256
import json
from pathlib import Path
import re

from proof import check_verdict, digest, unit_conflict, PROOF_CAP

DEPTH = 208
NODE_CAP = 4096
COVER_ID = "A006614-H-triple-pairs-7-8-9"
COVER_ROOTS = (7, 8, 9)
SCHEMA = "A006614-reduced-2"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def required_roots(state):
    """Fixed proved cover, never an arbitrary user-supplied root selector."""
    if state.get("schema") == "A006614-reduced-1":
        require("cover" not in state and "prior_sha256" not in state,
                "legacy state contains successor metadata")
        return tuple(range(10))
    require(state.get("schema") == SCHEMA and state.get("cover") == COVER_ID,
            "state schema/cover")
    prior = state.get("prior_sha256")
    require("prior_sha256" in state and (prior is None or
            isinstance(prior, str) and re.fullmatch(r"[0-9a-f]{64}", prior)),
            "prior state hash")
    return COVER_ROOTS


def preserved(work, state):
    """Authenticate the historical checkpoint; do not relabel old receipts."""
    if state["schema"] != SCHEMA:
        return
    path = work/"prior"
    if state["prior_sha256"] is None:
        require(not path.exists(), "unbound prior checkpoint")
        return
    require(path.is_file() and not path.is_symlink() and path.stat().st_nlink == 1
            and path.stat().st_size <= 16*1024**2 and
            digest(path) == state["prior_sha256"], "prior checkpoint binding")
    def unique(pairs):
        result = {}
        for key, value in pairs:
            require(key not in result, "duplicate prior JSON key")
            result[key] = value
        return result
    old = json.loads(path.read_text(encoding="ascii"), object_pairs_hook=unique,
                     parse_constant=lambda _: require(False, "nonfinite prior JSON"))
    require(required_roots(old) == tuple(range(10)) and old.get("active") is None
            and old.get("witness_sha256") is None, "invalid prior state")
    partition(old["frontier"])
    require(old.get("checker_sha256") == state["checker_sha256"] and
            type(old.get("next")) is int and 0 <= old["next"] <= state["next"],
            "prior counter/checker")
    current = {(leaf["case"], leaf["prefix"]): leaf for leaf in state["frontier"]}
    for leaf in old["frontier"]:
        if leaf.get("receipt") is not None:
            require(current.get((leaf["case"], leaf["prefix"])) == leaf,
                    "historical certified leaf changed or lost")
    outside = lambda leaves: [r for r in leaves if r["case"] not in COVER_ROOTS]
    require(outside(state["frontier"]) == outside(old["frontier"]),
            "outside-cover frontier changed")


def partition(leaves):
    """Dyadic intervals: sorted, disjoint, adjacent coverage of each [0,2^208)."""
    require(isinstance(leaves, list) and 10 <= len(leaves) <= NODE_CAP, "frontier size")
    intervals = [[] for _ in range(10)]
    for leaf in leaves:
        require(isinstance(leaf, dict), "leaf object")
        case, prefix = leaf.get("case"), leaf.get("prefix")
        require(type(case) is int and 0 <= case < 10, "case domain")
        require(isinstance(prefix, str) and len(prefix) <= DEPTH and
                set(prefix) <= {"0", "1"}, "prefix domain")
        width = 1 << (DEPTH-len(prefix))
        start = int(prefix or "0", 2)*width
        intervals[case].append((start, start+width))
    for case in intervals:
        end = 0
        for lo, hi in sorted(case):
            require(lo == end, "prefix overlap or coverage gap")
            end = hi
        require(end == 1 << DEPTH, "incomplete root coverage")


def audit(work, state, generator, checker_hash):
    """Return certified leaf count; generation is a disclosed small-test seam."""
    leaves = state["frontier"]
    partition(leaves)
    required_roots(state)
    require(state.get("checker_sha256") == checker_hash, "checker identity")
    require(type(state.get("next")) is int and 0 <= state["next"] <= NODE_CAP,
            "receipt counter")
    preserved(work, state)
    seen = set()
    for leaf in leaves:
        receipt = leaf.get("receipt")
        if receipt is None:
            continue
        require(isinstance(receipt, dict), "receipt object")
        name = receipt.get("file")
        require(isinstance(name, str) and re.fullmatch(r"[0-9]{6}\.p", name) is not None,
                "proof basename")
        require(name not in seen and int(name[:6]) < state["next"], "proof id reuse")
        seen.add(name)
        proof = work/name
        require(proof.is_file() and not proof.is_symlink() and
                proof.stat().st_size <= PROOF_CAP, "proof file/cap")
        formula = generator(leaf["case"], leaf["prefix"]).dimacs()
        require(receipt.get("status") == "VERIFIED_UNSAT" and
                receipt.get("cnf_sha256") == sha256(formula).hexdigest() and
                receipt.get("proof_sha256") == digest(proof) and
                receipt.get("checker_sha256") == checker_hash, "receipt binding")
        log_path = work/(name[:6]+".l")
        require(log_path.is_file() and not log_path.is_symlink() and
                log_path.stat().st_size <= 4*1024**2 and
                digest(log_path) == receipt.get("checker_log_sha256"), "checker log binding")
        mode = receipt.get("checker_mode")
        if mode == "independent input unit propagation":
            require(unit_conflict(formula), "missing input unit contradiction")
        else:
            require(mode == "default backward UNSAT", "checker mode")
            require(type(receipt.get("checker_exit")) is int, "checker exit type")
            check_verdict(log_path, receipt.get("checker_exit"))
    return len(seen)
