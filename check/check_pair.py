"""Finite incidence/rank checks for the three-root existence cover; no SAT.

Carlo Corti. Independent integer/set enumeration, no production imports.
"""
from itertools import combinations
import json
import time


def main():
    started = time.monotonic()
    pairs = set(combinations(range(8), 2))
    triples = [frozenset(t) for t in combinations(range(8), 3)]
    occurrences = [set(combinations(sorted(t), 2)) for t in triples]
    assert len(pairs) == 28 and len(triples) == 56
    assert 10 * 3 > len(pairs)
    assert all(len(p) == 3 and p <= pairs for p in occurrences)
    # Include equal supports: row indices are distinct, supports need not be.
    for i, a in enumerate(triples):
        for j, b in enumerate(triples):
            assert bool(occurrences[i] & occurrences[j]) == (len(a & b) >= 2)

    heavy, second = 0xff00, 0xe0f0
    sizes = (3, 5, 4, 4)
    all_marks, selected, witnesses = set(), set(), set()
    for row in range(65536):
        if row.bit_count() != 7 or (row & heavy).bit_count() > 3:
            continue
        assert row <= second
        if (row & second).bit_count() > 3:
            continue
        bits = f"{row:016b}"
        blocks = bits[:3], bits[3:8], bits[8:12], bits[12:]
        marks = tuple(block.count("1") for block in blocks)
        leading = "".join("1" * k + "0" * (n-k)
                          for n, k in zip(sizes, marks, strict=True))
        if bits != leading:
            continue
        all_marks.add(marks)
        if row >= 53263:
            selected.add(marks)
        if marks[0] >= 2 and (row & heavy).bit_count() == 3:
            witnesses.add(marks)
    expected = {(2, 1, 0, 4), (2, 1, 1, 3), (3, 0, 0, 4)}
    assert selected == witnesses == expected
    words = ["".join("1" * k + "0" * (n-k)
                     for n, k in zip(sizes, marks, strict=True))
             for marks in sorted(expected)]
    assert min(map(lambda s: int(s, 2), words)) == 53263
    for marks in expected:
        h = marks[0] + marks[1]
        assert h == 3 and h + 2 == 5
    print(json.dumps({
        "status": "PASS_FINITE_INCIDENCE_AND_RANK_CHECKS",
        "author": "Carlo Corti",
        "triples": len(triples), "H_pairs": len(pairs),
        "support_pairs_checked_including_repeats": len(triples)**2,
        "row_words_checked": 65536,
        "legal_leading_marks_before_zero_I_exclusion": sorted(all_marks),
        "selected_marks": sorted(selected), "existing_cases": [7, 8, 9],
        "third_row_words": words, "rank_cutoff": 53263,
        "residual_deficit_budget": 5,
        "native_solver_or_checker_invoked": False,
        "scope": "Local support incidences and row patterns only; the general pigeonhole and orbit bridge are not replaced by samples of matrices.",
        "elapsed_seconds": time.monotonic() - started,
    }, indent=2))


if __name__ == "__main__":
    main()
