"""Finite arithmetic/row-pattern checks; no full-matrix search or SAT calls."""

import json
from math import comb
import time


def pair_minima(columns):
    costs = {0: 0}
    for _ in range(columns):
        following = {}
        for weight, cost in costs.items():
            for degree in range(17):
                total = weight + degree
                if total <= 113:
                    following[total] = min(
                        following.get(total, 10**9), cost + comb(degree, 2))
        costs = following
    return costs


def main():
    start = time.monotonic()
    eight, thirteen = pair_minima(8), pair_minima(13)
    global_only = [s for s in range(8, 54)
                   if eight[s] + eight[113-s] <= 360]
    marked = [s for s in range(8, 54)
              if eight[s] + eight[113-s] <= s + 307]
    assert global_only == list(range(46, 54))
    assert marked == list(range(48, 54))

    triples = []
    for n0 in range(16):
        for n1 in range(16-n0):
            for n2 in range(16-n0-n1):
                n3 = 15-n0-n1-n2
                if n1+2*n2+3*n3 >= 40:
                    triples.append(n3)
    assert min(triples) == 10

    first, second = 0xff00, 0xe0f0
    marks, zero_i, legal_words = set(), set(), []
    for word in range(65536):
        if word.bit_count() != 7 or (word & first).bit_count() > 3:
            continue
        legal_words.append(word)
        if (word & second).bit_count() > 3:
            continue
        bits = f"{word:016b}"
        blocks = bits[:3], bits[3:8], bits[8:12], bits[12:]
        if not all(b == "1"*b.count("1") + "0"*b.count("0") for b in blocks):
            continue
        counts = tuple(b.count("1") for b in blocks)
        (marks if counts[0] else zero_i).add(counts)
    expected = {(1,0,2,4), (1,1,1,4), (1,1,2,3), (1,2,0,4),
                (1,2,1,3), (1,2,2,2), (2,0,1,4), (2,1,0,4),
                (2,1,1,3), (3,0,0,4)}
    assert marks == expected
    assert max(legal_words) == second
    assert 3*comb(2, 2) + thirteen[107] == 391 > 360
    penalties = [(d-7)*(d-8)//2 for d in range(17)]
    assert all(value >= 0 for value in penalties)
    assert [d for d in range(17) if penalties[d] <= 17] == list(range(2, 14))
    for d in range(17):
        assert comb(d, 2) >= 5*d-15
        assert comb(d, 2) >= 8*d-36
        assert penalties[d] == comb(d, 2)-7*d+28

    print(json.dumps({
        "case": "A006614", "status": "PASS",
        "scope": "Finite arithmetic and single-row patterns only; no SAT solve, no term or runtime claim.",
        "global_pair_only_marked_support_sum_feasible": global_only,
        "marked_support_sum_feasible": marked,
        "minimum_column_pair_cost_by_S": {
            str(s): eight[s]+eight[113-s] for s in range(8, 54)},
        "minimum_number_triple_rows": min(triples),
        "pinned_rows": [f"{first:016b}", f"{second:016b}"],
        "second_row_is_maximum_legal_bitword": True,
        "column_blocks": [3, 5, 4, 4],
        "third_row_marks": sorted(marks),
        "zero_I_patterns_rejected_by_global_column_budget": sorted(zero_i),
        "minimum_pair_cost_with_three_degree_two_columns": 391,
        "allowed_pair_cost": 360,
        "independence": "Dynamic programming over individual degrees, not the affine/balanced formula; direct enumeration of all 65536 binary row words, not only count tuples.",
        "elapsed_seconds": time.monotonic()-start,
    }, indent=2))


if __name__ == "__main__":
    main()
