"""Check an A006614 witness independently of the SAT encoding."""

import argparse
from itertools import combinations
from pathlib import Path
import sys


def read_model(path):
    """Read the 256 cell assignments from standard SAT competition output."""
    status = []
    cells = {}
    finished = False
    with path.open(encoding="ascii") as lines:
        for line in lines:
            fields = line.split()
            if not fields or fields[0] == "c":
                continue
            if fields[0] == "s":
                status.append(fields[1:])
                continue
            if fields[0] != "v" or finished or len(fields) == 1:
                raise ValueError("unexpected solver output")
            for token in fields[1:]:
                if finished:
                    raise ValueError("literal after the model terminator")
                literal = int(token)
                if literal == 0:
                    finished = True
                    continue
                variable = abs(literal)
                if variable <= 256:
                    if variable in cells:
                        raise ValueError(f"repeated cell variable {variable}")
                    cells[variable] = int(literal > 0)

    if status != [["SATISFIABLE"]] or not finished or len(cells) != 256:
        raise ValueError("expected one SAT status and a complete model for the 256 cells")
    return [
        "".join(str(cells[16 * row + col + 1]) for col in range(16))
        for row in range(16)
    ]


def verify(rows, expected_weight):
    if len(rows) != 16 or any(len(row) != 16 or set(row) - {"0", "1"} for row in rows):
        raise ValueError("expected a 16-by-16 binary matrix")

    weight = sum(row.count("1") for row in rows)
    if weight != expected_weight:
        raise ValueError(f"weight is {weight}, expected {expected_weight}")

    for (i, row), (j, other) in combinations(enumerate(rows, 1), 2):
        if sum(a == b == "1" for a, b in zip(row, other)) > 3:
            raise ValueError(f"rows {i} and {j} share at least four ones")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="matrix, or solver log with --model")
    parser.add_argument("--model", action="store_true", help="emit the checked matrix to stdout")
    parser.add_argument("--weight", type=int, choices=(112, 113), default=113)
    args = parser.parse_args()
    try:
        rows = read_model(args.input) if args.model else args.input.read_text(encoding="ascii").splitlines()
        verify(rows, args.weight)
    except (OSError, ValueError) as error:
        parser.exit(1, f"Invalid witness: {error}\n")

    message = f"PASS: 16-by-16 matrix, {args.weight} ones, 120 row pairs checked"
    if args.model:
        print("\n".join(rows))
        print(message, file=sys.stderr)
    else:
        print(message)


if __name__ == "__main__":
    main()
