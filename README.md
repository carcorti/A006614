# A006614 | Three cases for order 16

Carlo Corti · Independent researcher · carlo.corti@outlook.com

[OEIS A006614](https://oeis.org/A006614) asks how many ones force an
all-one block on **two distinct rows and four distinct columns** of a
binary square. Row pairs in an avoiding matrix intersect in at most three
positions. There is no additional transpose constraint.

The [article (PDF)](paper/A006614.pdf) gives a matrix of weight 112.
Using the inherited rectangular bound `z(15,16;2,4) <= 106` and the
computational exclusion of weight 113, the maximum is 112 and the
forcing threshold is **a(16) = 113**. See the article for the derivation
of the inherited bound, the permutation argument and the CNF translation.
The checks here take those mathematical inputs as given.

## Start with the bounded checks

Use a clean checkout with LF line endings on 64-bit Linux. The reference
environment used Python 3.12.3 (standard library), GNU Make and GCC 13.3.0.
Run from the repository root with an executable temporary directory
whose path contains no spaces.

```sh
make check
```

This checks the exact file list and SHA-256 values, reconstructs the
matrix and sequence files, compares the printed matrix, tests the
encoding on small inputs, checks the finite incidence and degree
calculations and builds DRAT-trim for a tiny backward proof test.
It regenerates all 1085 leaf digests, checks each partition by intervals
and sibling merges and verifies 529 input unit propagation (UP) conflicts.
**The 556 remaining order-16 refutations require the full command below.**

| Case | Native DRAT (D) | Input UP (U) | Maximum prefix length |
| --- | ---: | ---: | ---: |
| 7 | 31 | 32 | 34 |
| 8 | 426 | 407 | 43 |
| 9 | 99 | 90 | 54 |

Keep build products outside the checkout. The driver uses temporary
storage. For a separate build use `make all BUILD_DIR="$(mktemp -d)"`.
Only the root `.git/` directory and the manifest itself are excluded
from `SHA256.txt`. The manifest checks consistency within a trusted copy.

## Fresh proofs

Use the [Kissat 4.0.4 Linux amd64 ZIP](https://github.com/arminbiere/kissat/releases/download/rel-4.0.4/kissat-4.0.4-linux-amd64.zip)
with SHA-256 `63282e5168ca040a2018edfba0726bf893a7a6bcdb1db87feb67857e2da697a7`.
Extract the executable outside the tree, grant execute permission and
substitute its absolute path below. The driver requires executable SHA-256
`21da5d984e38b74f620f14c62442f834f27b9158decdb722540d97f98aac93a1`.

```sh
make sample KISSAT=/absolute/path/to/kissat-4.0.4-linux-amd64
```

This adds 15 small comparisons with direct enumeration and generates
and checks a proof on a 6 by 8 instance. For a **long computation** use

```sh
make reproduce KISSAT=/absolute/path/to/kissat-4.0.4-linux-amd64
```

This includes the bounded checks and sample. For each D leaf the driver
regenerates the exact CNF, checks its digest, obtains a fresh proof and
requires successful backward verification. It processes one leaf at a
time and discards temporary traces. Success requires 529 UP conflicts
and 556 checked fresh proofs. Proof bytes may vary. A timeout, mismatch
or failed check stops the command and leaves the result incomplete.
Allow hours on a desktop. The solver has a 600 s time limit per leaf
(610 s wall timeout), the checker 600 s. Native limits include a 128 MiB
file cap and a 32 GiB address-space cap per process.

## Files and evidence

- `data/b006614.txt` gives consecutive `n a(n)` pairs. Orders 4 to 11
  follow the OEIS snapshot of 6 December 2026. Orders 12 to 15 add one
  to 73, 81, 92 and 105 from [A. Kay, Table A.3, p. 37](https://andrewkay.name/maths/Efficient_algorithms_for_the_Zarankiewicz_problem.pdf#page=37).
  Order 16 uses the result above. `data/a006614.txt` gives order,
  threshold and weight followed by the 16 binary rows. Both end in a
  blank line. The witness alone establishes the lower bound.
- `src/a006614.py` generates formulas. `src/leaves.tsv` gives case,
  binary prefix (keep leading zeros), mode, historical trace ID and
  formula SHA-256. Prefix bits fix successive cells starting at 49.
  `src/check_leaves.py` shares the root generator, appends the units
  independently and uses a separate propagator.
- `src/search.py` and `check/cover.py` preserve the original subdivision
  and audit logic. The public driver `verify.py` uses the recorded
  partition directly. `check/witness.py` checks matrices and
  `check/proof.py` enforces proof format, limits and verdicts.
  `check/drat-trim.c` retains its MIT notice and derives from
  [DRAT-trim](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985)
  with the empty-lemma guard described in the article.
- `check/small.py` extracts the original small encoding and solver tests.
  `check/check_reduce.py` and `check/check_pair.py` perform finite
  arithmetic and support checks. The latter omits private checkpoint
  bookkeeping. The original source comments mentioning reduction and
  pair notes refer to derivations now given in the article.
- `data/native.tsv` links D IDs to historical proof and checker-log
  SHA-256 values and exit codes. The original checker executable had
  SHA-256 `8db59e5f4e8bf85af4ee8a98177b1dc77e691e7c19100d0b56fa95104598cb59`.
  The original Makefile had SHA-256
  `4b1382002ae6efe5f53d9982939937522e0195525e9b12ae6dd94ef96db49962`.
  `data/make.diff` records public test routing changes. The compiler
  recipe is unchanged. Each public build has its own identity.
  Historical proof bytes and logs remain in the author's compressed
  archive. Checking those particular proofs requires that archive.
- `data/times.tsv` records segment, UTC timestamp, elapsed, user and
  system seconds and cumulative required exclusions. Segments 13 to 26
  took about 44423 elapsed and 44229 CPU seconds on a Ryzen 9 7940HS.
  This includes subdivision, unsuccessful attempts and in-run checks.
  The earlier 865 exclusions and 19 pending nodes outside cases 7 to 9
  play no role in the three-case conclusion.

## Formal checks and manuscript

With elan and the installed Lean 4.36.0 toolchain, run `make lean`.
The two standalone Std sources in `formal/` report axiom dependencies
for selected counting lemmas and cutoff tests. The matrix reduction,
CNF translation and SAT exclusions remain outside the formal proofs.
The [LaTeX source](paper/A006614.tex) includes the bibliography.
To rebuild the PDF with TeX Live outside the checkout, run

```sh
out=$(mktemp -d)
for pass in 1 2; do
  pdflatex -interaction=nonstopmode -halt-on-error -output-directory="$out" paper/A006614.tex || exit 1
done
printf '%s\n' "$out/A006614.pdf"
```

## Citation and license

[Release v1.0.1](https://github.com/carcorti/A006614/releases/tag/v1.0.1)
includes the article in PDF and LaTeX formats. The
[Zenodo series DOI](https://doi.org/10.5281/zenodo.25194652) identifies
the collection across releases. See [CITATION.cff](CITATION.cff) for
the preferred citation and [LICENSE](LICENSE) for the MIT license.
The included `.gitignore` covers local build products. Keep the checkout
clean for verification, including files ignored by Git.
