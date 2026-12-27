# Online Resource 2 · Contact deficits in finite sphere packings in three dimensions

* Article: Contact deficits in finite sphere packings in three dimensions
* Prepared for submission to Discrete & Computational Geometry
* Author: Joshua Smandych, Polytechnique Montréal, Montréal, Québec, Canada
* Corresponding author: joshua.smandych@etud.polymtl.ca
* Version 5.4, 26 December 2026
* Licence: MIT with a no-AI-training condition, see LICENSE

This resource supplies the inputs, programs and expected output for the finite comparisons in the article. In the preprint the same files are the ancillary files. See Section 1 for the statements and Supplement F for the numerical conventions. No measured packing coordinates or external data are needed.

Supplements A–F contain the written proofs. They are Online Resource 1 of the article and are printed after the article in the preprint. Supplement F has a table that names the file and routine for each computed statement, and E.7 has the panel inputs. Supplement D.1 follows one site through the program with numbers.

## Reproduction

Use CPython 3.12 or later with its standard library. A full run takes about one minute on one core. Start in this directory after extraction. Do not use optimization or set PYTHONOPTIMIZE. The second command uses temporary storage and leaves the input archive unchanged.

```
python -B checkfiles.py
python -B certificates/run.py
```

The checker compares the complete file set to SHA256SUMS, excluding the checksum file itself. The driver runs `complete.py`, `geometry.py` and `evidence/compare.py` in separate processes in a temporary copy and compares their output with the three files in `certificates/receipts`.

## What to read

The three Markdown tables in `certificates/evidence` contain the rows consumed by `verify.py` and `geometry.py`. Their heading numbers serve as parser delimiters. `LocalTables.md` has the site and lag tables of Sections 3.2–3.3, `Transfer.md` the inputs of Section 3.4 and Supplements B.9 and C, and `Steps.md` the steps of G below 11^9. The analytical argument uses the printed rational estimates independently of the interval programs.

| Article | Where to look | What is being checked |
|---|---|---|
| Sections 3.1–3.3, Supplements A and B | geometry.py | Scalar comparisons: pole, area, winding, moment and face estimates. Neither the winding number nor the exhaustion of configurations is inferred from the output. |
| Section 3.4, Supplements B.9 and C | complete.py and verify.py | Endpoint cubes, interior tests, the 50 integer extensions, the closed estimates, the five further entries. The smallest-failure argument is in the text. |
| Supplements D.2–D.4 | intervals.py, pentagon and corner. links.py, extension_prices | The fan with its 5 and 30 extensions, four strips, one star and the two-square link give 42 lists and 2072 triple tests. |
| Supplements D.5–D.6 | intervals.py, motion, profiles and reflection. compare.py, arc_checks, minor, polygon, one_extra | Backward motion, including disconnected stages, and the area bounds at the end. |
| Supplements D.7–D.9 | fees.py. compare.py, net5, punched, faces, multiple, seven_loss | Initial areas, fees, disappearing components, fan directions. |
| Proposition 4.3 | compare.py, multiple(faces(net5())), with improved_net in links.py | The net tables, printed in evidence/net_tables.csv. The case division is in the text. |
| Proposition 4.5 and Lemma 4.4 | compare.py, limit | Ordinary sites at p = 0 and 0.013, the constants of the two-square opening, the error coefficient, the limiting value. |
| Section 4.4, Supplements E.4–E.7 | compare.py, finite, finite_rows, corner_test, moments, harmonic, prefix | Orders 2–18 and the 37 panels from 19 to 8·10^9 − 1. The trial 6.137 fails with the same constants, which concerns this test only. |

The annulus, shell and truncated-cell theorems used in Section 4.1 are not proved by the programs.

## Extra checks: the directory certificates/extra

```
python -IB certificates/extra/printed.py          # 813 inequalities printed in the analytical proof, about a second
python -B certificates/extra/sensitivity.py       # what single refinements are worth, floating point, needs numpy and scipy
```

Neither is needed for the proofs. `printed.py` recomputes the numbers as printed and lists the thin margins with file and line in the LaTeX source. `--all` lists every entry. The rows of that table for the assisted proof were found by switching off one refinement at a time in an earlier version of `compare.py` with the same panels, and are not reproduced here.

## Theorem 1.3: the directory certificates/current

These programs are separate from `run.py`. Run them in `certificates/current`.

```
python -IB unions.py                 # Lemma E.1, Lemma 4.2, exact, a few seconds
python -IB verify_alternating.py     # Lemma 4.7, exact, needs a C++17 compiler
python -B rows.py                    # Table S20 from the net tables, and net_tables.csv
python -B check_receipts.py          # every part of the search is present
python -B run_search.py OUT.txt      # repeats the whole search, about two hours on two cores
```

`python -B run_search.py OUT.txt 2 9,10,11` repeats single triples. Triples 9 to 48 take a few minutes together. The first nine triples are split into 768 parts each. The arithmetic assumes IEEE double precision, so do not compile with fast-math options.

## Lean

`lean/` holds one file with its own README. It proves the arithmetic of the constants and the passage from the local bounds to the theorems. The local bounds are hypotheses in it. It is not a formal proof of the theorems. The older library in the public repository belongs to an earlier bound (4.0609…) and is not used here.
