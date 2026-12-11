# Prompt: pre-submission review of Paper B (proof, Lean, manuscript)

Copy everything below the line into the Codex agent.

---

You are the final pre-submission reviewer for a mathematics paper and its Lean 4 formalization. Your job is to make sure the written analytic proof, the Lean files and the manuscript are correct, consistent with each other, and ready for journal submission and arXiv. Be skeptical. Do not assume earlier reviews were right. Report what you checked and what you could not check.

## The result

*Contact deficits in finite sphere packings in three dimensions* (Joshua Smandych). Theorem 1.1: for every finite set X of N >= 1 points in R^3 with pairwise distances >= 1 (centres of a packing of balls of diameter 1), with E pairs at distance exactly 1 (contacts),

    D(X) = 6N - E > c_B N^{2/3},   c_B = (1152 pi)^{1/3} / (2 * 37807/20000) = 4.0609586429...

Equivalently f_3(N) <= 6N - floor(c_B N^{2/3}) - 1. A separate normal-flux appendix gives the asymptotic coefficient 4.335894167... and a finite table (for example 4.10 for N >= 590^3). The flux part is NOT formalized in Lean.

The proof uses six published results as inputs. The Lean endpoint takes them as explicit hypotheses:

1. `PublishedHalesWeightedBound`: Hales, arXiv:1209.6043, Lemma 1 (h0 = 1.26). Same statement as Lemma* 6.95 of Hales, *Dense Sphere Packings: A Blueprint for Formal Proofs* (2012), where it is an unproved assertion, and the local annulus inequality proved in the Flyspeck formal proof (Hales et al., Forum Math. Pi 5 (2017) e2, Section 4). Lean form: weight `halesWeight d = (63 - 50 d)/13` on norms in [2, 63/25].
2. `PublishedNativeShellClassification`: the FCC/HCP classification of arXiv:1209.6043 (Definition 1, Lemmas 8-10). Computer-assisted; arXiv only.
3. `CompactBrunnMinkowski3`: Brunn-Minkowski in R^3 for compact sets.
4. `PublishedDodecahedralTruncation`: Hales-McLaughlin truncated cell volume v_D = sqrt(13000 - 5800 sqrt 5), envelope radius 1.259.
5. `GeneralSphericalInnerIsoperimetry` and 6. `GeneralSphericalOuterIsoperimetry`: spherical isoperimetric inequalities.

## Where everything is

- This repository (`FusionSandwich/Contact-Number-Problem`, branch `paper-b/lean-formalization`):
  - `lean/`: the full Lean 4 library (Lean 4.36.0, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842 pinned in `lake-manifest.json`). Endpoint `Erdos1084.PaperBUniform.uniform_coefficient` (strict) and `uniform_coefficient_weak` in `lean/PaperBUniform/UniformFromNine.lean`; `PaperBSplitWheel.split_coefficient_lower : 4.06095864295503585391 < splitCoefficient`. `lean/EndpointAudit.lean` restates the endpoint and prints its axioms. `lean/audit/` has the last build's axiom logs.
  - `certificates/`: exact rational interval certificates, standard-library Python. `python3 -B certificates/replay.py` must reproduce `certificates/receipts/exact-replay.txt` line for line (ignoring CRLF). Files under `certificates/certificate/` are frozen by SHA-256 hashes in `manifest.json`; do not edit them.
  - `docs/paper-b/LEAN_DRIFT_FIXES.md`: the proof-only edits made on 2026-12-08 to port the library to Lean 4.36 (about 190 files; no statements changed).
- The manuscript (LaTeX, not moved here yet) is in the private repository `FusionSandwich/Math`, branch `review/paper-b-submission-readiness-20261208`, directory `erdos_1084/continuations/three_d/paper_b_submission_review_20261208/`:
  - `manuscript/`: edit section files only (`front.tex`, `introduction.tex`, `inputs.tex`, `sections/*.tex`, `references.bib`), then run `python3 -I assemble.py` to regenerate `paper_b_dcg_uniform.tex`. `sections/update_1..4.tex` are superseded and not assembled; the appendix is `sections/refinements.tex` plus `sections/update_5.tex` (flux). Many files use CRLF line endings; keep them. Class `sn-jnl` (Springer Nature).
  - `READINESS.md`: the 2026-12-08 review, with blockers and what was fixed. `reviews/`: appendix, Lean-statement and literature reviews.
  - Original Dec 3 snapshot (do not modify): branch `research/paper-b-complete-snapshot-20261203`, directory `erdos_1084/continuations/three_d/paper_b_geometry_port_20261203/`.
- Out of scope for this paper: the higher-dimensional PRs #5766, #5768, #5848 and #5875 in `FusionSandwich/Math`. Do not merge any of their claims into Paper B. #5758 (all-cardinality transfer audit) is in scope as a cross-check.

## What to do, in order

### 1. Lean builds and is honest

1. `cd lean && lake exe cache get && lake build` from a clean checkout. Save the full log. Every module must build.
2. `lake env lean EndpointAudit.lean`. The endpoint must depend only on `propext`, `Classical.choice`, `Quot.sound`.
3. Search the whole library for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque` used to hide content, `debug.skipKernelTC`, and any `set_option` that weakens checking. Report every hit with file and line. Comments that merely contain these words are fine.
4. Check that `lakefile.lean` builds every module in the four roots, and that no module the endpoint imports is missing from the build.
5. Check that the drift fixes really are proof-only: compare statements (theorem, lemma and def headers) against the Dec 3 snapshot `lean/` tree in `FusionSandwich/Math`. Any changed statement is a finding.

### 2. The Lean statement says what the paper says

1. Unfold `deficit`, `UnitSeparated`, `sizePower`, `splitCoefficient` and the contact relation. Confirm they mean exactly D(X) = 6N - E, distinct points at distance >= 1, N^{2/3}, and c_B, with contacts at distance exactly 1. In Lean, `deficit X = 6 |X| - orderedContacts X / 2`, `splitBudget = 37807/20000` and `splitCoefficient = (1152 pi)^{1/3} / (2 splitBudget)`; confirm these match the manuscript's normalisation (ball diameter, contact distance, the constant).
2. For each of the six hypothesis Props: write down the Lean statement in plain mathematics, and compare it with the cited published statement. It must not be stronger than what the source proves (watch constants, strict vs non-strict inequalities, ranges such as [2, 63/25] vs Hales's [2, 2h0] with h0 = 1.26, and the 1.259 envelope). It must not be false and not vacuous: if it implies False, or is never satisfiable, the theorem is empty. Give a short argument or a Lean check for each.
3. Make a table: each numbered lemma, proposition and theorem of the manuscript (main text and appendix), then the Lean declaration that proves it, or "not formalized". Flag every manuscript step the Lean proof does not cover, apart from the six inputs and the flux appendix.

### 3. The written analytic proof

1. Read the assembled manuscript start to finish. Check each inequality and each case split. Look especially at: the six-core pruning, the protected FCC/HCP native cells, the exposed-area bound and the price vector b* = (1.89035, 1.89, 1.873010, 1.832564, 1.832552, 1.8824), the disk-credit allocation and the credit-ledger lemma (one credit per disk, no double counting; the degree-seven spoke credit replaces beta and is not added to it), the degree-six and degree-seven price tables, and the transfer from area to all N >= 1, small N included.
2. Recompute independently: c_B; 13^{2/3} c_B > 22; 3 (5/2)^{1/3} > c_B; beta_2 = 189/4000; the table entries against the replay output.
3. Run `python3 -B certificates/replay.py` and diff its output with the receipt. Then check that every number the manuscript quotes from a certificate appears in the replay output and is quoted with correct rounding direction.
4. For the flux appendix: check its theorem, and note that its table was computed with the intermediate prices (B = 1.89284, p = 1.88615) plus a monotonicity remark. Decide whether that remark is a valid proof; if not, say what must be recomputed.

### 4. Manuscript ready for submission

1. Abstract, introduction and theorem statements claim exactly what is proved: unconditional modulo the six published inputs, which are cited and described honestly (computer-assisted where they are). No conditional result is presented as unconditional.
2. The Lean paragraph claims only what the audit shows (full formalization assuming the six inputs as hypotheses; flux not formalized).
3. No internal references: no PR numbers, branch names, internal file paths, tool or model names, or dates of working files, except the data-availability statement. The data-availability statement must point to `https://github.com/FusionSandwich/Contact-Number-Problem` (it currently has a placeholder and an old path; update it).
4. AI statement stays as the author wrote it: "AI was used to help develop, implement and test my ideas."
5. Citations: every `\cite` resolves; check bibliographic details (authors, journal, volume, year, DOI) for each entry, in particular HalesBook (Lemma* 6.95 numbering; confirm in the printed book if you can), Flyspeck, HalesLocal, HalesFields, Bezdek2012, BR, Dodec. Report anything you could not confirm.
6. The PDF compiles with no undefined references, no overfull boxes and no LaTeX errors (`pdflatex`, `bibtex`, `pdflatex` x2).
7. Known open items from the 2026-12-08 review, to check or fix: a notation table (B9) and the order of the lemmas "disconnected" and "walkidentity"; per-claim certificate file pointers; the flux constants (above).

## Rules

- Never change a theorem statement, a hypothesis Prop, or a constant in Lean to make something pass. If a statement looks wrong, report it; do not fix it silently.
- Do not add `sorry`, `axiom` or `native_decide`.
- Do not edit files under `certificates/certificate/`.
- Make all changes on new branches and open draft pull requests. Never push to `main`, never force-push, never rewrite history. Lean fixes go to this repository; manuscript fixes go to `FusionSandwich/Math` on a new branch based on `review/paper-b-submission-readiness-20261208`.
- Save everything to GitHub: build logs, axiom output, replay output and your report. Do not leave results only in the chat.
- Numerical checks are evidence, not proof. Say which claims rest on computation.

## Deliverable

Write `docs/paper-b/REVIEW_REPORT.md` in this repository, on your branch, with:

1. A one-paragraph verdict: ready to submit, or not, and why.
2. Findings, each with severity (blocker / must fix / should fix / minor), location (file and line, or manuscript section and equation), what is wrong, and the fix you made or propose.
3. The manuscript-to-Lean table from step 2.3.
4. The six hypothesis Props compared with their sources (step 2.2).
5. Commands you ran and where their logs are saved.
6. What you could not check.
