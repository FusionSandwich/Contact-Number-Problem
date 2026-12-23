# Contact deficits · arithmetic and conditional Lean transfers

This directory is a standalone supplement for review. **None of the four new geometric statements is a theorem of this Lean package.** It checks integer implications and selected numerical certificates. The existing companion library, six-premise theorem and historical receipts are unchanged.

For the intended application, X is any finite subset of Euclidean three-space with pairwise distances at least one. Write N = |X| ≥ 2, count each exact unit pair once in E, and set D = 6N − E. Disconnected sets are included. The Lean variables n and e here are natural numbers N and E. No representation of X enters these transfers. For a positive denominator q, `Strict n e a q` tests a³n² < (q(6n − e))³ using natural subtraction. This is equivalent to D > (a/q)N^(2/3) even if e exceeds 6n, since then both tests fail. `Cap n e k` means e + k + 1 ≤ 6n. Use k = floor(bN^(2/3)), including when the argument is integral. See [exact types and kernel dependencies](audit.txt) for every binder.

## Reproduction

From this directory with Lean 4.36.0 and Python 3.12.10, use LF checkouts and run

```sh
python -B verify.py
lake build
lake env lean Audit.lean
python -B controls.py
python -B -O controls.py
python -B replay.py
```

Compare with [audit.txt](audit.txt), [controls.txt](controls.txt) and [replay.txt](replay.txt). The Lake package has no external dependencies. Import `PaperBTransfers` for the profiles or `Patches` for those profiles and the finite rounding certificates. The audit uses both `#check` and `#print axioms`. Python uses the standard library. The driver starts fresh normal and optimized interpreters for check, then D and C for each of refine, profile3, linked4 and linked5. It compares all nonempty output lines in order, ignoring blank lines and platform newlines. Nonzero status, unexpected stderr or mismatched output stops replay. Check hashes before executing. Hashes detect changes relative to the pinned copy, not authorship.

## Correspondence

All IDs below are in `PaperBTransfers`. A and B are local index letters. SharedVolume §1 has no TeX label in the source revision. C and D share the label `thm:linked-polygons` in PolygonProfile.tex. The marked limit is the limit of the displayed lower profile. Its application gives a lower bound on the liminf of the infimum over all eligible sets at each order. It gives neither equality for optimal packings nor a permanent threshold at the exact limiting coefficient.

| Source and intended statement | Export and actual scope | Remaining inputs |
|---|---|---|
| A · SharedVolume §§1,5, analytical, D > 5.261 N^(2/3) | `analytical_uniform` derives `Strict n e 526100 100000` from 2 ≤ n and F. No axioms. | The finite comparisons in B, including the initial cases and least-failure argument. |
| B · SharedVolume §§1,6–7, analytical, D > F(N) N^(2/3), limit C | `analytical_profile` combines the four base ranges, two closed-estimate caps and five permanent comparisons. `patch_transfer` replays 50 floor certificates in the kernel from the weaker trial. Both use propext and Quot.sound. | Each displayed range bound, the intended floors, the real profile estimates and convergence, and their geometric derivation. |
| C · PolygonProfile §§1,7, computer-assisted, D > 6.136 N^(2/3) | `polygon_uniform` derives `Strict n e 6136 1000` from 2 ≤ n and G5. No axioms. | The finite bounds and tail bridge in D. |
| D · PolygonProfile §§1–2,6–7, computer-assisted, D > G₅(N) N^(2/3), limit K/β | `polygon_profile` joins the prefix, panels, tail cap and final-row implication. Uses propext and Quot.sound. | Proofs of the prefix, panels, tail and bridge, correct floor function, convergence and underlying geometry. |

`liminf_transfer` uses propext and Quot.sound. It transports eventual strict bounds at rational cuts from a supplied profile to a supplied family of valid counts. Its premises include the eventual estimates and the geometric implication. Neither numerical limit is proved in Lean. `rounding` uses propext and Quot.sound. No Python transcript, prover or oracle is imported into Lean.

### Analytical inputs

Put t = N^(−1/9), W(v) = (9πv²/2)^(1/3), S = 39.716, C = W(5.535)/(1.62 − 3(1.62)²/S) ≈ 5.321558240208 and Cₒ = W(5.5087)/(1.775 − 4(1.775)²/S − .035). All terminating inputs denote rationals. The base coefficients are 5.322 on 2–63, 5.32156 on 64–1044, 5.30125 on 1045–1572, then 5.261. The trial patches are 1022–1044 and 1546–1572. Take the maximum with all applicable rows. The arguments a1 and a2 are intended as the floors after multiplying C − 2.8t² + 7t³ and C − 2.10t² + 6.8t³ by N^(2/3), starting at 64³ and 1000³. The argument old is the corresponding floor for Cₒ. The additional permanent rows enter after the induction.

| Coefficient | Start after integer extension | Real comparison start |
|---|---:|---:|
| Cₒ | 109843827 | 109844489 |
| 5.30125 | 109855606 | 109856001 |
| 5.31 | 2835869789 | 2835870953 |
| 5.32 | 74492271222634 | 74492271230484 |
| 5.321 | 9204571265743019 | 9204571265793266 |

The analytical checks regenerate the printed rows, endpoint cubes, interior tests, patch floors, two polynomial bounds and selected-row threshold signs including the integer blocks. The threshold controls do not prove that all other rows pass continuously. The missing mathematical steps include the inherited site tables and small orders, full-cell volume, six-contact exclusion, payment capacity, ordered chords, averaging and translation, induction, and the regularity and optimization of the 66-row profile. These use the preceding spherical, isoperimetric and rearrangement arguments. Arithmetic checks do not establish them.

### Computer-assisted inputs

Read the 34 inclusive bands from `polygonBase`. The first cases cover 2–18, inherited panels cover 19–74, and the integer improvement at 74 permits the increase at 75. The 32 new panels run through 10¹² − 1, switching from degree at least six to all rows at 24³. Write t = N^(1/9), K = (144π)^(1/3), β = 1.23405740, r = 100/63 and d = 1.89. From 7⁹ take the maximum of the table and

    P(t) = (K − πd²/(9t²)) / (β + 16rM/(9dt²)).

The intended tail argument maps m to floor(P(t) N^(2/3)) with M = m/1000. Use m = 285 until 13⁹ and 268 thereafter. The final 6.207 band starts at 125000000000. The tail exceeds 6.210 there and increases, providing the intended bridge beyond the finite tests. The positive numerator increases and denominator decreases, including a downward denominator jump at 13⁹. The limit K/β lies strictly between 6.220645142 and 6.220645143. The continuous estimate crosses 6.200 at 6677769928 and 6.220 at 33208152286260135. All 14 adjacent comparisons appear in [the transcript](verifier/linked5.txt). These are sufficient thresholds.

The 6.136 assertion fails for a singleton. At 2 the one-contact example has D = 11. At 115 the 6.214 row forces D ≥ 147 whereas 6.220645142 requires 148. This is a gap in the bound, not an example of a packing. The 6.137 negative panel test diagnoses the frozen panel only.

The external verifier checks directed arithmetic and finite cases. The reduction still needs the annulus bound, shell classification, truncated-cell comparison, spherical drawing and link enumeration coverage, connected and disconnected area comparisons, signed perimeter and volume payments, short-chord and translation inequalities, and finite induction. The verifier does not derive these from an arbitrary X.

## Historical comparison

The inherited `lean/EndpointAudit.lean` passes PublishedHalesWeightedBound, PublishedNativeShellClassification, CompactBrunnMinkowski3, PublishedDodecahedralTruncation, GeneralSphericalInnerIsoperimetry and GeneralSphericalOuterIsoperimetry to `Erdos1084.PaperBUniform.uniform_coefficient`, followed by X, UnitSeparated X and X.Nonempty. The result is `PaperBSplitWheel.splitCoefficient * sizePower X.card < deficit X`. The historical weak form also permits the empty set. The old audit reports propext, Classical.choice and Quot.sound. Those six mathematical hypotheses are binders, invisible in the axiom list. See the inherited `docs/paper-b/audit-20261211/lean/endpoint.txt`. The old Mathlib build was not rerun for this standalone supplement.

[Source identities](sources.json) distinguish the proof revisions from the method-limits supplement. Source references identify the comparisons under review and do not certify them.
