# Contact Number Problem: Paper B code, certificates and Lean formalization

Supplementary material for the paper *Contact deficits in finite sphere packings in three dimensions* by Joshua Smandych.

For a finite packing of `N` congruent balls in three dimensions with `E` contacts, the paper proves

    D(X) = 6N - E > c_B N^{2/3},   c_B = (1152 pi)^{1/3} / (2 * 37807/20000) = 4.0609586429...

for every `N >= 1`. A separate normal-flux estimate gives the larger asymptotic coefficient 4.335894167...

This repository has two parts.

## `certificates/`: exact interval certificates

Every finite numerical claim in the paper is checked here in exact rational interval arithmetic, using only the Python standard library (Python 3.11 or later).

```
cd certificates
python3 -B replay.py
```

The run takes about 20 seconds. Its output must match `receipts/exact-replay.txt` line for line (line endings aside). The replay first checks the SHA-256 hashes in `certificate/manifest.json`, so a modified source is rejected. Do not run it with `-O`: the checks use assertions. The files under `certificate/` are frozen by those hashes, so their comments are left exactly as they were when the certificates were produced; a few of them point to an earlier private development history, which the proofs do not use.

| Paper | Script |
|---|---|
| Baseline six-core prices, graph census, transfer | `certificate/` (all checks in `manifest.json`) |
| Split-wheel interval bounds | `certificate/paper_b_split_wheel_candidate_20261116/verify_split_wheel.py` |
| Six-contact prices (Table "Six-contact prices") | `supplement/paper_b_406_uniform_20261202/verify_406.py` (`wheel_six`, `nine_pairs`) and `supplement/paper_b_405_unrestricted_20261202/verify_405.py` |
| Seven-contact branch prices (Table "Degree-seven branch prices") | `supplement/paper_b_406_uniform_20261202/verify_406.py` (`wheel_seven`) |
| Eleven-contact prices and the final transfer, coefficient c_B | `supplement/paper_b_406_uniform_20261202/verify_406.py` |
| Normal-flux estimate and its finite table | `supplement/paper_b_flux_smoothing_20261202/verify_flux.py` |

The scripts in `supplement/paper_b_cross_dimensional_improvement_20261202` and `supplement/paper_b_pr_transfer_20261202` check intermediate price vectors with smaller coefficients. They are kept so that the full chain replays, and the final bound does not depend on them.

## `lean/`: Lean 4 formalization

The proof of the main theorem is formalized in Lean 4 with Mathlib. The endpoint is

```lean
theorem Erdos1084.PaperBUniform.uniform_coefficient
    (hH : PublishedHalesWeightedBound) (hClass : PublishedNativeShellClassification)
    (hBM : CompactBrunnMinkowski3) (hD : PublishedDodecahedralTruncation)
    (hInner : GeneralSphericalInnerIsoperimetry) (hOuter : GeneralSphericalOuterIsoperimetry)
    (X : Finset (EuclideanSpace ℝ (Fin 3))) (hX : UnitSeparated X) (hNe : X.Nonempty) :
    PaperBSplitWheel.splitCoefficient * sizePower X.card < deficit X
```

in `PaperBUniform/UniformFromNine.lean`, together with `split_coefficient_lower : 4.06095864295503585391 < splitCoefficient`.

The six hypotheses are the published results the paper cites, stated as explicit propositions: Hales's weighted local inequality and FCC/HCP classification, the Brunn–Minkowski inequality in three dimensions, the Hales–McLaughlin dodecahedral truncation, and the inner and outer spherical isoperimetric inequalities. They are not proved in Lean. The normal-flux estimate is not formalized.

The library contains no `sorry` and no new axioms. `lean/audit/endpoint_audit.log` shows that the endpoint depends only on `propext`, `Classical.choice` and `Quot.sound`, and `lean/audit/build-all-axioms.txt` has the same check for every declaration in the build.

To build (Lean 4.36.0, Mathlib commit pinned in `lake-manifest.json`):

```
cd lean
lake exe cache get
lake build
lake env lean EndpointAudit.lean
```

With the Mathlib cache the build takes a few minutes on four cores.

## Citation

Please cite the paper. A permanent archive DOI will be added here.
