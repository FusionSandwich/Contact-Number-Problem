# Lean companion for version 5.5

*Contact deficits in finite sphere packings in three dimensions* (Joshua Smandych).

One file, `PaperBv55.lean`, for Lean 4.36.0 and the pinned Mathlib. No `sorry`, no added axioms.

    lake exe cache get
    lake build

The build prints the axioms of every theorem. They are `propext`, `Classical.choice` and `Quot.sound`.

## What Lean proves

| Paper | Lean | Status |
|---|---|---|
| Lemma 2.6, cubic average | `cubic_average` | Proved, for finite weighted samples |
| (144π)^(1/3)/1.23 = 6.241165179… | `K_div_beta_bounds` | Proved |
| C = 5.324442162930… | `C_bounds` | Proved |
| 4πr² < 39.716 at r = 16/9 | `S_bound` | Proved |
| Ceiling (54√3π)^(1/3) = 6.648159… | `ceiling_eq`, `ceiling_bounds` | The number only, not Proposition 5.1 |
| Limit of G, and G > 6.2159 from 11^9 on | `Gtail_tendsto`, `Gtail_start` | Proved |
| Table 3: every step is at least 6.137 | `Gstep_ge`, `G_ge` | Proved |
| Section 4.3.4, from inequality (21) to G(N) | `tail_transfer` | Proved from (21) and the volume inequality |
| Section 4.4.1, orders 2 to 18 | `start_deficit` | Proved from the four edge bounds |
| Theorem 1.2(i) from 1.2(ii) | `assisted_uniform` | Proved from `AssistedProfile` |
| Limit in Theorem 1.2(ii) | `assisted_limit` | Proved from `AssistedProfile` |
| Constant 6.374668297575… of Theorem 1.3 | `flow_constant_bounds` | Proved |
| Limit in Theorem 1.3 | `flow_limit` | Proved from `FlowInequality` |
| Limit in Theorem 1.1(ii) | `analytical_limit` | Proved from `AnalyticalProfile` |

Packings, contacts, the deficit and κ₃ are defined for finite sets of points in Euclidean space.

## What Lean does not prove

`AssistedProfile`, `AnalyticalProfile` and `FlowInequality` are hypotheses. They hold the geometry of the paper:
the pole estimate, the translation loss, the exposure bounds, the net tables, the panels, the
flow of Section 4.5 and the results of Hales and of Hales and McLaughlin. **This is not a formal proof of Theorems 1.1, 1.2 and 1.3.**
