# Numerical claims and certificate sources

The [claim index](CROSSWALK.tsv) covers the non-flux certificate numbers in the text and tables. The [SHA-256 inventory](certificates.sha256) covers all 54 certificate files including the supplemental scripts. From the repository root, use `sha256sum -c docs/paper-b/audit-20261211/certificates.sha256` before replay. See [the flux audit](flux.md) for the remaining rows. A pass label alone does not establish the geometry that makes a particular bound applicable.

## Numerical conclusions

- All ten entries in `tab:prices` are the nine-place upward ceilings of the corresponding exact rational stored bills. The independent check scanned every nonempty admitted facial case, excluding the marked degree-seven `[6]` case exactly as the paper requires, and recovered the quoted maximizing shapes. The global normalization is `physical_area_upper/(12-d)`; the facial normalization is `r^2*bill/(12-d)`. The full exact fractions and results are in `arithmetic_audit.txt`.
- All fourteen rows of `tab:six-prices` and all six rows of `tab:seven-prices` have a source and safe upper rounding. The first nine six-contact rows and five marked seven-contact rows exactly match their twelve-place outward replay strings. The other rows trace through the earlier checkers as recorded in `CROSSWALK.tsv`.
- The raw-price bounds round outwards. the nested open-wheel upper output is `1.895483654929`, below the hard-coded `1.895483655` used downstream in `verify_406.py:wheel_six`. Likewise `1.898` dominates the complete-wheel computed upper output `1.896372256178`. None of the nine-place inherited price ceilings inspected was rounded inward.
- The M2 display `9.56033040420432577121` is the exact stored `marked_hexagon_contact_row` rational bill. It is deliberately weaker than the direct split-wheel receipt's `9.56033040211864547985`; they are different valid bounds, not inconsistent digits. The M1 ceiling `9.553434849474` safely dominates `9.55343484947328660297`; `59/20000` is below the triangle lower enclosure `0.0029542894841118197392`.
- Independent exact rational checks recover 35 facial rows, 136 piece products, and 652 endpoint **occurrences**. The JSON metadata `endpoint_count=56` counts distinct stored endpoints and does not contradict the manuscript's multiplicity count. The inherited degree-eleven alternative ceiling independently recomputes to `1.857054381521 < 1.857055`.
- An independent Decimal Machin calculation gives `c_B=4.06095864295503585394201142909...`, consistent with the supplied strict rational enclosure. Independently, `13^(2/3)c_B=22.45212586456133381116...` and `3*(5/2)^(1/3)=4.07162642489235985727...`. The inequalities were also checked exactly by cubing the certified coefficient endpoints, so these comparisons do not depend on accepting Decimal arithmetic as proof. `beta_2=189/4000=0.04725` and both displayed table slack differences are exact rational identities.
- The four final finite-transfer minima in the receipt are positive lower outputs (`0.000095522916`, `0.003017708180`, `0.001786954872`, `0.000257049928`). The source prints `Iv.dec(12)[0]` for these lower bounds. Price outputs use `Iv.dec(12)[1]`, whose implementation applies the rational ceiling.

## Public source pointers and status vocabulary

All source names below are relative to the public `certificates/` archive. `CROSSWALK.tsv` has one row for every numeric price-table cell and the other certificate-derived numerical claims identified in the non-flux text.

| Short name in crosswalk | Archive location |
|---|---|
| `exact-replay.txt` | `receipts/exact-replay.txt` |
| `verify_406.py` | `supplement/paper_b_406_uniform_20261202/verify_406.py` |
| `verify_405.py` | `supplement/paper_b_405_unrestricted_20261202/verify_405.py` |
| `verify_transfer.py:eleven_contact_checks` | `supplement/paper_b_pr_transfer_20261202/verify_transfer.py` |
| `verify_improvement.py:show_price` | `supplement/paper_b_cross_dimensional_improvement_20261202/verify_improvement.py` |
| `verify_uniform.py` | `certificate/paper_b_uniform_split_wheel_20261202/verify_uniform.py` |
| `verify_40306.py` | `certificate/paper_b_uniform_40306_20261202/verify_40306.py` |
| `verify_exposure.py`, `verify_census.py` | `certificate/paper_b_above_four_all_cardinality_20261123/` |
| `verify_six_star.py` | `certificate/paper_b_all_cardinality_20261123/verify_six_star.py` |
| `verify_split_wheel.py`, `SPLIT_WHEEL_INTERVAL_RECEIPT.json` | `certificate/paper_b_split_wheel_candidate_20261116/` |
| `face_duals_20261115.json` | `certificate/paper_b_split_wheel_candidate_20261116/verification/certificates/face_duals_20261115.json` |
| `verify_actual_scalar_admission.py`, `referee_checks.py` | `certificate/paper_b_split_wheel_candidate_20261116/verification/` |
| `verify_wheel_gates.py` | `certificate/paper_b_split_wheel_candidate_20261116/verification/wheel/verify_wheel_gates.py` |
| `verify_manuscript_gates.py` | `certificate/verify_manuscript_gates.py` |
| `pb_interval.py:Iv.dec` | `certificate/paper_b_split_wheel_candidate_20261116/verification/code/pb_interval.py` |

`RECEIPT` refers to [the matching replay](exact-replay.txt). `NESTED` refers to [the individual manifest checks](nested.txt), whose detailed output the baseline driver suppresses. `SOURCE` means the exact implementing function/assertion was inspected. `EXACT_RATIONAL` means an independent Fraction calculation over stored data or certified coefficient endpoints was executed here. `INDEPENDENT_DECIMAL` is an independent numerical cross-check, not a rigorous replacement certificate.
