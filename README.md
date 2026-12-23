# Contact Number Problem

Code, exact certificates and Lean 4 formalizations for contact-number bounds of finite sphere packings.

They accompany *Contact deficits in finite sphere packings in three dimensions* (Joshua Smandych, in preparation). For every packing of `N >= 2` congruent balls in three-dimensional space with `E` contacts, the paper proves

    6N - E > 5.261 N^{2/3}     (analytical proof)
    6N - E > 6.136 N^{2/3}     (computer-assisted proof)

The limit inferior of the smallest deficit divided by `N^{2/3}` is at least 5.3215... and 6.2206..., respectively.

## What Lean checks

* The current bounds: conditional arithmetic only. The geometry is proved in the paper, not in Lean. See the branch `review/paper-b-four-transfers`, directory `four`.
* An earlier and weaker bound, `6N - E > 4.0609586429... N^{2/3}`: a Lean theorem that takes six published results as hypotheses. See the branch `paper-b/lean-formalization`.

These branches are under review and not yet merged.
