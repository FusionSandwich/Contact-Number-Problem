import PaperBCompletion.ActualSparseLocalPricesCosine

/-! One further alternating upper bound, REUSING the qualified degree14
lower bound. Only two derivative steps are added; no trigonometric oracle. -/
namespace Erdos1084.PaperBCompletion
open Set

private theorem faceEnvelope_nonneg_from_derivative (f df : ℝ→ℝ)
    (hd : ∀x,HasDerivAt f (df x) x) (hzero : 0≤f 0)
    (hdf : ∀x,0≤x→0≤df x) (x : ℝ) (hx : 0≤x) : 0≤f x := by
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t ht=>(hd t).continuousAt.continuousWithinAt)
    · exact fun t ht=>(hd t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t).deriv]
      exact hdf t (interior_subset ht)
  exact hzero.trans (hm (by simp) hx hx)

private theorem faceEnvelope_sin_lower_fifteen (x : ℝ) (hx : 0≤x) :
    0≤Real.sin x-(x-x^3/6+x^5/120-x^7/5040+x^9/362880-x^11/39916800+x^13/6227020800-x^15/1307674368000) := by
  apply faceEnvelope_nonneg_from_derivative
    (fun x=>Real.sin x-(x-x^3/6+x^5/120-x^7/5040+x^9/362880-x^11/39916800+x^13/6227020800-x^15/1307674368000))
    (fun x=>Real.cos x-(1-x^2/2+x^4/24-x^6/720+x^8/40320-x^10/3628800+x^12/479001600-x^14/87178291200)) ?_ (by norm_num) ?_ x hx
  · intro x
    convert (Real.hasDerivAt_sin x).sub ((((((((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 3).div_const 6)).add (((hasDerivAt_id x).pow 5).div_const 120)).sub (((hasDerivAt_id x).pow 7).div_const 5040)).add (((hasDerivAt_id x).pow 9).div_const 362880)).sub (((hasDerivAt_id x).pow 11).div_const 39916800)).add (((hasDerivAt_id x).pow 13).div_const 6227020800)).sub (((hasDerivAt_id x).pow 15).div_const 1307674368000)) using 1 <;> (try funext t) <;> norm_num [id_eq,Pi.add_apply,Pi.sub_apply] <;> ring
  · intro t ht
    exact sub_nonneg.mpr (sparse_cos_lower_fourteen t ht)

theorem faceEnvelope_cos_upper_sixteen (x : ℝ) (hx : 0≤x) :
    Real.cos x≤1-x^2/2+x^4/24-x^6/720+x^8/40320-x^10/3628800+x^12/479001600-x^14/87178291200+x^16/20922789888000 := by
  apply sub_nonneg.mp
  apply faceEnvelope_nonneg_from_derivative
    (fun x=>(1-x^2/2+x^4/24-x^6/720+x^8/40320-x^10/3628800+x^12/479001600-x^14/87178291200+x^16/20922789888000)-Real.cos x)
    (fun x=>Real.sin x-(x-x^3/6+x^5/120-x^7/5040+x^9/362880-x^11/39916800+x^13/6227020800-x^15/1307674368000)) ?_ (by norm_num) faceEnvelope_sin_lower_fifteen x hx
  intro x
  convert (((((((((hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_id x).pow 2).div_const 2)).add (((hasDerivAt_id x).pow 4).div_const 24)).sub (((hasDerivAt_id x).pow 6).div_const 720)).add (((hasDerivAt_id x).pow 8).div_const 40320)).sub (((hasDerivAt_id x).pow 10).div_const 3628800)).add (((hasDerivAt_id x).pow 12).div_const 479001600)).sub (((hasDerivAt_id x).pow 14).div_const 87178291200)).add (((hasDerivAt_id x).pow 16).div_const 20922789888000)).sub (Real.hasDerivAt_cos x) using 1 <;> (try funext t) <;> norm_num [id_eq,Pi.add_apply,Pi.sub_apply] <;> ring

#print axioms faceEnvelope_cos_upper_sixteen
end Erdos1084.PaperBCompletion
