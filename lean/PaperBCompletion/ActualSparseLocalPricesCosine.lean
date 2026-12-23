import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Derived alternating polynomial bounds; no numerical trig oracle. -/
namespace Erdos1084.PaperBCompletion
open Set

private theorem sparse_nonneg_from_derivative (f df : ℝ → ℝ)
    (hd : ∀ x, HasDerivAt f (df x) x) (hzero : 0≤f 0)
    (hdf : ∀ x, 0≤x → 0≤df x) (x : ℝ) (hx : 0≤x) : 0≤f x := by
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t ht => (hd t).continuousAt.continuousWithinAt)
    · exact fun t ht => (hd t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t).deriv]
      exact hdf t (interior_subset ht)
  exact hzero.trans (hm (by simp) hx hx)

private theorem sparse_trig_remainder_0 (x : ℝ) (_hx : 0≤x) :
    0≤1-Real.cos x := sub_nonneg.mpr (Real.cos_le_one x)

private theorem sparse_trig_remainder_1 (x : ℝ) (hx : 0≤x) :
    0≤(x) - Real.sin x := by
  apply sparse_nonneg_from_derivative (fun t => (t) - Real.sin t)
    (fun t => (1) - Real.cos t) ?_ (by norm_num) sparse_trig_remainder_0 x hx
  intro x
  exact (hasDerivAt_id x).sub (Real.hasDerivAt_sin x)

private theorem sparse_trig_remainder_2 (x : ℝ) (hx : 0≤x) :
    0≤Real.cos x - (1 - (x^2/2)) := by
  apply sparse_nonneg_from_derivative (fun t => Real.cos t - (1 - (t^2/2)))
    (fun t => (t) - Real.sin t) ?_ (by norm_num) sparse_trig_remainder_1 x hx
  intro x
  convert ((Real.hasDerivAt_cos x).sub ((hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_id x).pow 2).div_const 2))) using 1 <;> (try funext t) <;> norm_num [id_eq,Pi.add_apply,Pi.sub_apply] <;> ring

private theorem sparse_trig_remainder_3 (x : ℝ) (hx : 0≤x) :
    0≤Real.sin x - (x - (x^3/6)) := by
  apply sparse_nonneg_from_derivative (fun t => Real.sin t - (t - (t^3/6)))
    (fun t => Real.cos t - (1 - (t^2/2))) ?_ (by norm_num) sparse_trig_remainder_2 x hx
  intro x
  convert ((Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 3).div_const 6))) using 1 <;> (try funext t) <;> norm_num [id_eq,Pi.add_apply,Pi.sub_apply] <;> ring

private theorem sparse_trig_remainder_4 (x : ℝ) (hx : 0≤x) :
    0≤(1 - (x^2/2) + (x^4/24)) - Real.cos x := by
  apply sparse_nonneg_from_derivative (fun t => (1 - (t^2/2) + (t^4/24)) - Real.cos t)
    (fun t => Real.sin t - (t - (t^3/6))) ?_ (by norm_num) sparse_trig_remainder_3 x hx
  intro x
  convert ((((hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_id x).pow 2).div_const 2)).add (((hasDerivAt_id x).pow 4).div_const 24)).sub (Real.hasDerivAt_cos x)) using 1 <;> (try funext t) <;> norm_num [id_eq,Pi.add_apply,Pi.sub_apply] <;> ring

private theorem sparse_trig_remainder_5 (x : ℝ) (hx : 0≤x) :
    0≤(x - (x^3/6) + (x^5/120)) - Real.sin x := by
  apply sparse_nonneg_from_derivative (fun t => (t - (t^3/6) + (t^5/120)) - Real.sin t)
    (fun t => (1 - (t^2/2) + (t^4/24)) - Real.cos t) ?_ (by norm_num) sparse_trig_remainder_4 x hx
  intro x
  convert ((((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 3).div_const 6)).add (((hasDerivAt_id x).pow 5).div_const 120)).sub (Real.hasDerivAt_sin x)) using 1 <;> (try funext t) <;> norm_num [id_eq,Pi.add_apply,Pi.sub_apply] <;> ring

private theorem sparse_trig_remainder_6 (x : ℝ) (hx : 0≤x) :
    0≤Real.cos x - (1 - (x^2/2) + (x^4/24) - (x^6/720)) := by
  apply sparse_nonneg_from_derivative (fun t => Real.cos t - (1 - (t^2/2) + (t^4/24) - (t^6/720)))
    (fun t => (t - (t^3/6) + (t^5/120)) - Real.sin t) ?_ (by norm_num) sparse_trig_remainder_5 x hx
  intro x
  convert ((Real.hasDerivAt_cos x).sub ((((hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_id x).pow 2).div_const 2)).add (((hasDerivAt_id x).pow 4).div_const 24)).sub (((hasDerivAt_id x).pow 6).div_const 720))) using 1 <;> (try funext t) <;> norm_num [id_eq,Pi.add_apply,Pi.sub_apply] <;> ring

private theorem sparse_trig_remainder_7 (x : ℝ) (hx : 0≤x) :
    0≤Real.sin x - (x - (x^3/6) + (x^5/120) - (x^7/5040)) := by
  apply sparse_nonneg_from_derivative (fun t => Real.sin t - (t - (t^3/6) + (t^5/120) - (t^7/5040)))
    (fun t => Real.cos t - (1 - (t^2/2) + (t^4/24) - (t^6/720))) ?_ (by norm_num) sparse_trig_remainder_6 x hx
  intro x
  convert ((Real.hasDerivAt_sin x).sub ((((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 3).div_const 6)).add (((hasDerivAt_id x).pow 5).div_const 120)).sub (((hasDerivAt_id x).pow 7).div_const 5040))) using 1 <;> (try funext t) <;> norm_num [id_eq,Pi.add_apply,Pi.sub_apply] <;> ring

private theorem sparse_trig_remainder_8 (x : ℝ) (hx : 0≤x) :
    0≤(1 - (x^2/2) + (x^4/24) - (x^6/720) + (x^8/40320)) - Real.cos x := by
  apply sparse_nonneg_from_derivative (fun t => (1 - (t^2/2) + (t^4/24) - (t^6/720) + (t^8/40320)) - Real.cos t)
    (fun t => Real.sin t - (t - (t^3/6) + (t^5/120) - (t^7/5040))) ?_ (by norm_num) sparse_trig_remainder_7 x hx
  intro x
  convert ((((((hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_id x).pow 2).div_const 2)).add (((hasDerivAt_id x).pow 4).div_const 24)).sub (((hasDerivAt_id x).pow 6).div_const 720)).add (((hasDerivAt_id x).pow 8).div_const 40320)).sub (Real.hasDerivAt_cos x)) using 1 <;> (try funext t) <;> norm_num [id_eq,Pi.add_apply,Pi.sub_apply] <;> ring

private theorem sparse_trig_remainder_9 (x : ℝ) (hx : 0≤x) :
    0≤(x - (x^3/6) + (x^5/120) - (x^7/5040) + (x^9/362880)) - Real.sin x := by
  apply sparse_nonneg_from_derivative (fun t => (t - (t^3/6) + (t^5/120) - (t^7/5040) + (t^9/362880)) - Real.sin t)
    (fun t => (1 - (t^2/2) + (t^4/24) - (t^6/720) + (t^8/40320)) - Real.cos t) ?_ (by norm_num) sparse_trig_remainder_8 x hx
  intro x
  convert ((((((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 3).div_const 6)).add (((hasDerivAt_id x).pow 5).div_const 120)).sub (((hasDerivAt_id x).pow 7).div_const 5040)).add (((hasDerivAt_id x).pow 9).div_const 362880)).sub (Real.hasDerivAt_sin x)) using 1 <;> (try funext t) <;> norm_num [id_eq,Pi.add_apply,Pi.sub_apply] <;> ring

private theorem sparse_trig_remainder_10 (x : ℝ) (hx : 0≤x) :
    0≤Real.cos x - (1 - (x^2/2) + (x^4/24) - (x^6/720) + (x^8/40320) - (x^10/3628800)) := by
  apply sparse_nonneg_from_derivative (fun t => Real.cos t - (1 - (t^2/2) + (t^4/24) - (t^6/720) + (t^8/40320) - (t^10/3628800)))
    (fun t => (t - (t^3/6) + (t^5/120) - (t^7/5040) + (t^9/362880)) - Real.sin t) ?_ (by norm_num) sparse_trig_remainder_9 x hx
  intro x
  convert ((Real.hasDerivAt_cos x).sub ((((((hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_id x).pow 2).div_const 2)).add (((hasDerivAt_id x).pow 4).div_const 24)).sub (((hasDerivAt_id x).pow 6).div_const 720)).add (((hasDerivAt_id x).pow 8).div_const 40320)).sub (((hasDerivAt_id x).pow 10).div_const 3628800))) using 1 <;> (try funext t) <;> norm_num [id_eq,Pi.add_apply,Pi.sub_apply] <;> ring

private theorem sparse_trig_remainder_11 (x : ℝ) (hx : 0≤x) :
    0≤Real.sin x - (x - (x^3/6) + (x^5/120) - (x^7/5040) + (x^9/362880) - (x^11/39916800)) := by
  apply sparse_nonneg_from_derivative (fun t => Real.sin t - (t - (t^3/6) + (t^5/120) - (t^7/5040) + (t^9/362880) - (t^11/39916800)))
    (fun t => Real.cos t - (1 - (t^2/2) + (t^4/24) - (t^6/720) + (t^8/40320) - (t^10/3628800))) ?_ (by norm_num) sparse_trig_remainder_10 x hx
  intro x
  convert ((Real.hasDerivAt_sin x).sub ((((((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 3).div_const 6)).add (((hasDerivAt_id x).pow 5).div_const 120)).sub (((hasDerivAt_id x).pow 7).div_const 5040)).add (((hasDerivAt_id x).pow 9).div_const 362880)).sub (((hasDerivAt_id x).pow 11).div_const 39916800))) using 1 <;> (try funext t) <;> norm_num [id_eq,Pi.add_apply,Pi.sub_apply] <;> ring

private theorem sparse_trig_remainder_12 (x : ℝ) (hx : 0≤x) :
    0≤(1 - (x^2/2) + (x^4/24) - (x^6/720) + (x^8/40320) - (x^10/3628800) + (x^12/479001600)) - Real.cos x := by
  apply sparse_nonneg_from_derivative (fun t => (1 - (t^2/2) + (t^4/24) - (t^6/720) + (t^8/40320) - (t^10/3628800) + (t^12/479001600)) - Real.cos t)
    (fun t => Real.sin t - (t - (t^3/6) + (t^5/120) - (t^7/5040) + (t^9/362880) - (t^11/39916800))) ?_ (by norm_num) sparse_trig_remainder_11 x hx
  intro x
  convert ((((((((hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_id x).pow 2).div_const 2)).add (((hasDerivAt_id x).pow 4).div_const 24)).sub (((hasDerivAt_id x).pow 6).div_const 720)).add (((hasDerivAt_id x).pow 8).div_const 40320)).sub (((hasDerivAt_id x).pow 10).div_const 3628800)).add (((hasDerivAt_id x).pow 12).div_const 479001600)).sub (Real.hasDerivAt_cos x)) using 1 <;> (try funext t) <;> norm_num [id_eq,Pi.add_apply,Pi.sub_apply] <;> ring

private theorem sparse_trig_remainder_13 (x : ℝ) (hx : 0≤x) :
    0≤(x - (x^3/6) + (x^5/120) - (x^7/5040) + (x^9/362880) - (x^11/39916800) + (x^13/6227020800)) - Real.sin x := by
  apply sparse_nonneg_from_derivative (fun t => (t - (t^3/6) + (t^5/120) - (t^7/5040) + (t^9/362880) - (t^11/39916800) + (t^13/6227020800)) - Real.sin t)
    (fun t => (1 - (t^2/2) + (t^4/24) - (t^6/720) + (t^8/40320) - (t^10/3628800) + (t^12/479001600)) - Real.cos t) ?_ (by norm_num) sparse_trig_remainder_12 x hx
  intro x
  convert ((((((((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 3).div_const 6)).add (((hasDerivAt_id x).pow 5).div_const 120)).sub (((hasDerivAt_id x).pow 7).div_const 5040)).add (((hasDerivAt_id x).pow 9).div_const 362880)).sub (((hasDerivAt_id x).pow 11).div_const 39916800)).add (((hasDerivAt_id x).pow 13).div_const 6227020800)).sub (Real.hasDerivAt_sin x)) using 1 <;> (try funext t) <;> norm_num [id_eq,Pi.add_apply,Pi.sub_apply] <;> ring

private theorem sparse_trig_remainder_14 (x : ℝ) (hx : 0≤x) :
    0≤Real.cos x - (1 - (x^2/2) + (x^4/24) - (x^6/720) + (x^8/40320) - (x^10/3628800) + (x^12/479001600) - (x^14/87178291200)) := by
  apply sparse_nonneg_from_derivative (fun t => Real.cos t - (1 - (t^2/2) + (t^4/24) - (t^6/720) + (t^8/40320) - (t^10/3628800) + (t^12/479001600) - (t^14/87178291200)))
    (fun t => (t - (t^3/6) + (t^5/120) - (t^7/5040) + (t^9/362880) - (t^11/39916800) + (t^13/6227020800)) - Real.sin t) ?_ (by norm_num) sparse_trig_remainder_13 x hx
  intro x
  convert ((Real.hasDerivAt_cos x).sub ((((((((hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_id x).pow 2).div_const 2)).add (((hasDerivAt_id x).pow 4).div_const 24)).sub (((hasDerivAt_id x).pow 6).div_const 720)).add (((hasDerivAt_id x).pow 8).div_const 40320)).sub (((hasDerivAt_id x).pow 10).div_const 3628800)).add (((hasDerivAt_id x).pow 12).div_const 479001600)).sub (((hasDerivAt_id x).pow 14).div_const 87178291200))) using 1 <;> (try funext t) <;> norm_num [id_eq,Pi.add_apply,Pi.sub_apply] <;> ring

theorem sparse_cos_lower_fourteen (x : ℝ) (hx : 0≤x) :
    1 - (x^2/2) + (x^4/24) - (x^6/720) + (x^8/40320) - (x^10/3628800) + (x^12/479001600) - (x^14/87178291200)≤Real.cos x :=
  sub_nonneg.mp (sparse_trig_remainder_14 x hx)

#print axioms sparse_cos_lower_fourteen
end Erdos1084.PaperBCompletion
