import PaperBCompletion.TriangleCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Exact lower alternating arctangent polynomial. The remainder derivative
is x^20/(1+x^2), so only monotonicity is needed, not a numerical atan oracle. -/
namespace Erdos1084.PaperBCompletion
open Set
set_option maxHeartbeats 600000

private theorem actualArctan_remainder_derivative (x : ℝ) :
    HasDerivAt (fun x:ℝ=>Real.arctan x-(x-x^3/3+x^5/5-x^7/7+x^9/9-x^11/11+x^13/13-x^15/15+x^17/17-x^19/19))
      (x^20/(1+x^2)) x := by
  have H := (Real.hasDerivAt_arctan x).sub ((((((((((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 3).div_const 3)).add (((hasDerivAt_id x).pow 5).div_const 5)).sub (((hasDerivAt_id x).pow 7).div_const 7)).add (((hasDerivAt_id x).pow 9).div_const 9)).sub (((hasDerivAt_id x).pow 11).div_const 11)).add (((hasDerivAt_id x).pow 13).div_const 13)).sub (((hasDerivAt_id x).pow 15).div_const 15)).add (((hasDerivAt_id x).pow 17).div_const 17)).sub (((hasDerivAt_id x).pow 19).div_const 19))
  convert H using 1 <;> try rfl
  have Hne : 1+x^2≠0 := by positivity
  norm_num [id_eq] <;> field_simp [Hne] <;> ring

theorem actual_arctan_lower_nineteen (x : ℝ) (hx : 0≤x) :
    x-x^3/3+x^5/5-x^7/7+x^9/9-x^11/11+x^13/13-x^15/15+x^17/17-x^19/19≤Real.arctan x := by
  have HM : MonotoneOn (fun x:ℝ=>Real.arctan x-(x-x^3/3+x^5/5-x^7/7+x^9/9-x^11/11+x^13/13-x^15/15+x^17/17-x^19/19)) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t ht=>(actualArctan_remainder_derivative t).continuousAt.continuousWithinAt)
    · exact fun t ht=>(actualArctan_remainder_derivative t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(actualArctan_remainder_derivative t).deriv]
      exact div_nonneg (by positivity) (by positivity)
  have H := HM (by simp) hx hx
  norm_num only [Real.arctan_zero,zero_pow,zero_div,sub_zero,zero_add] at H
  exact sub_nonneg.mp H

#print axioms actual_arctan_lower_nineteen
end Erdos1084.PaperBCompletion
