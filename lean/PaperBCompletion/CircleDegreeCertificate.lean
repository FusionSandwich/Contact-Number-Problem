import Chain3D.PaperBCircleKernel
import PaperBCompletion.TriangleArea
import Mathlib.Tactic.Positivity

/-!
# Exact unit-circle certificate for actual short-star valence

Reuse the second/third harmonic identities and finite kernel account from
the earlier geometric port. A fourth harmonic extends its certificate to separation product
7/16, the genuine tangent bound for short edges. No sampled angles occur.
-/
namespace Erdos1084.PaperBCompletion

open Erdos1084.Chain3D.PaperB Finset
open scoped BigOperators

noncomputable def circleDegreePrice (t : ℝ) : ℝ :=
  (t-7/16)*(t+1)*(t+1/2)^2

theorem circleDegreePrice_expansion (t : ℝ) :
    circleDegreePrice t = 29/64+(7/8)*t+(11/16)*(2*t^2-1)+
      (25/64)*(4*t^3-3*t)+(1/8 : ℝ)*(8*t^4-8*t^2+1) := by
  unfold circleDegreePrice
  ring

theorem circle_fourth_feature (a b d e : ℝ)
    (hu : a^2+b^2 = 1) (hv : d^2+e^2 = 1) :
    (a^4-6*a^2*b^2+b^4)*(d^4-6*d^2*e^2+e^4)+
      (4*a*b*(a^2-b^2))*(4*d*e*(d^2-e^2)) =
        8*(a*d+b*e)^4-8*(a*d+b*e)^2+1 := by
  calc
    _ = 8*(a*d+b*e)^4-8*(a*d+b*e)^2*(a^2+b^2)*(d^2+e^2)+
        ((a^2+b^2)*(d^2+e^2))^2 := by ring
    _ = _ := by rw [hu,hv]; ring

theorem circleDegreePrice_sum_lower {ι : Type*} (S : Finset ι) (a b : ι → ℝ)
    (hu : ∀ i ∈ S, (a i)^2+(b i)^2 = 1) :
    (29/64 : ℝ)*(S.card : ℝ)^2 ≤
      ∑ i ∈ S, ∑ j ∈ S, circleDegreePrice (a i*a j+b i*b j) := by
  have he (i j : ι) (hi : i ∈ S) (hj : j ∈ S) :
      circleDegreePrice (a i*a j+b i*b j) =
        29/64+(7/8)*(a i*a j+b i*b j)+
        (11/16)*((a i^2-b i^2)*(a j^2-b j^2)+(2*a i*b i)*(2*a j*b j))+
        (25/64)*((a i^3-3*a i*b i^2)*(a j^3-3*a j*b j^2)+
          (3*a i^2*b i-b i^3)*(3*a j^2*b j-b j^3))+
        (1/8 : ℝ)*((a i^4-6*a i^2*b i^2+b i^4)*(a j^4-6*a j^2*b j^2+b j^4)+
          (4*a i*b i*(a i^2-b i^2))*(4*a j*b j*(a j^2-b j^2))) := by
    rw [circle_second_feature _ _ _ _ (hu i hi) (hu j hj),
      circle_third_feature _ _ _ _ (hu i hi) (hu j hj),
      circle_fourth_feature _ _ _ _ (hu i hi) (hu j hj),circleDegreePrice_expansion]
  have hsum : (∑ i ∈ S, ∑ j ∈ S, circleDegreePrice (a i*a j+b i*b j)) =
      (29/64 : ℝ)*(S.card : ℝ)^2+
      (7/8)*((∑ i ∈ S, a i)^2+(∑ i ∈ S, b i)^2)+
      (11/16)*((∑ i ∈ S, (a i^2-b i^2))^2+(∑ i ∈ S, 2*a i*b i)^2)+
      (25/64)*((∑ i ∈ S, (a i^3-3*a i*b i^2))^2+
        (∑ i ∈ S, (3*a i^2*b i-b i^3))^2)+
      (1/8)*((∑ i ∈ S, (a i^4-6*a i^2*b i^2+b i^4))^2+
        (∑ i ∈ S, (4*a i*b i*(a i^2-b i^2)))^2) := by
    simp_rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => he i j hi hj))]
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
      Finset.sum_const,nsmul_eq_mul]
    ring
  rw [hsum]
  have H : 0 ≤
      (7/8 : ℝ)*((∑ i ∈ S, a i)^2+(∑ i ∈ S, b i)^2)+
      (11/16)*((∑ i ∈ S, (a i^2-b i^2))^2+(∑ i ∈ S, 2*a i*b i)^2)+
      (25/64)*((∑ i ∈ S, (a i^3-3*a i*b i^2))^2+
        (∑ i ∈ S, (3*a i^2*b i-b i^3))^2)+
      (1/8)*((∑ i ∈ S, (a i^4-6*a i^2*b i^2+b i^4))^2+
        (∑ i ∈ S, (4*a i*b i*(a i^2-b i^2)))^2) := by positivity
  linarith only [H]

theorem circleDegreePrice_sum_upper {ι : Type*} (S : Finset ι) (a b : ι → ℝ)
    (hu : ∀ i ∈ S, (a i)^2+(b i)^2 = 1)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → a i*a j+b i*b j ≤ (7/16 : ℝ)) :
    (∑ i ∈ S, ∑ j ∈ S, circleDegreePrice (a i*a j+b i*b j)) ≤
      (S.card : ℝ)*circleDegreePrice 1 := by
  classical
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, if j=i then circleDegreePrice 1 else 0 := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      by_cases he : j=i
      · subst j
        simp only [ite_true]
        simpa only [← sq] using le_of_eq (congrArg circleDegreePrice (hu i hi))
      · rw [if_neg he]
        have hlo : -1 ≤ a i*a j+b i*b j := by
          nlinarith [hu i hi,hu j hj,sq_nonneg (a i+a j),sq_nonneg (b i+b j)]
        unfold circleDegreePrice
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hsep i hi j hj (Ne.symm he)))
            (by linarith)) (sq_nonneg _)
    _ = _ := by simp

theorem unit_circle_card_le_five_tangent_bound {ι : Type*}
    (S : Finset ι) (a b : ι → ℝ)
    (hu : ∀ i ∈ S, (a i)^2+(b i)^2 = 1)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → a i*a j+b i*b j ≤ (7/16 : ℝ)) :
    S.card ≤ 5 := by
  have hl := circleDegreePrice_sum_lower S a b hu
  have hh := circleDegreePrice_sum_upper S a b hu hsep
  norm_num [circleDegreePrice] at hl hh
  by_contra hn
  have hc : (6 : ℝ) ≤ S.card := by exact_mod_cast (by omega : 6 ≤ S.card)
  have hp := mul_nonneg (Nat.cast_nonneg S.card) (sub_nonneg.mpr hc)
  nlinarith

#print axioms circle_fourth_feature
#print axioms unit_circle_card_le_five_tangent_bound

end Erdos1084.PaperBCompletion
