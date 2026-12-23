import Chain3D.Statement
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact polynomial certificates on a genuine Euclidean unit circle.
The application to every original common-contact circle is separate. -/
namespace Erdos1084.Chain3D.PaperB
open Finset
open scoped RealInnerProductSpace

noncomputable def circlePrice (c t : ℝ) : ℝ := (t-c)*(t+4/5)^2

theorem circlePrice_expansion (c t : ℝ) :
    circlePrice c t = (4/5-57*c/50)+(139/100-8*c/5)*t+
      (4/5-c/2)*(2*t^2-1)+(1/4 : ℝ)*(4*t^3-3*t) := by
  unfold circlePrice
  ring

theorem circle_second_feature (a b d e : ℝ) (hu : a^2+b^2 = 1) (hv : d^2+e^2 = 1) :
    (a^2-b^2)*(d^2-e^2)+(2*a*b)*(2*d*e) = 2*(a*d+b*e)^2-1 := by
  calc
    _ = 2*(a*d+b*e)^2-(a^2+b^2)*(d^2+e^2) := by ring
    _ = _ := by rw [hu,hv]; ring

theorem circle_third_feature (a b d e : ℝ) (hu : a^2+b^2 = 1) (hv : d^2+e^2 = 1) :
    (a^3-3*a*b^2)*(d^3-3*d*e^2)+(3*a^2*b-b^3)*(3*d^2*e-e^3) =
      4*(a*d+b*e)^3-3*(a*d+b*e) := by
  calc
    _ = 4*(a*d+b*e)^3-3*(a*d+b*e)*(a^2+b^2)*(d^2+e^2) := by ring
    _ = _ := by rw [hu,hv]; ring

theorem circle_kernel_sum {ι : Type*} (S : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, (a i*a j+b i*b j)) =
      (∑ i ∈ S, a i)^2+(∑ i ∈ S, b i)^2 := by
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
  ring

theorem circlePrice_sum_lower {ι : Type*} (S : Finset ι) (a b : ι → ℝ)
    (hu : ∀ i ∈ S, (a i)^2+(b i)^2 = 1) (c : ℝ) (hc : c ≤ 1/3) :
    (4/5-57*c/50)*(S.card : ℝ)^2 ≤
      ∑ i ∈ S, ∑ j ∈ S, circlePrice c (a i*a j+b i*b j) := by
  have he (i j : ι) (hi : i ∈ S) (hj : j ∈ S) :
      circlePrice c (a i*a j+b i*b j) =
      (4/5-57*c/50)+(139/100-8*c/5)*(a i*a j+b i*b j)+
      (4/5-c/2)*((a i^2-b i^2)*(a j^2-b j^2)+(2*a i*b i)*(2*a j*b j))+
      (1/4 : ℝ)*((a i^3-3*a i*b i^2)*(a j^3-3*a j*b j^2)+
        (3*a i^2*b i-b i^3)*(3*a j^2*b j-b j^3)) := by
    rw [circle_second_feature _ _ _ _ (hu i hi) (hu j hj),
      circle_third_feature _ _ _ _ (hu i hi) (hu j hj),circlePrice_expansion]
  have hsum : (∑ i ∈ S, ∑ j ∈ S, circlePrice c (a i*a j+b i*b j)) =
      (4/5-57*c/50)*(S.card : ℝ)^2+
      (139/100-8*c/5)*((∑ i ∈ S, a i)^2+(∑ i ∈ S, b i)^2)+
      (4/5-c/2)*((∑ i ∈ S, ((a i)^2-(b i)^2))^2+(∑ i ∈ S, 2*a i*b i)^2)+
      (1/4 : ℝ)*((∑ i ∈ S, ((a i)^3-3*a i*(b i)^2))^2+
        (∑ i ∈ S, (3*(a i)^2*b i-(b i)^3))^2) := by
    simp_rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => he i j hi hj))]
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
    simp only [Finset.sum_const,nsmul_eq_mul]
    ring
  rw [hsum]
  have h1 : 0 ≤ 139/100-8*c/5 := by linarith
  have h2 : 0 ≤ 4/5-c/2 := by linarith
  nlinarith [sq_nonneg (∑ i ∈ S, a i),sq_nonneg (∑ i ∈ S, b i),
    mul_nonneg h1 (add_nonneg (sq_nonneg (∑ i ∈ S, a i)) (sq_nonneg (∑ i ∈ S, b i))),
    mul_nonneg h2 (add_nonneg (sq_nonneg (∑ i ∈ S, ((a i)^2-(b i)^2)))
      (sq_nonneg (∑ i ∈ S, 2*a i*b i))),
    sq_nonneg (∑ i ∈ S, ((a i)^3-3*a i*(b i)^2)),
    sq_nonneg (∑ i ∈ S, (3*(a i)^2*b i-(b i)^3))]

theorem circlePrice_sum_upper {ι : Type*} (S : Finset ι) (a b : ι → ℝ)
    (hu : ∀ i ∈ S, (a i)^2+(b i)^2 = 1) (c : ℝ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → a i*a j+b i*b j ≤ c) :
    (∑ i ∈ S, ∑ j ∈ S, circlePrice c (a i*a j+b i*b j)) ≤
      (S.card : ℝ)*circlePrice c 1 := by
  classical
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, if j=i then circlePrice c 1 else 0 := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      by_cases he : j=i
      · subst j
        simp only [ite_true]
        have H := hu i hi
        simpa only [← sq] using le_of_eq (congrArg (circlePrice c) H)
      · rw [if_neg he]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hsep i hi j hj (Ne.symm he))) (sq_nonneg _)
    _ = _ := by simp

theorem circle_card_le_five {ι : Type*} (S : Finset ι) (a b : ι → ℝ)
    (hu : ∀ i ∈ S, (a i)^2+(b i)^2 = 1)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → a i*a j+b i*b j ≤ 1/3) : S.card ≤ 5 := by
  have hl := circlePrice_sum_lower S a b hu (1/3) le_rfl
  have hh := circlePrice_sum_upper S a b hu (1/3) hsep
  norm_num [circlePrice] at hl hh
  by_contra hn
  have hc : (6 : ℝ) ≤ S.card := by exact_mod_cast (by omega : 6 ≤ S.card)
  nlinarith

theorem circle_card_le_four {ι : Type*} (S : Finset ι) (a b : ι → ℝ)
    (hu : ∀ i ∈ S, (a i)^2+(b i)^2 = 1)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → a i*a j+b i*b j ≤ 97/322) : S.card ≤ 4 := by
  have hl := circlePrice_sum_lower S a b hu (97/322) (by norm_num)
  have hh := circlePrice_sum_upper S a b hu (97/322) hsep
  norm_num [circlePrice] at hl hh
  by_contra hn
  have hc : (5 : ℝ) ≤ S.card := by exact_mod_cast (by omega : 5 ≤ S.card)
  nlinarith

#print axioms circle_second_feature
#print axioms circle_third_feature
#print axioms circle_card_le_five
end Erdos1084.Chain3D.PaperB
