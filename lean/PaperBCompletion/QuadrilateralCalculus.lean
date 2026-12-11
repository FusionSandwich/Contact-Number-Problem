import PaperBCompletion.QuadrilateralFamily
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Convex.Deriv

/-!
# Derivatives of the actual canonical quadrilateral area formula

The formulas are differentiated, not supplied as derivative hypotheses.
Identifying the canonical arctan formula with geometric spherical area and
registering the convex embedding remain separate geometric obligations.
-/

namespace Erdos1084.PaperBCompletion

open Set
open scoped Topology

theorem quadGram_hasDerivAt (x y z : ℝ) :
    HasDerivAt (quadGram x y) (2*x*y-2*z) z := by
  have h := ((((hasDerivAt_const z (1 : ℝ)).add
    ((hasDerivAt_id z).const_mul (2*x*y))).sub_const (x^2)).sub_const (y^2)).sub
    ((hasDerivAt_id z).pow 2)
  simpa [quadGram,Pi.sub_apply,Pi.pow_apply,id_eq] using! h

theorem quad_area_denominator_identity (x y z : ℝ) :
    (1+x+y+z)^2+quadGram x y z = 2*(1+x)*(1+y)*(1+z) := by
  unfold quadGram
  ring

theorem quad_area_numerator_identity (x y z : ℝ) :
    quadGram x y z-(x*y-z)*(1+x+y+z) =
      (1+z-x-y)*(1+x)*(1+y) := by
  unfold quadGram
  ring

theorem quad_sign_derivative_identity (x y z : ℝ) :
    quadGram x y z-(1+z-x-y)*(x*y-z) =
      (1-x)*(1-y)*(1+x+y+z) := by
  unfold quadGram
  ring

noncomputable def quadTriangleSlope (x y z : ℝ) : ℝ :=
  -(1+z-x-y)/((1+z)*Real.sqrt (quadGram x y z))

noncomputable def quadTurnSign (x y z : ℝ) : ℝ :=
  (1+z-x-y)/Real.sqrt (quadGram x y z)

theorem quad_sqrt_cube (x y z : ℝ) (hG : 0 ≤ quadGram x y z) :
    (Real.sqrt (quadGram x y z))^3 =
      quadGram x y z*Real.sqrt (quadGram x y z) := by
  calc
    _ = (Real.sqrt (quadGram x y z))^2*Real.sqrt (quadGram x y z) := by ring
    _ = _ := by rw [Real.sq_sqrt hG]

theorem quad_sqrt_fifth (x y z : ℝ) (hG : 0 ≤ quadGram x y z) :
    (Real.sqrt (quadGram x y z))^5 =
      (quadGram x y z)^2*Real.sqrt (quadGram x y z) := by
  calc
    _ = ((Real.sqrt (quadGram x y z))^2)^2*Real.sqrt (quadGram x y z) := by ring
    _ = _ := by rw [Real.sq_sqrt hG]

theorem quad_sqrt_fourth (x y z : ℝ) (hG : 0 ≤ quadGram x y z) :
    (Real.sqrt (quadGram x y z))^4 = (quadGram x y z)^2 := by
  calc
    _ = ((Real.sqrt (quadGram x y z))^2)^2 := by ring
    _ = _ := by rw [Real.sq_sqrt hG]

theorem quad_sqrt_sixth (x y z : ℝ) (hG : 0 ≤ quadGram x y z) :
    (Real.sqrt (quadGram x y z))^6 = (quadGram x y z)^3 := by
  calc
    _ = ((Real.sqrt (quadGram x y z))^2)^3 := by ring
    _ = _ := by rw [Real.sq_sqrt hG]

theorem quadTriangleArea_hasDerivAt (x y z : ℝ)
    (hx : (1/3 : ℝ) ≤ x) (hy : (1/3 : ℝ) ≤ y)
    (hz : -1 < z) (hG : 0 < quadGram x y z) :
    HasDerivAt (quadTriangleArea x y) (quadTriangleSlope x y z) z := by
  have hQpos : 0 < 1+x+y+z := by linarith
  have hzpos : 0 < 1+z := by linarith
  have hspos : 0 < Real.sqrt (quadGram x y z) := Real.sqrt_pos.2 hG
  have hs := Real.sq_sqrt (le_of_lt hG)
  have hnum := (quadGram_hasDerivAt x y z).sqrt (ne_of_gt hG)
  have hden : HasDerivAt (fun t : ℝ => 1+x+y+t) 1 z := by
    simpa using (hasDerivAt_id z).const_add (1+x+y)
  have hraw := (hnum.div hden (ne_of_gt hQpos)).arctan.const_mul 2
  convert! hraw using 1 <;> try rfl
  unfold quadTriangleSlope
  simp only [Pi.div_apply]
  have hArc : 1+(Real.sqrt (quadGram x y z)/(1+x+y+z))^2 ≠ 0 := by
    nlinarith [sq_nonneg (Real.sqrt (quadGram x y z)/(1+x+y+z))]
  generalize hRoot : Real.sqrt (quadGram x y z) = r
  have hrpos : 0 < r := hRoot ▸ hspos
  have hrArc : 1+(r/(1+x+y+z))^2 ≠ 0 := hRoot ▸ hArc
  have hr2 : r^2 = quadGram x y z := hRoot ▸ hs
  have hr3 : r^3 = quadGram x y z*r := hRoot ▸ quad_sqrt_cube x y z hG.le
  have hr5 : r^5 = (quadGram x y z)^2*r := hRoot ▸ quad_sqrt_fifth x y z hG.le
  field_simp [hrpos.ne', hQpos.ne', hzpos.ne', hrArc]
  ring_nf
  simp only [hr2,hr3,hr5]
  unfold quadGram
  ring

theorem quadTurnSign_hasDerivAt (x y z : ℝ)
    (hG : 0 < quadGram x y z) :
    HasDerivAt (quadTurnSign x y)
      ((1-x)*(1-y)*(1+x+y+z)/(Real.sqrt (quadGram x y z))^3) z := by
  have hspos : 0 < Real.sqrt (quadGram x y z) := Real.sqrt_pos.2 hG
  have hs := Real.sq_sqrt (le_of_lt hG)
  have hn : HasDerivAt (fun t : ℝ => 1+t-x-y) 1 z := by
    simpa using (((hasDerivAt_id z).const_add 1).sub_const x).sub_const y
  have hraw := hn.div ((quadGram_hasDerivAt x y z).sqrt (ne_of_gt hG))
    (ne_of_gt hspos)
  convert! hraw using 1 <;> try rfl
  generalize hRoot : Real.sqrt (quadGram x y z) = r
  have hrpos : 0 < r := hRoot ▸ hspos
  have hr2 : r^2 = quadGram x y z := hRoot ▸ hs
  have hr3 : r^3 = quadGram x y z*r := hRoot ▸ quad_sqrt_cube x y z hG.le
  have hr5 : r^5 = (quadGram x y z)^2*r := hRoot ▸ quad_sqrt_fifth x y z hG.le
  field_simp [hrpos.ne']
  ring_nf
  simp only [hr2,hr3,hr5]
  unfold quadGram
  ring

theorem quadTurnSign_deriv_pos (x y z : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hz : -1 < z) (hG : 0 < quadGram x y z) :
    0 < deriv (quadTurnSign x y) z := by
  rw [(quadTurnSign_hasDerivAt x y z hG).deriv]
  apply div_pos
  · exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  · exact pow_pos (Real.sqrt_pos.2 hG) 3

/-- Exact cubic estimate used to establish strict concavity in the diagonal
cosine; no sampled derivative signs are used. -/
theorem quad_cubic_strict_negative (p a r : ℝ)
    (hp : (2/3 : ℝ) ≤ p) (ha0 : (1/4 : ℝ) ≤ a) (ha1 : a ≤ 1/2)
    (hr : 0 ≤ r) :
    -a*(2*p^2+p*r)+r^2*(a-r) < 0 := by
  have hp0 : 0 ≤ p := by linarith
  have ha : 0 ≤ a := by linarith
  have hp2 : (4/9 : ℝ) ≤ p^2 := by nlinarith
  have hpr : 0 ≤ p*r := mul_nonneg hp0 hr
  have hf : (8/9 : ℝ) ≤ 2*p^2+p*r := by nlinarith
  have hprod := mul_le_mul ha0 hf (by norm_num : (0 : ℝ) ≤ 8/9) ha
  have ha2 : a^2 ≤ (1/4 : ℝ) := by nlinarith
  have ha3 : a^3 ≤ (1/8 : ℝ) := by
    have hh := mul_le_mul_of_nonneg_right ha2 ha
    nlinarith
  have hc : 27*r^2*(a-r) ≤ 4*a^3 := by
    have hh := mul_nonneg (sq_nonneg (3*r-2*a)) (show 0 ≤ 3*r+a by linarith)
    nlinarith
  nlinarith

/-- The actual canonical area formula has a strictly negative second-
derivative numerator throughout the legal side box and positive Gram
domain. This is stronger than a supplied unimodality premise. -/
theorem quad_area_second_numerator_neg (x y z : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hz : -1 < z) (hG : 0 < quadGram x y z) :
    (1+z-x-y)*quadGram x y z -
      (1+z)*(1-x)*(1-y)*(1+x+y+z) < 0 := by
  have ha0 : (1/4 : ℝ) ≤ (1-x)*(1-y) := by
    have hh := mul_le_mul (show (1/2 : ℝ) ≤ 1-x by linarith)
      (show (1/2 : ℝ) ≤ 1-y by linarith) (by norm_num : (0 : ℝ) ≤ 1/2)
      (show 0 ≤ 1-x by linarith)
    nlinarith
  have ha1 : (1-x)*(1-y) ≤ (1/2 : ℝ) := by
    have hh := mul_le_mul (show 1-x ≤ (2/3 : ℝ) by linarith)
      (show 1-y ≤ (2/3 : ℝ) by linarith) (show 0 ≤ 1-y by linarith)
      (by norm_num : (0 : ℝ) ≤ 2/3)
    nlinarith
  by_cases hr : 0 ≤ 1+z-x-y
  · have hid : (1+z-x-y)*quadGram x y z -
        (1+z)*(1-x)*(1-y)*(1+x+y+z) =
        -((1-x)*(1-y))*(2*(x+y)^2+(x+y)*(1+z-x-y))+
          (1+z-x-y)^2*((1-x)*(1-y)-(1+z-x-y)) := by
      unfold quadGram
      ring
    rw [hid]
    exact quad_cubic_strict_negative (x+y) ((1-x)*(1-y)) (1+z-x-y)
      (by linarith) ha0 ha1 hr
  · have hn : (1+z-x-y)*quadGram x y z < 0 :=
      mul_neg_of_neg_of_pos (lt_of_not_ge hr) hG
    have hp : 0 < (1+z)*(1-x)*(1-y)*(1+x+y+z) :=
      mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
        (by linarith)
    linarith

theorem quadTriangleSlope_eq_sign (x y z : ℝ) :
    quadTriangleSlope x y z = -(quadTurnSign x y z/(1+z)) := by
  simp [quadTriangleSlope,quadTurnSign,div_eq_mul_inv,
    mul_comm,mul_left_comm,mul_assoc]
  ring

theorem quadTriangleSlope_hasDerivAt (x y z : ℝ)
    (hz : -1 < z) (hG : 0 < quadGram x y z) :
    HasDerivAt (quadTriangleSlope x y)
      (((1+z-x-y)*quadGram x y z-(1+z)*(1-x)*(1-y)*(1+x+y+z))/
        ((1+z)^2*(Real.sqrt (quadGram x y z))^3)) z := by
  have hzpos : 0 < 1+z := by linarith
  have hspos : 0 < Real.sqrt (quadGram x y z) := Real.sqrt_pos.2 hG
  have hd : HasDerivAt (fun t : ℝ => 1+t) 1 z := by
    simpa using (hasDerivAt_id z).const_add 1
  have hraw := ((quadTurnSign_hasDerivAt x y z hG).div hd (ne_of_gt hzpos)).neg
  have heq : quadTriangleSlope x y = (fun t => -(quadTurnSign x y t/(1+t))) := by
    funext t
    exact quadTriangleSlope_eq_sign x y t
  rw [heq]
  convert! hraw using 1 <;> try rfl
  unfold quadTurnSign
  generalize hRoot : Real.sqrt (quadGram x y z) = r
  have hrpos : 0 < r := hRoot ▸ hspos
  have hr2 : r^2 = quadGram x y z := hRoot ▸ Real.sq_sqrt hG.le
  have hr4 : r^4 = (quadGram x y z)^2 := hRoot ▸ quad_sqrt_fourth x y z hG.le
  have hr6 : r^6 = (quadGram x y z)^3 := hRoot ▸ quad_sqrt_sixth x y z hG.le
  field_simp [hrpos.ne',hzpos.ne']
  ring_nf
  simp only [hr2,hr4,hr6]

theorem quadTriangleSlope_deriv_neg (x y z : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hz : -1 < z) (hG : 0 < quadGram x y z) :
    deriv (quadTriangleSlope x y) z < 0 := by
  rw [(quadTriangleSlope_hasDerivAt x y z hz hG).deriv]
  apply div_neg_of_neg_of_pos (quad_area_second_numerator_neg x y z hx0 hx1 hy0 hy1 hz hG)
  exact mul_pos (sq_pos_of_pos (by linarith)) (pow_pos (Real.sqrt_pos.2 hG) 3)

/-- Actual strict concavity of the explicit canonical triangle area formula
on every convex positive-Gram domain in the legal side box. Concavity is
derived from the differentiated formula and exact numerator inequality. -/
theorem quadTriangleArea_strictConcaveOn (S : Set ℝ) (x y : ℝ)
    (hS : Convex ℝ S)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hDomain : ∀ z ∈ S, -1 < z ∧ 0 < quadGram x y z) :
    StrictConcaveOn ℝ S (quadTriangleArea x y) := by
  apply strictConcaveOn_of_deriv2_neg hS
    (continuousOn_quadTriangleArea S x y hx0 hy0 (fun z hz => (hDomain z hz).1))
  intro z hz
  obtain ⟨hz0,hG⟩ := hDomain z (interior_subset hz)
  have hleft : ∀ᶠ t : ℝ in 𝓝 z, -1 < t := Ioi_mem_nhds hz0
  have hright : ∀ᶠ t : ℝ in 𝓝 z, 0 < quadGram x y t :=
    (isOpen_lt continuous_const (continuous_quadGram x y)).mem_nhds hG
  have heq : deriv (quadTriangleArea x y) =ᶠ[𝓝 z] quadTriangleSlope x y :=
    (hleft.and hright).mono (fun t ht =>
      (quadTriangleArea_hasDerivAt x y t hx0 hy0 ht.1 ht.2).deriv)
  change deriv (deriv (quadTriangleArea x y)) z < 0
  rw [heq.deriv_eq]
  exact quadTriangleSlope_deriv_neg x y z hx0 hx1 hy0 hy1 hz0 hG

#print axioms quadTriangleArea_hasDerivAt
#print axioms quadTurnSign_hasDerivAt
#print axioms quadTurnSign_deriv_pos
#print axioms quad_area_second_numerator_neg
#print axioms quadTriangleSlope_hasDerivAt
#print axioms quadTriangleArea_strictConcaveOn

end Erdos1084.PaperBCompletion
