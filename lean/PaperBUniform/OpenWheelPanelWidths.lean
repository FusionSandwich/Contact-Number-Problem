import PaperBUniform.OpenWheelPanelGrid
import Mathlib.Analysis.Real.Pi.Bounds
import PaperBUniform.WheelLatitudeGeometry
import PaperBCompletion.ActualSparseLocalPricesCosine

/-! Convert the integer dot-product gates into coverage on every point
of each panel and each spoke-height band. -/
namespace Erdos1084.PaperBUniform

open Set PaperBCompletion

noncomputable section

namespace OpenWheelGrid

open CompleteWheelGrid (cosineDenominator cosineNumerator)

theorem cosine_grid_lower (m : ℕ) :
    (CompleteWheelGrid.cosineNumerator (m:Int):ℝ) ≤
      (CompleteWheelGrid.cosineDenominator:ℝ)*Real.cos ((m:ℝ)/1000000) := by
  have h := sparse_cos_lower_fourteen ((m:ℝ)/1000000) (by positivity)
  have hD : 0 ≤ (CompleteWheelGrid.cosineDenominator:ℝ) := by
    norm_num [CompleteWheelGrid.cosineDenominator]
  apply le_trans _ (mul_le_mul_of_nonneg_left h hD)
  apply le_of_eq
  unfold CompleteWheelGrid.cosineNumerator CompleteWheelGrid.cosineDenominator
  push_cast
  ring

theorem endpoint_gate_real (K : ℕ) (hK : 0 < K) (Z : ℤ) (H m : ℕ)
    (hZ : (Z:ℝ)/12800 ∈ Icc (-1:ℝ) 1) (hH : (H:ℝ)/K ∈ Icc (-1:ℝ) 1)
    (hgate : 0 ≤ cosineNumerator m ∧
      (63*12800*K-100*Z*H)^2*cosineDenominator^2 ≤
        10000*(12800^2-Z^2)*((K:Int)^2-(H:Int)^2)*cosineNumerator m^2) :
    (0.63:ℝ) ≤ latitudeDot ((Z:ℝ)/12800) ((H:ℝ)/K) (Real.cos ((m:ℝ)/1000000)) := by
  let C : ℝ := CompleteWheelGrid.cosineDenominator
  let P : ℝ := CompleteWheelGrid.cosineNumerator (m:Int)
  let z : ℝ := (Z:ℝ)/12800
  let h : ℝ := (H:ℝ)/K
  let R := latitudeRadius z * latitudeRadius h
  have hC : 0 < C := by norm_num [C,CompleteWheelGrid.cosineDenominator]
  have hP : 0 ≤ P := by
    dsimp only [P]
    exact_mod_cast hgate.1
  have hR : 0 ≤ R := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hz : 0 ≤ 1-z^2 := by
    have A : 0 ≤ 1-z := sub_nonneg.mpr hZ.2
    have B : 0 ≤ 1+z := by
      have hz1 := hZ.1
      change (-1:ℝ) ≤ z at hz1
      linarith only [hz1]
    nlinarith only [mul_nonneg A B]
  have hh : 0 ≤ 1-h^2 := by
    have A : 0 ≤ 1-h := sub_nonneg.mpr hH.2
    have B : 0 ≤ 1+h := by
      have hh1 := hH.1
      change (-1:ℝ) ≤ h at hh1
      linarith only [hh1]
    nlinarith only [mul_nonneg A B]
  have hI :
      (63*12800*(K:ℝ)-100*(Z:ℝ)*(H:ℝ))^2*C^2 ≤
        10000*(12800^2-(Z:ℝ)^2)*((K:ℝ)^2-(H:ℝ)^2)*P^2 := by
    dsimp only [C,P]
    exact_mod_cast hgate.2
  have hK' : 0 < (K:ℝ) := by exact_mod_cast hK
  have hZ' : 12800*z = (Z:ℝ) := by unfold z; ring
  have hH' : (K:ℝ)*h = (H:ℝ) := by
    unfold h
    field_simp [hK'.ne']
  have hRSquare : R^2 = (1-z^2)*(1-h^2) := by
    unfold R latitudeRadius
    rw [mul_pow,Real.sq_sqrt hz,Real.sq_sqrt hh]
  have hSquare : (((0.63:ℝ)-z*h)*C)^2 ≤ (R*P)^2 := by
    apply (mul_le_mul_iff_right₀ (show 0 < (100*12800*(K:ℝ))^2 by positivity)).mp
    calc
      (100*12800*(K:ℝ))^2 * ((0.63-z*h)*C)^2 =
          (63*12800*(K:ℝ)-100*(Z:ℝ)*(H:ℝ))^2*C^2 := by rw [←hZ',←hH']; ring
      _ ≤ 10000*(12800^2-(Z:ℝ)^2)*((K:ℝ)^2-(H:ℝ)^2)*P^2 := hI
      _ = (100*12800*(K:ℝ))^2*(R*P)^2 := by
        rw [mul_pow R P 2,hRSquare]
        rw [←hZ',←hH']
        ring
  have hLe : ((0.63:ℝ)-z*h)*C ≤ R*P := by
    by_contra! hbad
    have hRP := mul_nonneg hR hP
    nlinarith only [hSquare,mul_pos (sub_pos.mpr hbad)
      (add_pos_of_pos_of_nonneg (hRP.trans_lt hbad) hRP)]
  have hDot : (0.63:ℝ)-z*h ≤ R*Real.cos ((m:ℝ)/1000000) := by
    apply (mul_le_mul_iff_left₀ hC).mp
    calc
      _ ≤ R*P := hLe
      _ ≤ R*(C*Real.cos ((m:ℝ)/1000000)) :=
        mul_le_mul_of_nonneg_left (cosine_grid_lower m) hR
      _ = _ := by ring
  change (0.63:ℝ) ≤ z*h+R*Real.cos ((m:ℝ)/1000000)
  linarith only [hDot]

def realLo (i : Fin 64) : ℝ := (lo i.val:ℝ)/12800
def realHi (i : Fin 64) : ℝ := (hi i.val:ℝ)/12800
def realWidth (c : Fin 3) (i : Fin 64) : ℝ := (width c i.val:ℝ)/1000000

theorem real_panel_bounds (i : Fin 64) :
    0 < realLo i ∧ realLo i ≤ realHi i ∧ realHi i ≤ (0.63:ℝ) := by
  obtain ⟨h₀,h₁,h₂,_⟩ := panel_bounds i
  have A : (0:ℝ) < lo i.val := by exact_mod_cast h₀
  have B : (lo i.val:ℝ) ≤ hi i.val := by exact_mod_cast h₁
  have C : (hi i.val:ℝ) ≤ 8064 := by exact_mod_cast h₂
  refine ⟨?_,?_,?_⟩ <;> dsimp [realLo,realHi] <;> linarith only [A,B,C]

theorem real_width_bounds (c : Fin 3) (i : Fin 64) :
    0 ≤ realWidth c i ∧ realWidth c i ≤ Real.pi/2 := by
  have hw : (width c i.val:ℝ) ≤ 1400000 := by exact_mod_cast (width_gate c i).1
  refine ⟨by unfold realWidth; positivity,?_⟩
  unfold realWidth
  linarith only [hw,Real.pi_gt_three]

/-- The lower half-width at each of the four rectangle corners is valid
throughout both intervals by concavity of the semicircle profile. -/
theorem real_width_gate (c : Fin 3) (i : Fin 64) (hw : 0 < realWidth c i)
    {z h : ℝ} (hz : z ∈ Ico (realLo i) (realHi i))
    (hh : h ∈ Icc ((heightLo c:ℝ)/18) ((heightHi c:ℝ)/18)) :
    (0.63:ℝ) ≤ latitudeDot (if south i.val then -z else z) h (Real.cos (realWidth c i)) := by
  obtain ⟨_,_,_,ha,hb,hc,hd⟩ := panel_bounds i
  have hzL : (signedLo i.val:ℝ)/12800 ∈ Icc (-1:ℝ) 1 := by
    have A : (-12800:ℝ) ≤ signedLo i.val := by exact_mod_cast ha
    have B : (signedLo i.val:ℝ) ≤ 12800 := by exact_mod_cast hb
    exact ⟨by linarith only [A],by linarith only [B]⟩
  have hzH : (signedHi i.val:ℝ)/12800 ∈ Icc (-1:ℝ) 1 := by
    have A : (-12800:ℝ) ≤ signedHi i.val := by exact_mod_cast hc
    have B : (signedHi i.val:ℝ) ≤ 12800 := by exact_mod_cast hd
    exact ⟨by linarith only [A],by linarith only [B]⟩
  have hH : (heightHi c:ℝ) ≤ 9 := by exact_mod_cast (height_bounds c).2
  have hL : (heightLo c:ℝ) ≤ heightHi c := by exact_mod_cast (height_bounds c).1
  have hL₀ : 0 ≤ (heightLo c:ℝ) := by positivity
  have hH₀ : 0 ≤ (heightHi c:ℝ) := by positivity
  have hhL : (heightLo c:ℝ)/18 ∈ Icc (-1:ℝ) 1 :=
    ⟨by linarith only [hL₀],by linarith only [hL,hH]⟩
  have hhH : (heightHi c:ℝ)/18 ∈ Icc (-1:ℝ) 1 :=
    ⟨by linarith only [hH₀],by linarith only [hH]⟩
  have hz' : (if south i.val then -z else z) ∈
      Icc ((signedLo i.val:ℝ)/12800) ((signedHi i.val:ℝ)/12800) := by
    cases hs : south i.val
    · simpa [signedLo,signedHi,hs,realLo,realHi] using
        (show z ∈ Icc (realLo i) (realHi i) from ⟨hz.1,hz.2.le⟩)
    · simpa [signedLo,signedHi,hs,realLo,realHi,neg_div] using
        (show -z ∈ Icc (-(realHi i)) (-(realLo i)) from ⟨neg_le_neg hz.2.le,neg_le_neg hz.1⟩)
  have hcos : 0 ≤ Real.cos (realWidth c i) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith only [hw,Real.pi_pos],(real_width_bounds c i).2⟩
  have hm : width c i.val ≠ 0 := by
    intro hm
    simp [realWidth,hm] at hw
  obtain ⟨hLL,hLH,hHL,hHH⟩ := (width_gate c i).2.resolve_left hm
  exact latitude_rectangle_cap_gate hzL hzH hhL hhH hz' hh hcos
    (endpoint_gate_real 18 (by decide) _ _ _ hzL hhL hLL)
    (endpoint_gate_real 18 (by decide) _ _ _ hzL hhH hLH)
    (endpoint_gate_real 18 (by decide) _ _ _ hzH hhL hHL)
    (endpoint_gate_real 18 (by decide) _ _ _ hzH hhH hHH)

#print axioms real_width_gate

end OpenWheelGrid

end
end Erdos1084.PaperBUniform
