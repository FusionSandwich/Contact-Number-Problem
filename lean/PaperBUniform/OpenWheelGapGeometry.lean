import PaperBUniform.WheelBearings
import PaperBUniform.OpenWheelPanelWidths
import PaperBCompletion.ActualFaceEnvelopeCosine

/-! One distorted spoke changes the bearing only in its two incident
gaps. This calculation bounds those bearings by the endpoints of a
height interval when the other spoke is a contact. -/
namespace Erdos1084.PaperBUniform

open Set Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace

noncomputable section

theorem triangle_cos_antitone_spoke_height {q x y z : ℝ}
    (hq : q ∈ Icc (1/3:ℝ) (1/2))
    (hx : x ∈ Icc (1/3:ℝ) (1/2)) (hy : y ∈ Icc (1/3:ℝ) (1/2))
    (hz : z ∈ Icc (1/3:ℝ) (1/2)) (hxy : x ≤ y) :
    triangleAngleCos q y z ≤ triangleAngleCos q x z := by
  let DX := triangleAngleDen x z
  let DY := triangleAngleDen y z
  have hDX : 0 < DX := triangle_angle_den_pos _ _ hx.1 hx.2 hz.1 hz.2
  have hDY : 0 < DY := triangle_angle_den_pos _ _ hy.1 hy.2 hz.1 hz.2
  have radiusSq (s : ℝ) (hs : s ∈ Icc (1/3:ℝ) (1/2)) : 0 ≤ 1-s^2 := by
    nlinarith only [
      mul_nonneg (show 0 ≤ 1-s by linarith only [hs.2]) (show 0 ≤ 1+s by linarith only [hs.1])]
  have hDen (s : ℝ) (hs : s ∈ Icc (1/3:ℝ) (1/2)) :
      triangleAngleDen s z^2 = (1-s^2)*(1-z^2) := by
    unfold triangleAngleDen
    rw [mul_pow,Real.sq_sqrt (radiusSq s hs),Real.sq_sqrt (radiusSq z hz)]
  have h1 : (1/18:ℝ) ≤ (2*q*z)*((1-x)*(1-y)) := by
    have hprod : (1/4:ℝ) ≤ (1-x)*(1-y) := by
      simpa only [show (1/2:ℝ)*(1/2) = 1/4 by norm_num] using
        mul_le_mul (show (1/2:ℝ) ≤ 1-x by linarith only [hx.2])
          (show (1/2:ℝ) ≤ 1-y by linarith only [hy.2]) (by norm_num)
          (show 0 ≤ 1-x by linarith only [hx.2])
    have hqz := mul_le_mul hq.1 hz.1 (by norm_num : (0:ℝ) ≤ 1/3)
      (show 0 ≤ q by linarith only [hq.1])
    calc
      (1/18:ℝ) = (2/9)*(1/4) := by norm_num
      _ ≤ (2*q*z)*((1-x)*(1-y)) :=
        mul_le_mul (by linarith only [hqz]) hprod (by norm_num) (by linarith only [hqz])
  have h2 : (q-z)^2*(x+y) ≤ (1/36:ℝ) := by
    have hpow : (q-z)^2 ≤ (1/6:ℝ)^2 := by
      have h₀ : 0 ≤ (1/6:ℝ)-(q-z) := by linarith only [hq.2,hz.1]
      have h₁ : 0 ≤ (1/6:ℝ)+(q-z) := by linarith only [hq.1,hz.2]
      nlinarith only [mul_nonneg h₀ h₁]
    calc
      _ ≤ (1/6:ℝ)^2*1 := mul_le_mul hpow (by linarith only [hx.2,hy.2])
        (by linarith only [hx.1,hy.1]) (sq_nonneg _)
      _ = _ := by norm_num
  have hFactor : 0 ≤ 2*q*z*(1-x)*(1-y)-(q-z)^2*(x+y) := by
    nlinarith only [h1,h2]
  have hPoly := mul_nonneg (sub_nonneg.mpr hxy) hFactor
  have hWeighted := mul_nonneg hPoly (radiusSq z hz)
  have hSq : ((q-y*z)*DX)^2 ≤ ((q-x*z)*DY)^2 := by
    rw [mul_pow,mul_pow,show DX^2 = _ from hDen x hx,show DY^2 = _ from hDen y hy]
    nlinarith only [hWeighted]
  have hProd := mul_le_mul hx.2 hz.2 (by linarith only [hz.1] : 0 ≤ z) (by norm_num : (0:ℝ) ≤ 1/2)
  have hRight : 0 ≤ (q-x*z)*DY := mul_nonneg (by linarith only [hq.1,hProd]) hDY.le
  unfold triangleAngleCos
  apply (div_le_div_iff₀ hDY hDX).mpr
  by_contra! hbad
  nlinarith only [hSq,mul_pos (sub_pos.mpr hbad)
    (add_pos_of_pos_of_nonneg (hRight.trans_lt hbad) hRight)]

theorem bearing_angle_mono_at_exact_spoke {q x y : ℝ}
    (hq : q ∈ Icc (1/3:ℝ) (1/2))
    (hx : x ∈ Icc (1/3:ℝ) (1/2)) (hy : y ∈ Icc (1/3:ℝ) (1/2)) (hxy : x ≤ y) :
    Real.arccos (triangleAngleCos q x (1/2)) ≤ Real.arccos (triangleAngleCos q y (1/2)) :=
  Real.arccos_le_arccos (triangle_cos_antitone_spoke_height hq hx hy (by norm_num) hxy)

theorem bearing_angle_lower_from_spoke_heights {q Q xl yl x y : ℝ}
    (hQ : Q ∈ Icc (1/3:ℝ) (1/2)) (hq : q ≤ Q)
    (hxl : xl ∈ Icc (1/3:ℝ) (1/2)) (hyl : yl ∈ Icc (1/3:ℝ) (1/2))
    (hx : x ∈ Icc (1/3:ℝ) (1/2)) (hy : y ∈ Icc (1/3:ℝ) (1/2))
    (hxlx : xl ≤ x) (hyly : yl ≤ y) :
    Real.arccos (triangleAngleCos Q xl yl) ≤ Real.arccos (triangleAngleCos q x y) := by
  have hSym (p a b : ℝ) : triangleAngleCos p a b = triangleAngleCos p b a := by
    simp only [triangleAngleCos,triangleAngleDen,mul_comm]
  apply Real.arccos_le_arccos
  calc
    triangleAngleCos q x y ≤ triangleAngleCos Q x y := by
      unfold triangleAngleCos
      exact div_le_div_of_nonneg_right (sub_le_sub_right hq _)
        (triangle_angle_den_pos _ _ hx.1 hx.2 hy.1 hy.2).le
    _ ≤ triangleAngleCos Q xl y := triangle_cos_antitone_spoke_height hQ hxl hx hy hxlx
    _ = triangleAngleCos Q y xl := hSym _ _ _
    _ ≤ triangleAngleCos Q yl xl := triangle_cos_antitone_spoke_height hQ hyl hy hxl hyly
    _ = _ := hSym _ _ _

namespace OpenWheelGrid

open CompleteWheelGrid (cosineDenominator cosineNumerator)

private theorem cosine_grid_upper (m : ℕ) :
    (upperCosineDenominator:ℝ)*Real.cos ((m:ℝ)/1000000) ≤
      (upperCosineNumerator (m:Int):ℝ) := by
  have h := faceEnvelope_cos_upper_sixteen ((m:ℝ)/1000000) (by positivity)
  have hD : 0 ≤ (upperCosineDenominator:ℝ) := by
    norm_num [upperCosineDenominator,cosineDenominator]
  apply le_trans (mul_le_mul_of_nonneg_left h hD)
  apply le_of_eq
  unfold upperCosineNumerator upperCosineDenominator cosineNumerator cosineDenominator
  push_cast
  ring

/-- The checked grid endpoints enclose the real bearing at an exact
spoke and the tabulated second height. -/
theorem real_gap_bracket (j : Fin 4) (missing : Bool) :
    let H := 6+j.val
    let q : ℝ := if missing then 1/3 else 1/2
    let a := Real.arccos (triangleAngleCos q ((H:ℝ)/18) (1/2))
    (gapLower H missing:ℝ)/1000000 ≤ a ∧ a ≤ (gapUpper H missing:ℝ)/1000000 := by
  dsimp only
  let H := 6+j.val
  let q : ℝ := if missing then 1/3 else 1/2
  let t := (H:ℝ)/18
  let L := gapLower H missing
  let U := gapUpper H missing
  let DL : ℝ := cosineDenominator
  let DU : ℝ := upperCosineDenominator
  let NL : ℝ := cosineNumerator (L:Int)
  let NU : ℝ := upperCosineNumerator (U:Int)
  let p : ℝ := (if missing then 12 else 18) - (H:ℝ)
  let d : ℝ := 3*(324-(H:ℝ)^2)
  let r := Real.sqrt d
  have hH₁ : 6 ≤ H := by dsimp [H]; omega
  have hH₂ : H ≤ 9 := by have := j.isLt; dsimp [H]; omega
  have hH₁' : (6:ℝ) ≤ H := by exact_mod_cast hH₁
  have hH₂' : (H:ℝ) ≤ 9 := by exact_mod_cast hH₂
  have ht : t ∈ Icc (1/3:ℝ) (1/2) := ⟨by dsimp [t]; linarith only [hH₁'],
    by dsimp [t]; linarith only [hH₂']⟩
  have hp : 0 ≤ p := by cases missing <;> simp [p] <;> first | linarith only [hH₂'] | omega
  have htSq : 0 ≤ 1-t^2 := by
    nlinarith only [ht.1,ht.2,mul_nonneg
      (show 0 ≤ 1-t by linarith only [ht.2]) (show 0 ≤ 1+t by linarith only [ht.1])]
  have hDen : r = 36*triangleAngleDen t (1/2) := by
    unfold r triangleAngleDen
    rw [show d = (36:ℝ)^2*((1-t^2)*(1-(1/2)^2)) by dsimp [d,t]; ring,
      Real.sqrt_mul (by norm_num : 0 ≤ (36:ℝ)^2),
      Real.sqrt_sq (by norm_num : 0 ≤ (36:ℝ)),Real.sqrt_mul htSq]
  have hDen₀ := triangle_angle_den_pos t (1/2) ht.1 ht.2 (by norm_num) le_rfl
  have hr : 0 < r := by rw [hDen]; positivity
  have hrSq : r^2 = d := Real.sq_sqrt (by
    dsimp [d]
    nlinarith only [pow_le_pow_left₀ (show (0:ℝ) ≤ H by positivity) hH₂' 2])
  have hpNum : p = 36*(q-t*(1/2)) := by cases missing <;> simp [p,q,t] <;> ring
  have hRat : triangleAngleCos q t (1/2) = p/r := by
    unfold triangleAngleCos
    rw [hpNum,hDen]
    apply (div_eq_div_iff hDen₀.ne' (mul_pos (by norm_num) hDen₀).ne').mpr
    ring
  obtain ⟨hu,hNL,hNU,hLow,hHigh⟩ := gap_gate j missing
  have hL₀ : 0 < DL := by norm_num [DL,cosineDenominator]
  have hU₀ : 0 < DU := by norm_num [DU,upperCosineDenominator,cosineDenominator]
  have hNL' : 0 ≤ NL := by
    dsimp only [NL]
    exact_mod_cast hNL
  have hNU' : 0 ≤ NU := by
    dsimp only [NU]
    exact_mod_cast hNU
  have hpSq : p^2*DL^2 ≤ d*NL^2 := by
    cases missing <;> dsimp only [p,DL,d,NL] <;> exact_mod_cast hLow
  have huSq : d*NU^2 ≤ p^2*DU^2 := by
    cases missing <;> dsimp only [p,DU,d,NU] <;> exact_mod_cast hHigh
  have hLower : p/r ≤ NL/DL := by
    apply (div_le_div_iff₀ hr hL₀).mpr
    have hS : (p*DL)^2 ≤ (NL*r)^2 := by rw [mul_pow,mul_pow,hrSq,mul_comm (NL^2)]; exact hpSq
    have hRight : 0 ≤ NL*r := mul_nonneg hNL' hr.le
    by_contra! hbad
    nlinarith only [hS,mul_pos (sub_pos.mpr hbad)
      (add_pos_of_pos_of_nonneg (hRight.trans_lt hbad) hRight)]
  have hUpper : NU/DU ≤ p/r := by
    apply (div_le_div_iff₀ hU₀ hr).mpr
    have hS : (NU*r)^2 ≤ (p*DU)^2 := by rw [mul_pow,mul_pow,hrSq,mul_comm (NU^2)]; exact huSq
    have hRight : 0 ≤ p*DU := mul_nonneg hp hU₀.le
    by_contra! hbad
    nlinarith only [hS,mul_pos (sub_pos.mpr hbad)
      (add_pos_of_pos_of_nonneg (hRight.trans_lt hbad) hRight)]
  have hLcos : p/r ≤ Real.cos ((L:ℝ)/1000000) :=
    hLower.trans ((div_le_iff₀ hL₀).mpr (by simpa [mul_comm] using cosine_grid_lower L))
  have hUcos : Real.cos ((U:ℝ)/1000000) ≤ p/r :=
    ((le_div_iff₀ hU₀).mpr (by simpa [mul_comm] using cosine_grid_upper U)).trans hUpper
  have hUπ : (U:ℝ)/1000000 ≤ Real.pi := by
    have h : (U:ℝ) ≤ 1500000 := by exact_mod_cast hu
    linarith only [h,Real.pi_gt_three]
  have hLπ : (L:ℝ)/1000000 ≤ Real.pi := by
    have h : (L:ℝ) ≤ U := by unfold U gapUpper; push_cast; linarith
    linarith only [h,hUπ]
  have hA := Real.arccos_le_arccos hLcos
  have hB := Real.arccos_le_arccos hUcos
  rw [Real.arccos_cos (by positivity) hLπ] at hA
  rw [Real.arccos_cos (by positivity) hUπ] at hB
  change (L:ℝ)/1000000 ≤ Real.arccos (triangleAngleCos q t (1/2)) ∧
    Real.arccos (triangleAngleCos q t (1/2)) ≤ (U:ℝ)/1000000
  rw [hRat]
  exact ⟨hA,hB⟩

end OpenWheelGrid

#print axioms bearing_angle_mono_at_exact_spoke
#print axioms OpenWheelGrid.real_gap_bracket

end
end Erdos1084.PaperBUniform
