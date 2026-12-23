import PaperBUniform.OpenWheelManyGrid
import PaperBUniform.OpenWheelGapGeometry

/-! Real interpretation of the open-wheel tables for general spoke
heights. A lower bearing bound uses the lower heights of the two
spokes and the largest allowed rim dot. -/
namespace Erdos1084.PaperBUniform.OpenWheelManyGrid

open Set PaperBCompletion
open CompleteWheelGrid (cosineDenominator cosineNumerator)

noncomputable section

def realLo (i : Fin 96) : ℝ := (lo i.val:ℝ)/12800
def realHi (i : Fin 96) : ℝ := (hi i.val:ℝ)/12800
def realWidth (b : Fin 3) (i : Fin 96) : ℝ := (width b i.val:ℝ)/1000000
def realHeightLo (b : Fin 3) : ℝ := (heightLo b:ℝ)/120
def realHeightHi (b : Fin 3) : ℝ := (heightHi b:ℝ)/120

theorem heightLo_mem (b : Fin 3) : realHeightLo b ∈ Icc (1/3:ℝ) (1/2) := by
  fin_cases b <;> norm_num [realHeightLo,heightLo]

theorem heightHi_mem (b : Fin 3) : realHeightHi b ∈ Icc (1/3:ℝ) (1/2) := by
  fin_cases b <;> norm_num [realHeightHi,heightHi]

theorem exists_height_band {h : ℝ} (hh : h ∈ Icc (1/3:ℝ) (1/2)) :
    ∃ b : Fin 3, h ∈ Icc (realHeightLo b) (realHeightHi b) := by
  by_cases h₀ : h ≤ (50/120:ℝ)
  · refine ⟨0,?_⟩
    change h ∈ Icc (40/120:ℝ) (50/120)
    exact ⟨by linarith only [hh.1],h₀⟩
  · by_cases h₁ : h ≤ (58/120:ℝ)
    · exact ⟨1,(show h ∈ Icc (50/120:ℝ) (58/120) from ⟨(not_le.mp h₀).le,h₁⟩)⟩
    · refine ⟨2,?_⟩
      change h ∈ Icc (58/120:ℝ) (60/120)
      exact ⟨(not_le.mp h₁).le,by linarith only [hh.2]⟩

theorem real_panel_bounds (i : Fin 96) :
    0 < realLo i ∧ realLo i ≤ realHi i ∧ realHi i ≤ (0.63:ℝ) := by
  obtain ⟨h₀,h₁,h₂,_⟩ := panel_bounds i
  have A : (0:ℝ) < lo i.val := by exact_mod_cast h₀
  have B : (lo i.val:ℝ) ≤ hi i.val := by exact_mod_cast h₁
  have C : (hi i.val:ℝ) ≤ 8064 := by exact_mod_cast h₂
  refine ⟨?_,?_,?_⟩ <;> dsimp [realLo,realHi] <;> linarith only [A,B,C]

theorem real_width_bounds (b : Fin 3) (i : Fin 96) :
    0 ≤ realWidth b i ∧ realWidth b i ≤ Real.pi/2 := by
  have hw : (width b i.val:ℝ) ≤ 1400000 := by exact_mod_cast (width_gate b i).1
  refine ⟨by unfold realWidth; positivity,?_⟩
  unfold realWidth
  linarith only [hw,Real.pi_gt_three]

theorem real_width_gate (b : Fin 3) (i : Fin 96) (hw : 0 < realWidth b i)
    {z h : ℝ} (hz : z ∈ Ico (realLo i) (realHi i))
    (hh : h ∈ Icc (realHeightLo b) (realHeightHi b)) :
    (0.63:ℝ) ≤ latitudeDot (if south i.val then -z else z) h (Real.cos (realWidth b i)) := by
  obtain ⟨_,_,_,ha,hb,hc,hd⟩ := panel_bounds i
  have hzL : (signedLo i.val:ℝ)/12800 ∈ Icc (-1:ℝ) 1 := by
    have A : (-12800:ℝ) ≤ signedLo i.val := by exact_mod_cast ha
    have B : (signedLo i.val:ℝ) ≤ 12800 := by exact_mod_cast hb
    exact ⟨by linarith only [A],by linarith only [B]⟩
  have hzH : (signedHi i.val:ℝ)/12800 ∈ Icc (-1:ℝ) 1 := by
    have A : (-12800:ℝ) ≤ signedHi i.val := by exact_mod_cast hc
    have B : (signedHi i.val:ℝ) ≤ 12800 := by exact_mod_cast hd
    exact ⟨by linarith only [A],by linarith only [B]⟩
  have hhL : realHeightLo b ∈ Icc (-1:ℝ) 1 := Icc_subset_Icc (by norm_num) (by norm_num) (heightLo_mem b)
  have hhH : realHeightHi b ∈ Icc (-1:ℝ) 1 := Icc_subset_Icc (by norm_num) (by norm_num) (heightHi_mem b)
  have hz' : (if south i.val then -z else z) ∈
      Icc ((signedLo i.val:ℝ)/12800) ((signedHi i.val:ℝ)/12800) := by
    cases hs : south i.val
    · simpa [signedLo,signedHi,hs,realLo,realHi] using
        (show z ∈ Icc (realLo i) (realHi i) from ⟨hz.1,hz.2.le⟩)
    · simpa [signedLo,signedHi,hs,realLo,realHi,neg_div] using
        (show -z ∈ Icc (-(realHi i)) (-(realLo i)) from ⟨neg_le_neg hz.2.le,neg_le_neg hz.1⟩)
  have hcos : 0 ≤ Real.cos (realWidth b i) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith only [hw,Real.pi_pos],(real_width_bounds b i).2⟩
  have hm : width b i.val ≠ 0 := by
    intro hm
    simp [realWidth,hm] at hw
  obtain ⟨hLL,hLH,hHL,hHH⟩ := (width_gate b i).2.resolve_left hm
  exact latitude_rectangle_cap_gate hzL hzH hhL hhH hz' hh hcos
    (OpenWheelGrid.endpoint_gate_real 120 (by decide) _ _ _ hzL hhL hLL)
    (OpenWheelGrid.endpoint_gate_real 120 (by decide) _ _ _ hzL hhH hLH)
    (OpenWheelGrid.endpoint_gate_real 120 (by decide) _ _ _ hzH hhL hHL)
    (OpenWheelGrid.endpoint_gate_real 120 (by decide) _ _ _ hzH hhH hHH)

theorem real_gap_lower (a b : Fin 3) (missing : Bool) :
    let q : ℝ := if missing then 1/3 else 1/2
    (gapLower a b missing:ℝ)/1000000 ≤
      Real.arccos (triangleAngleCos q (realHeightLo a) (realHeightLo b)) := by
  dsimp only
  let q : ℝ := if missing then 1/3 else 1/2
  let x := realHeightLo a
  let y := realHeightLo b
  let m := gapLower a b missing
  let C : ℝ := cosineDenominator
  let N : ℝ := cosineNumerator (m:Int)
  let P : ℝ := (if missing then 2 else 3)*120^2-6*(heightLo a:ℝ)*(heightLo b:ℝ)
  let R := triangleAngleDen x y
  have hC : 0 < C := by norm_num [C,cosineDenominator]
  have hx : x ∈ Icc (1/3:ℝ) (1/2) := heightLo_mem a
  have hy : y ∈ Icc (1/3:ℝ) (1/2) := heightLo_mem b
  have hR : 0 < R := triangle_angle_den_pos _ _ hx.1 hx.2 hy.1 hy.2
  obtain ⟨hm,hP,hN,hG⟩ := gap_gate a b missing
  have hN' : 0 ≤ N := by
    dsimp only [N]
    exact_mod_cast hN
  have hG' : P^2*C^2 ≤ 36*(120^2-(heightLo a:ℝ)^2)*(120^2-(heightLo b:ℝ)^2)*N^2 := by
    have h := (Int.cast_le (R := ℝ)).mpr hG
    cases missing <;> (push_cast at h; dsimp only [P,C,N]; first | exact h | linarith only [h])
  have radiusSq (s : ℝ) (hs : s ∈ Icc (1/3:ℝ) (1/2)) : 0 ≤ 1-s^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ 1-s by linarith only [hs.2])
      (show 0 ≤ 1+s by linarith only [hs.1])]
  have hRSq : R^2 = (1-x^2)*(1-y^2) := by
    unfold R triangleAngleDen
    rw [mul_pow,Real.sq_sqrt (radiusSq x hx),Real.sq_sqrt (radiusSq y hy)]
  have hPSq : ((q-x*y)*C)^2 ≤ (R*N)^2 := by
    apply (mul_le_mul_iff_right₀ (show 0 < ((6*120^2:ℝ)^2) by norm_num)).mp
    calc
      ((6*120^2:ℝ)^2)*((q-x*y)*C)^2 = P^2*C^2 := by
        cases missing <;> simp [x,y,realHeightLo,P,q] <;> ring
      _ ≤ 36*(120^2-(heightLo a:ℝ)^2)*(120^2-(heightLo b:ℝ)^2)*N^2 := hG'
      _ = ((6*120^2:ℝ)^2)*(R*N)^2 := by
        rw [mul_pow R N 2,hRSq]
        unfold x y realHeightLo
        ring
  have hComp : (q-x*y)*C ≤ R*N := by
    by_contra! hbad
    have hRight := mul_nonneg hR.le hN'
    nlinarith only [hPSq,mul_pos (sub_pos.mpr hbad)
      (add_pos_of_pos_of_nonneg (hRight.trans_lt hbad) hRight)]
  have hCos : triangleAngleCos q x y ≤ Real.cos ((m:ℝ)/1000000) := by
    unfold triangleAngleCos
    change (q-x*y)/R ≤ _
    apply (div_le_iff₀ hR).mpr
    apply (mul_le_mul_iff_left₀ hC).mp
    calc
      _ ≤ R*N := hComp
      _ ≤ R*(C*Real.cos ((m:ℝ)/1000000)) :=
        mul_le_mul_of_nonneg_left (OpenWheelGrid.cosine_grid_lower m) hR.le
      _ = _ := by ring
  have H := Real.arccos_le_arccos hCos
  have hm' : (m:ℝ) ≤ 1500000 := by exact_mod_cast hm
  rw [Real.arccos_cos (by positivity) (by linarith only [hm',Real.pi_gt_three])] at H
  exact H

#print axioms real_width_gate
#print axioms real_gap_lower

end
end Erdos1084.PaperBUniform.OpenWheelManyGrid
