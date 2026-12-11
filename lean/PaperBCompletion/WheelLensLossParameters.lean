import PaperBCompletion.TriangleCalculus
import Mathlib.Tactic.Positivity

/-! Exact wheel opening parameters. No decimal angle certificates are used. -/
namespace Erdos1084.PaperBCompletion
open Set

noncomputable def wheelRimProduct (x : ℝ) : ℝ :=
  (1 + 3*Real.cos (triangleThreshold+x))/4
noncomputable def wheelLossMax : ℝ := Real.arccos (1/9 : ℝ)-triangleThreshold
noncomputable def wheelLossEta : ℝ := 2*Real.pi-5*triangleThreshold
noncomputable def wheelLossDomain : Set ℝ := Icc 0 wheelLossMax

theorem wheel_cos_four_threshold : Real.cos (4*triangleThreshold) = (17/81 : ℝ) := by
  have he : 4*triangleThreshold = 2*(2*triangleThreshold) := by ring
  rw [he, Real.cos_two_mul, Real.cos_two_mul, triangleThreshold_cos]
  norm_num

theorem wheel_sin_four_threshold :
    Real.sin (4*triangleThreshold) = -(28/27 : ℝ)*Real.sin triangleThreshold := by
  have he : 4*triangleThreshold = 2*(2*triangleThreshold) := by ring
  rw [he, Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul, triangleThreshold_cos]
  ring

theorem wheel_sin_five_threshold :
    Real.sin (5*triangleThreshold) = -(11/81 : ℝ)*Real.sin triangleThreshold := by
  have he : 5*triangleThreshold = 4*triangleThreshold+triangleThreshold := by ring
  rw [he, Real.sin_add, wheel_sin_four_threshold, wheel_cos_four_threshold, triangleThreshold_cos]
  ring

theorem wheelLossEta_pos : 0 < wheelLossEta := by
  have ht := triangleThreshold_bounds
  have hs : 0 < Real.sin triangleThreshold :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hn : Real.sin (5*triangleThreshold) < 0 := by rw [wheel_sin_five_threshold]; nlinarith only [hs]
  by_contra hh
  have he : 0 ≤ 5*triangleThreshold-2*Real.pi := by dsimp [wheelLossEta] at hh; linarith
  have hepi : 5*triangleThreshold-2*Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hp := Real.sin_nonneg_of_mem_Icc (show 5*triangleThreshold-2*Real.pi ∈ Icc 0 Real.pi from ⟨he,hepi⟩)
  rw [Real.sin_sub_two_pi] at hp
  exact (not_lt_of_ge hp) hn

theorem wheelLossEta_lt_max : wheelLossEta < wheelLossMax := by
  have ht := triangleThreshold_bounds
  have ha0 : 0 ≤ 2*Real.pi-4*triangleThreshold := by linarith
  have hapi : 2*Real.pi-4*triangleThreshold ≤ Real.pi := by linarith
  have hc : Real.cos (2*Real.pi-4*triangleThreshold) = (17/81 : ℝ) := by
    rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi, wheel_cos_four_threshold]
    ring
  have ha : 2*Real.pi-4*triangleThreshold = Real.arccos (17/81 : ℝ) := by
    rw [← hc, Real.arccos_cos ha0 hapi]
  have hh : Real.arccos (17/81 : ℝ) < Real.arccos (1/9 : ℝ) :=
    Real.strictAntiOn_arccos (by norm_num) (by norm_num) (by norm_num)
  dsimp [wheelLossEta, wheelLossMax]
  linarith

theorem wheelRimProduct_zero : wheelRimProduct 0 = (1/2 : ℝ) := by
  simp [wheelRimProduct, triangleThreshold_cos]
  norm_num

theorem wheelRimProduct_eta : wheelRimProduct wheelLossEta = (11/27 : ℝ) := by
  have he : triangleThreshold+wheelLossEta = 2*Real.pi-4*triangleThreshold := by dsimp [wheelLossEta]; ring
  dsimp [wheelRimProduct]
  rw [he, Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi, wheel_cos_four_threshold]
  norm_num

theorem wheelLossMax_pos : 0 < wheelLossMax := lt_trans wheelLossEta_pos wheelLossEta_lt_max

theorem wheel_angle_bounds {x : ℝ} (hx : x ∈ wheelLossDomain) :
    0 ≤ triangleThreshold+x ∧ triangleThreshold+x ≤ Real.pi := by
  have ht := triangleThreshold_bounds
  have ha := Real.arccos_le_pi (1/9 : ℝ)
  dsimp [wheelLossDomain, wheelLossMax] at hx
  constructor <;> linarith [Real.pi_pos,hx.1,hx.2,ht.1,ht.2]

theorem wheelRimProduct_bounds {x : ℝ} (hx : x ∈ wheelLossDomain) :
    (1/3 : ℝ) ≤ wheelRimProduct x ∧ wheelRimProduct x ≤ (1/2 : ℝ) := by
  have ht := triangleThreshold_bounds
  have hb := wheel_angle_bounds hx
  have hlow : triangleThreshold+x ≤ Real.arccos (1/9 : ℝ) := by
    have := hx.2; dsimp [wheelLossDomain, wheelLossMax] at *; linarith
  have hc1 := Real.cos_le_cos_of_nonneg_of_le_pi hb.1 (Real.arccos_le_pi (1/9 : ℝ)) hlow
  have hc2 := Real.cos_le_cos_of_nonneg_of_le_pi
    (show 0 ≤ triangleThreshold by linarith [Real.pi_pos]) hb.2
    (show triangleThreshold ≤ triangleThreshold+x by linarith [hx.1])
  rw [Real.cos_arccos (by norm_num) (by norm_num)] at hc1
  rw [triangleThreshold_cos] at hc2
  dsimp [wheelRimProduct]
  constructor <;> linarith

theorem wheelRimProduct_strict_bounds {x : ℝ} (hx : x ∈ Ioo 0 wheelLossMax) :
    (1/3 : ℝ) < wheelRimProduct x ∧ wheelRimProduct x < (1/2 : ℝ) := by
  have hb := wheel_angle_bounds (show x ∈ wheelLossDomain from ⟨hx.1.le,hx.2.le⟩)
  have ht := triangleThreshold_bounds
  have hlow : triangleThreshold+x < Real.arccos (1/9 : ℝ) := by dsimp [wheelLossMax] at hx; linarith [hx.2]
  have hc1 := Real.cos_lt_cos_of_nonneg_of_le_pi hb.1 (Real.arccos_le_pi (1/9 : ℝ)) hlow
  have hc2 := Real.cos_lt_cos_of_nonneg_of_le_pi
    (show 0 ≤ triangleThreshold by linarith [Real.pi_pos]) hb.2 (show triangleThreshold < triangleThreshold+x by linarith [hx.1])
  rw [Real.cos_arccos (by norm_num) (by norm_num)] at hc1
  rw [triangleThreshold_cos] at hc2
  dsimp [wheelRimProduct]
  constructor <;> linarith

theorem wheelRimProduct_antitone : AntitoneOn wheelRimProduct wheelLossDomain := by
  intro x hx y hy hxy
  have hb := wheel_angle_bounds hx
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi hb.1 (wheel_angle_bounds hy).2
    (show triangleThreshold+x ≤ triangleThreshold+y by linarith)
  dsimp [wheelRimProduct]
  linarith

#print axioms wheelLossEta_pos
#print axioms wheelLossEta_lt_max
#print axioms wheelRimProduct_bounds
end Erdos1084.PaperBCompletion
