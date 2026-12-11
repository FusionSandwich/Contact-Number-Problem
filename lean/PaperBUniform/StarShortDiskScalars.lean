import PaperBUniform.StarShortDiskCredit
import Mathlib.Analysis.Convex.Jensen

/-! Scalar certificates for the exact disk area as a function of the
original dot deficit. Convexity permits averaging within one recipient
class before applying the outward real-arithmetic enclosure. -/
namespace Erdos1084.PaperBUniform

open Set Chain3D Chain3D.PaperB
open scoped BigOperators

noncomputable section

local notation "R₀" => (158731/100000:ℝ)
local notation "πl" => (3.14159265358979323846:ℝ)

theorem short_distortion_disk_area_formula {w : ℝ} (hw : 0 ≤ w) :
    shortDistortionDiskArea w = 2*Real.pi*R₀^2*
      (1-(Real.sqrt (1+2*w)+Real.sqrt ((3-2*w)*(R₀^2-1)))/(2*R₀)) := by
  have h : 0 ≤ 1+2*w := by linarith only [hw]
  unfold shortDistortionDiskArea physicalDiskArea physicalDiskCos
  rw [Real.sq_sqrt h,show 4-(1+2*w) = 3-2*w by ring]

private theorem sqrt_weighted_sum_lower {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    a*Real.sqrt x+b*Real.sqrt y ≤ Real.sqrt (a*x+b*y) := by
  apply Real.le_sqrt_of_sq_le
  have H : a*x+b*y-(a*Real.sqrt x+b*Real.sqrt y)^2 =
      a*b*(Real.sqrt x-Real.sqrt y)^2 := by
    calc
      _ = (a+b)*(a*(Real.sqrt x)^2+b*(Real.sqrt y)^2)-
          (a*Real.sqrt x+b*Real.sqrt y)^2 := by rw [hab,Real.sq_sqrt hx,Real.sq_sqrt hy,one_mul]
      _ = _ := by ring
  linarith only [H,mul_nonneg (mul_nonneg ha hb) (sq_nonneg (Real.sqrt x-Real.sqrt y))]

theorem short_distortion_disk_area_convex :
    ConvexOn ℝ (Icc (0:ℝ) (1/6)) shortDistortionDiskArea := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb hab
  change shortDistortionDiskArea (a*x+b*y) ≤ a*shortDistortionDiskArea x+b*shortDistortionDiskArea y
  have hz : 0 ≤ a*x+b*y := add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)
  have hx₀ : 0 ≤ 1+2*x := by linarith only [hx.1]
  have hy₀ : 0 ≤ 1+2*y := by linarith only [hy.1]
  have hx₁ : 0 ≤ (3-2*x)*(R₀^2-1) :=
    mul_nonneg (by linarith only [hx.2]) (by norm_num)
  have hy₁ : 0 ≤ (3-2*y)*(R₀^2-1) :=
    mul_nonneg (by linarith only [hy.2]) (by norm_num)
  have hS := sqrt_weighted_sum_lower hx₀ hy₀ ha hb hab
  have hT := sqrt_weighted_sum_lower hx₁ hy₁ ha hb hab
  have he₀ : a*(1+2*x)+b*(1+2*y) = 1+2*(a*x+b*y) := by nlinarith only [hab]
  have he₁ : a*((3-2*x)*(R₀^2-1))+b*((3-2*y)*(R₀^2-1)) =
      (3-2*(a*x+b*y))*(R₀^2-1) := by nlinarith only [hab]
  rw [he₀] at hS
  rw [he₁] at hT
  let X₀ := Real.sqrt (1+2*x)+Real.sqrt ((3-2*x)*(R₀^2-1))
  let Y₀ := Real.sqrt (1+2*y)+Real.sqrt ((3-2*y)*(R₀^2-1))
  let Z₀ := Real.sqrt (1+2*(a*x+b*y))+Real.sqrt ((3-2*(a*x+b*y))*(R₀^2-1))
  have hZ : a*X₀+b*Y₀ ≤ Z₀ := by
    convert add_le_add hS hT using 1 <;> simp only [X₀,Y₀,Z₀] <;> ring
  let K := 2*Real.pi*R₀^2
  rw [short_distortion_disk_area_formula hz,short_distortion_disk_area_formula hx.1,
    short_distortion_disk_area_formula hy.1]
  change K*(1-Z₀/(2*R₀)) ≤ a*(K*(1-X₀/(2*R₀)))+b*(K*(1-Y₀/(2*R₀)))
  calc
    _ ≤ K*(1-(a*X₀+b*Y₀)/(2*R₀)) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left
        (div_le_div_of_nonneg_right hZ (by norm_num)) 1)
        (by unfold K; exact mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (sq_nonneg _))
    _ = K*((a+b)-(a*X₀+b*Y₀)/(2*R₀)) := by rw [hab]
    _ = _ := by ring

theorem short_distortion_disk_sum_ge_average {ι : Type*} (s : Finset ι) (hne : s.Nonempty)
    (w : ι → ℝ) (hw : ∀ i ∈ s, w i ∈ Icc (0:ℝ) (1/6)) :
    (s.card:ℝ)*shortDistortionDiskArea ((∑ i ∈ s, w i)/s.card) ≤
      ∑ i ∈ s, shortDistortionDiskArea (w i) := by
  let n : ℝ := s.card
  have hn : 0 < n := by
    have h0 := Finset.card_pos.mpr hne
    simp only [n]
    exact_mod_cast h0
  have hOne : (∑ _i ∈ s, (1:ℝ)/n) = 1 := by
    rw [Finset.sum_const,nsmul_eq_mul,mul_one_div]
    exact div_self hn.ne'
  have H := short_distortion_disk_area_convex.map_sum_le
    (t:=s) (w:=fun _ => (1:ℝ)/n) (p:=w)
    (fun _ _ => div_nonneg (by norm_num) hn.le) hOne hw
  have hSum (f : ι → ℝ) :
      (∑ i ∈ s, (1:ℝ)/n*f i) = (∑ i ∈ s, f i)/n := by
    rw [←Finset.mul_sum]
    ring
  simp only [smul_eq_mul,hSum] at H
  simpa only [n,mul_comm] using (le_div_iff₀ hn).mp H

theorem short_distortion_disk_sum_ge_at_upper {ι : Type*} (s : Finset ι) (hne : s.Nonempty)
    (w : ι → ℝ) (hw : ∀ i ∈ s, w i ∈ Icc (0:ℝ) (1/6))
    (u : ℝ) (hu : u ∈ Icc (0:ℝ) (1/6)) (hsum : (∑ i ∈ s, w i) ≤ (s.card:ℝ)*u) :
    (s.card:ℝ)*shortDistortionDiskArea u ≤ ∑ i ∈ s, shortDistortionDiskArea (w i) := by
  let n : ℝ := s.card
  have hn : 0 < n := by
    have h0 := Finset.card_pos.mpr hne
    simp only [n]
    exact_mod_cast h0
  have hAvg : (∑ i ∈ s, w i)/n ≤ u :=
    (div_le_iff₀ hn).mpr (by simpa only [n,mul_comm] using hsum)
  have hDom : (∑ i ∈ s, w i)/n ∈ Icc (0:ℝ) (1/6) :=
    ⟨div_nonneg (Finset.sum_nonneg (fun i hi => (hw i hi).1)) hn.le,hAvg.trans hu.2⟩
  exact (mul_le_mul_of_nonneg_left (short_distortion_disk_area_antitone hDom hu hAvg) hn.le).trans
    (short_distortion_disk_sum_ge_average s hne w hw)

theorem short_distortion_disk_area_rational_lower {w s t lower : ℝ}
    (hw : 0 ≤ w) (hs : 0 ≤ s) (ht : 0 ≤ t) (hsq : 1+2*w ≤ s^2)
    (htq : (3-2*w)*(R₀^2-1) ≤ t^2)
    (hMargin : 0 ≤ 1-(s+t)/(2*R₀))
    (hLower : lower ≤ 2*πl*R₀^2*(1-(s+t)/(2*R₀))) :
    lower ≤ shortDistortionDiskArea w := by
  rw [short_distortion_disk_area_formula hw]
  have tS := Real.sqrt_le_iff.mpr ⟨hs,hsq⟩
  have tT := Real.sqrt_le_iff.mpr ⟨ht,htq⟩
  have hSt := div_le_div_of_nonneg_right (add_le_add tS tT) (show 0 ≤ 2*R₀ by norm_num)
  have hPi : 2*πl*R₀^2 ≤ 2*Real.pi*R₀^2 := by linarith only [Real.pi_gt_d20]
  exact hLower.trans ((mul_le_mul_of_nonneg_right hPi hMargin).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hSt 1)
      (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (sq_nonneg _))))

#print axioms short_distortion_disk_area_convex
#print axioms short_distortion_disk_sum_ge_average
#print axioms short_distortion_disk_sum_ge_at_upper
#print axioms short_distortion_disk_area_rational_lower

end
end Erdos1084.PaperBUniform
