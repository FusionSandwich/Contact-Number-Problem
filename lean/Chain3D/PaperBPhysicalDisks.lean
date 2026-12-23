import Chain3D.PaperBCapConeCore
import PaperBCompletion.PairAxisIsometry

/-!
# Actual noncontact disks: algebraic geometry before area integration

The disks belong to the actual noncontact particles. The theorems prove
contact-cap avoidance, strict coverage by their own particle, and disjointness
at a common endpoint. They do not assume an exposed-area saving or its value.
The cap area integral and global wheel allocation are separate obligations.
-/
namespace Erdos1084.Chain3D.PaperB

open scoped RealInnerProductSpace

noncomputable def physicalDiskCos (s : ℝ) : ℝ :=
  (s+Real.sqrt ((4-s^2)*((158731/100000 : ℝ)^2-1)))/(2*(158731/100000))

theorem physicalDiskCos_bounds (s : ℝ) (hs : 1 ≤ s) (hs7 : s ≤ 7/6) :
    47/50 < physicalDiskCos s ∧ physicalDiskCos s ≤ 1 ∧
      s/(158731/100000) < physicalDiskCos s := by
  let r : ℝ := 158731/100000
  let z := Real.sqrt ((4-s^2)*(r^2-1))
  have hs2 : s^2 ≤ (7/6 : ℝ)^2 := by nlinarith
  have hrad : 4 ≤ (4-s^2)*(r^2-1) := by dsimp [r]; nlinarith
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hz2 : z^2 = (4-s^2)*(r^2-1) := Real.sq_sqrt (by linarith)
  have hz : 2 ≤ z := by nlinarith
  have hupper : z ≤ 2*r-s := by
    have hp : 0 < 2*r-s := by dsimp [r]; linarith
    nlinarith [sq_nonneg (r*s-2)]
  have hzs : s < z := by dsimp [r] at hz2; nlinarith
  change 47/50 < (s+z)/(2*r) ∧ (s+z)/(2*r) ≤ 1 ∧ s/r < (s+z)/(2*r)
  have hr : 0 < r := by norm_num [r]
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    dsimp [r]
    linarith
  constructor
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · rw [div_lt_div_iff₀ hr (by positivity)]
    nlinarith

theorem physicalDiskCos_gram_identity (s : ℝ) (hs : 1 ≤ s) (hs7 : s ≤ 7/6) :
    1+2*(physicalDiskCos s)*(s/2)*(100000/158731)-
      (physicalDiskCos s)^2-(s/2)^2-(100000/158731)^2 = 0 := by
  have hs2 : s^2 ≤ (7/6 : ℝ)^2 := by nlinarith
  have hr : 0 ≤ (4-s^2)*((158731/100000 : ℝ)^2-1) :=
    mul_nonneg (by linarith) (by norm_num)
  have hz := Real.sq_sqrt hr
  unfold physicalDiskCos
  norm_num at hz ⊢
  nlinarith

theorem three_unit_gram_nonneg (u v w : Pt) (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    0 ≤ 1+2*⟪w,u⟫*⟪u,v⟫*⟪w,v⟫-⟪w,u⟫^2-⟪u,v⟫^2-⟪w,v⟫^2 := by
  have h := real_inner_mul_inner_self_le (u-⟪w,u⟫ • w) (v-⟪w,v⟫ • w)
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,sq_abs,
    hu,hv,hw,one_pow,mul_one] at h
  have huw : ⟪u,w⟫ = ⟪w,u⟫ := real_inner_comm w u
  have hvw : ⟪v,w⟫ = ⟪w,v⟫ := real_inner_comm w v
  simp only [huw,hvw] at h
  nlinarith

/-- A Gram-determinant comparison on actual unit vectors. -/
theorem unit_cap_avoidance_of_gram (u v w : Pt) (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (q S C : ℝ)
    (hq : 0 ≤ q) (hS : 0 ≤ S) (hSC : S < C)
    (hqC : S < q*C) (hSCq : S*C < q)
    (hbase : 1+2*q*S*C-q^2-S^2-C^2 = 0)
    (huv : ⟪u,v⟫ ≤ S) (hwu : q ≤ ⟪w,u⟫) : ⟪w,v⟫ ≤ C := by
  let a := ⟪w,u⟫
  let b := ⟪u,v⟫
  let c := ⟪w,v⟫
  have ha : a ≤ 1 := by simpa [a,hw,hu] using real_inner_le_norm w u
  have hqa : q ≤ a := hwu
  have hbs : b ≤ S := huv
  have hg := three_unit_gram_nonneg u v w hu hv hw
  change 0 ≤ 1+2*a*b*c-a^2-b^2-c^2 at hg
  by_contra hf
  have hc : C < c := lt_of_not_ge hf
  have ha0 : 0 ≤ a := hq.trans hqa
  have hC0 : 0 < C := lt_of_le_of_lt hS hSC
  have hac : q*C ≤ a*c := mul_le_mul hqa hc.le hC0.le ha0
  have hf1 : 0 ≤ (S-b)*(2*a*c-S-b) := mul_nonneg (sub_nonneg.mpr hbs) (by linarith)
  have haS : a*S ≤ S := by nlinarith
  have hf2 : 0 < (c-C)*(c+C-2*a*S) := mul_pos (sub_pos.mpr hc) (by linarith)
  have hf3 : 0 ≤ (a-q)*(a+q-2*S*C) := mul_nonneg (sub_nonneg.mpr hqa) (by linarith)
  nlinarith

theorem physical_disk_avoids_contact_cap (u v w : Pt) (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (s : ℝ) (hs : 1 ≤ s) (hs7 : s ≤ 7/6)
    (huv : ⟪u,v⟫ ≤ s/2) (hwu : physicalDiskCos s ≤ ⟪w,u⟫) :
    ⟪w,v⟫ ≤ 100000/158731 := by
  have hb := physicalDiskCos_bounds s hs hs7
  apply unit_cap_avoidance_of_gram u v w hu hv hw (physicalDiskCos s) (s/2)
    (100000/158731) (by linarith [hb.1]) (by linarith) (by linarith)
    (by nlinarith [hb.1]) (by nlinarith [hb.1])
    (physicalDiskCos_gram_identity s hs hs7) huv hwu

theorem physical_disk_strictly_covered (u w : Pt) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (s : ℝ) (hs : 1 ≤ s) (hs7 : s ≤ 7/6)
    (hwu : physicalDiskCos s ≤ ⟪w,u⟫) :
    ‖(158731/100000 : ℝ) • w-(2*s) • u‖ < 158731/100000 := by
  have hb := (physicalDiskCos_bounds s hs hs7).2.2
  have hn := norm_sub_sq_real ((158731/100000 : ℝ) • w) ((2*s) • u)
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num :
    (0 : ℝ) ≤ 158731/100000),abs_of_nonneg (by linarith : 0 ≤ 2*s),hu,hw,
    mul_one,real_inner_smul_left,real_inner_smul_right] at hn
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 158731/100000)] at hb
  have he : 0 < s*((158731/100000)*⟪w,u⟫-s) := mul_pos (by linarith) (by nlinarith)
  nlinarith [norm_nonneg ((158731/100000 : ℝ) • w-(2*s) • u)]

theorem near_noncontact_direction_inner_le (u v : Pt) (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (s t : ℝ) (hs : 1 ≤ s) (hs7 : s ≤ 7/6)
    (ht : 1 ≤ t) (ht7 : t ≤ 7/6) (hsep : 1 ≤ dist (s • u) (t • v)) :
    ⟪u,v⟫ ≤ 31/49 := by
  have hn := norm_sub_sq_real (s • u) (t • v)
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ s),
    abs_of_nonneg (by linarith : 0 ≤ t),hu,hv,mul_one,
    real_inner_smul_left,real_inner_smul_right] at hn
  rw [dist_eq_norm] at hsep
  have hp : 0 ≤ (7/6-s)*(7/6-t) := mul_nonneg (by linarith) (by linarith)
  have hp1 : 0 ≤ (7/6-s)*(s-1) := mul_nonneg (by linarith) (by linarith)
  have hp2 : 0 ≤ (7/6-t)*(t-1) := mul_nonneg (by linarith) (by linarith)
  have hpoly : 0 ≤ 62*s*t-49*s^2-49*t^2+49 := by nlinarith
  have hst : 0 < s*t := mul_pos (by linarith) (by linarith)
  nlinarith

theorem physical_disks_disjoint_directions (u v w : Pt) (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (s t : ℝ)
    (hs : 1 ≤ s) (hs7 : s ≤ 7/6) (ht : 1 ≤ t) (ht7 : t ≤ 7/6)
    (huv : ⟪u,v⟫ ≤ 31/49)
    (hwu : physicalDiskCos s ≤ ⟪w,u⟫)
    (hwv : physicalDiskCos t ≤ ⟪w,v⟫) : False := by
  have hb1 := (physicalDiskCos_bounds s hs hs7).1
  have hb2 := (physicalDiskCos_bounds t ht ht7).1
  have h := real_inner_mul_inner_self_le w (u+v)
  simp only [inner_add_right,inner_add_left,real_inner_self_eq_norm_sq,hu,hv,hw,
    one_pow] at h
  have hvu : ⟪v,u⟫ ≤ 31/49 := (real_inner_comm u v).trans_le huv
  nlinarith [hvu]

theorem physical_disk_avoids_separated_contact (u v w : Pt) (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (s : ℝ) (hs : 1 ≤ s) (hs7 : s ≤ 7/6)
    (hsep : 1 ≤ dist (s • u) v) (hwu : physicalDiskCos s ≤ ⟪w,u⟫) :
    ⟪w,v⟫ ≤ 100000/158731 := by
  have hn := norm_sub_sq_real (s • u) v
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ s),
    hu,hv,mul_one,real_inner_smul_left] at hn
  rw [dist_eq_norm] at hsep
  have hp : 0 < s := by linarith
  have hvv : ⟪u,v⟫ ≤ s/2 := by nlinarith
  exact physical_disk_avoids_contact_cap u v w hu hv hw s hs hs7 hvv hwu

def physicalDiskDirections (u : Pt) (s : ℝ) : Set UnitDirections :=
  {w | physicalDiskCos s ≤ ⟪(w : Pt),u⟫}

theorem physicalDiskDirections_isClosed (u : Pt) (s : ℝ) :
    IsClosed (physicalDiskDirections u s) :=
  isClosed_le continuous_const (continuous_subtype_val.inner continuous_const)

theorem physicalDiskDirections_disjoint (u v : Pt) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (s t : ℝ) (hs : 1 ≤ s) (hs7 : s ≤ 7/6) (ht : 1 ≤ t) (ht7 : t ≤ 7/6)
    (hsep : 1 ≤ dist (s • u) (t • v)) :
    Disjoint (physicalDiskDirections u s) (physicalDiskDirections v t) := by
  apply Set.disjoint_left.mpr
  intro w hwu hwv
  have hw : ‖(w : Pt)‖ = 1 := by
    simpa only [Metric.mem_sphere,dist_zero_right] using w.property
  exact physical_disks_disjoint_directions u v w hu hv hw s t hs hs7 ht ht7
    (near_noncontact_direction_inner_le u v hu hv s t hs hs7 ht ht7 hsep) hwu hwv

#print axioms physical_disk_avoids_contact_cap
#print axioms physical_disk_strictly_covered
#print axioms physicalDiskDirections_disjoint
end Erdos1084.Chain3D.PaperB
