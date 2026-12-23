import Chain3D.PaperBCapIntegration
import Chain3D.PaperBPhysicalArea
import Chain3D.PaperBGeometry

/-!
# Actual finite noncontact-disk debit

The sphere, contacts, noncontacts and original packing are constructed here.
No disk-disjointness, occlusion, favorable-area or local-price certificate
is supplied as a hypothesis of the final measure inequality.
-/
namespace Erdos1084.Chain3D.PaperB

open Set MeasureTheory Classical
open scoped ENNReal RealInnerProductSpace

noncomputable def nearNoncontacts (X : Finset Pt) (x : Pt) : Finset Pt :=
  X.filter (fun z => 1 < ‖z-x‖ ∧ ‖z-x‖ ≤ 7/6)

def contactFreeUnitDirections (X : Finset Pt) (x : Pt) : Set UnitDirections :=
  {w | ∀ y ∈ contactNeighbors X x, (158731/100000 : ℝ)*⟪(w : Pt),y-x⟫ ≤ 1}

noncomputable def actualNearDisk (x z : Pt) : Set UnitDirections :=
  physicalDiskDirections (rayPoint (z-x)) ‖z-x‖

theorem rayPoint_norm_one (p : Pt) (hp : 0 < ‖p‖) : ‖rayPoint p‖ = 1 := by
  rw [rayPoint,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hp,inv_mul_cancel₀ hp.ne']

theorem rayPoint_reconstruct (p : Pt) (hp : 0 < ‖p‖) : ‖p‖ • rayPoint p = p := by
  rw [rayPoint,smul_smul,mul_inv_cancel₀ hp.ne',one_smul]

theorem contactFreeUnitDirections_isClosed (X : Finset Pt) (x : Pt) :
    IsClosed (contactFreeUnitDirections X x) := by
  have he : contactFreeUnitDirections X x = ⋂ y ∈ contactNeighbors X x,
      {w : UnitDirections | (158731/100000 : ℝ)*⟪(w : Pt),y-x⟫ ≤ 1} := by
    ext w; simp [contactFreeUnitDirections]
  rw [he]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const

theorem actualNearDisk_subset_contactFree (X : Finset Pt) (hX : UnitSeparated X)
    (x z : Pt) (hz : z ∈ nearNoncontacts X x) :
    actualNearDisk x z ⊆ contactFreeUnitDirections X x := by
  obtain ⟨hzX,hs,hs7⟩ := Finset.mem_filter.mp hz
  have hs0 : 0 < ‖z-x‖ := by linarith
  have hu := rayPoint_norm_one (z-x) hs0
  have he := rayPoint_reconstruct (z-x) hs0
  intro w hw y hy
  obtain ⟨hyX,hdy⟩ := Finset.mem_filter.mp hy
  have hv : ‖y-x‖ = 1 := by simpa only [dist_eq_norm,norm_sub_rev] using hdy
  have hzy : z ≠ y := by intro h; rw [h,hv] at hs; norm_num at hs
  have hsep : 1 ≤ dist (‖z-x‖ • rayPoint (z-x)) (y-x) := by
    rw [he,dist_sub_right]
    exact hX z hzX y hyX hzy
  have hnw : ‖(w : Pt)‖ = 1 := by
    simpa only [Metric.mem_sphere,dist_zero_right] using w.property
  have H := physical_disk_avoids_separated_contact (rayPoint (z-x)) (y-x) w
    hu hv hnw ‖z-x‖ hs.le hs7 hsep hw
  change (158731/100000 : ℝ)*⟪(w : Pt),y-x⟫ ≤ 1
  linarith

theorem actualNearDisk_disjoint_outside (X : Finset Pt) (x z : Pt)
    (hz : z ∈ nearNoncontacts X x) :
    Disjoint (outsideUnitDirections (twicePacking X) ((2 : ℝ) • x) (158731/100000))
      (actualNearDisk x z) := by
  obtain ⟨hzX,hs,hs7⟩ := Finset.mem_filter.mp hz
  have hs0 : 0 < ‖z-x‖ := by linarith
  apply Set.disjoint_left.mpr
  intro w hw hd
  have hnw : ‖(w : Pt)‖ = 1 := by
    simpa only [Metric.mem_sphere,dist_zero_right] using w.property
  have hcov := physical_disk_strictly_covered (rayPoint (z-x)) w
    (rayPoint_norm_one (z-x) hs0) hnw ‖z-x‖ hs.le hs7 hd
  have he : (2 : ℝ) • x+(158731/100000 : ℝ) • (w : Pt)-(2 : ℝ) • z =
      (158731/100000 : ℝ) • (w : Pt)-(2*‖z-x‖) • rayPoint (z-x) := by
    rw [mul_smul,rayPoint_reconstruct (z-x) hs0]
    module
  have hout := hw _ (Finset.mem_image.mpr ⟨z,hzX,rfl⟩)
  rw [dist_eq_norm,he] at hout
  exact not_lt_of_ge hout hcov

theorem actualNearDisk_pairwiseDisjoint (X : Finset Pt) (hX : UnitSeparated X) (x : Pt) :
    Set.PairwiseDisjoint (↑(nearNoncontacts X x)) (actualNearDisk x) := by
  intro z hz t ht hzt
  obtain ⟨hzX,hs,hs7⟩ := Finset.mem_filter.mp hz
  obtain ⟨htX,hts,ht7⟩ := Finset.mem_filter.mp ht
  have hs0 : 0 < ‖z-x‖ := by linarith
  have ht0 : 0 < ‖t-x‖ := by linarith
  apply physicalDiskDirections_disjoint _ _ (rayPoint_norm_one _ hs0) (rayPoint_norm_one _ ht0)
    _ _ hs.le hs7 hts.le ht7
  rw [rayPoint_reconstruct _ hs0,rayPoint_reconstruct _ ht0,dist_sub_right]
  exact hX z hzX t htX hzt

theorem actualNearDisk_area (X : Finset Pt) (x z : Pt) (hz : z ∈ nearNoncontacts X x) :
    solidAngle.real (actualNearDisk x z) = 2*Real.pi*(1-physicalDiskCos ‖z-x‖) := by
  obtain ⟨_hzX,hs,hs7⟩ := Finset.mem_filter.mp hz
  exact physicalDiskDirections_area _ (rayPoint_norm_one _ (by linarith)) _ hs.le hs7

theorem actual_noncontact_disk_debit (X : Finset Pt) (hX : UnitSeparated X) (x : Pt) :
    solidAngle.real (outsideUnitDirections (twicePacking X) ((2 : ℝ) • x) (158731/100000))+
      ∑ z ∈ nearNoncontacts X x, 2*Real.pi*(1-physicalDiskCos ‖z-x‖) ≤
        solidAngle.real (contactFreeUnitDirections X x) := by
  let A := outsideUnitDirections (twicePacking X) ((2 : ℝ) • x) (158731/100000)
  let S := ⋃ z ∈ nearNoncontacts X x, actualNearDisk x z
  have hmS : MeasurableSet S := by
    apply MeasurableSet.biUnion (nearNoncontacts X x).countable_toSet
    intro z hz
    exact (physicalDiskDirections_isClosed _ _).measurableSet
  have hd : Disjoint A S := by
    apply Set.disjoint_left.mpr
    intro w hwA hwS
    obtain ⟨z,hz,hwz⟩ := mem_iUnion₂.mp hwS
    exact Set.disjoint_left.mp (actualNearDisk_disjoint_outside X x z hz) hwA hwz
  have hsub : A ∪ S ⊆ contactFreeUnitDirections X x := by
    intro w hw
    rcases hw with hw|hw
    · have ho : (w : Pt) ∈ outsideDirections (twicePacking X) ((2 : ℝ) • x)
          (158731/100000) := by
        rw [← outsideUnitDirections_image]
        exact ⟨w,hw,rfl⟩
      exact (outsideDirections_contact_cap_bound X x w (158731/100000) (by norm_num) ho).2
    · obtain ⟨z,hz,hwz⟩ := mem_iUnion₂.mp hw
      exact actualNearDisk_subset_contactFree X hX x z hz hwz
  have H := measureReal_mono (μ := solidAngle) hsub
  rw [measureReal_union hd hmS (measure_ne_top _ _) (measure_ne_top _ _)] at H
  have hs : solidAngle.real S = ∑ z ∈ nearNoncontacts X x,
      2*Real.pi*(1-physicalDiskCos ‖z-x‖) := by
    rw [measureReal_biUnion_finset (actualNearDisk_pairwiseDisjoint X hX x)
      (fun _ _ => (physicalDiskDirections_isClosed _ _).measurableSet)
      (fun _ _ => measure_ne_top _ _)]
    exact Finset.sum_congr rfl (fun z hz => actualNearDisk_area X x z hz)
  rwa [hs] at H

/-- The debit uses every original near pair at both genuine supporting spheres.
This is the ordered-endpoint ledger; an unordered pair has two terms. -/
theorem actual_global_noncontact_disk_debit (X : Finset Pt) (hX : UnitSeparated X) :
    (∑ x ∈ X, (158731/100000 : ℝ)^2*
      solidAngle.real (outsideUnitDirections (twicePacking X) ((2 : ℝ) • x) (158731/100000)))+
    (∑ x ∈ X, ∑ z ∈ nearNoncontacts X x,
      (158731/100000 : ℝ)^2*(2*Real.pi*(1-physicalDiskCos ‖z-x‖))) ≤
    ∑ x ∈ X, (158731/100000 : ℝ)^2*solidAngle.real (contactFreeUnitDirections X x) := by
  have H := Finset.sum_le_sum (s := X) (fun x _ =>
    mul_le_mul_of_nonneg_left (actual_noncontact_disk_debit X hX x)
      (sq_nonneg (158731/100000 : ℝ)))
  simpa only [mul_add,Finset.mul_sum,Finset.sum_add_distrib] using H

theorem contactFree_degree_twelve_area_zero (hpub : PublishedHalesWeightedBound)
    (X : Finset Pt) (hX : UnitSeparated X) (x : Pt) (hd : contactDeg X x = 12) :
    solidAngle.real (contactFreeUnitDirections X x) = 0 := by
  have he : contactFreeUnitDirections X x = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro w hw
    have hnw : ‖(w : Pt)‖ = 1 := by
      simpa only [Metric.mem_sphere,dist_zero_right] using w.property
    obtain ⟨y,hy,hi⟩ := full_original_contact_strict_cap_cover hpub X hX x hd w hnw
    linarith [hw y hy]
  rw [he,measureReal_empty]

/-- Actual volume and actual noncontact occlusion meet in the same physical
account. Only the independent classical Brunn--Minkowski input is supplied;
there is no local exposure price or P* hypothesis. -/
theorem volume_contact_disk_comparison (hBM : CompactBrunnMinkowski3)
    (X : Finset Pt) (hX : UnitSeparated X) (hne : X.Nonempty) (v c : ℝ)
    (hv : 0 ≤ v) (hc : 0 ≤ c)
    (hv3 : v^3 = volume.real (ballUnion (twicePacking X) (158731/100000)))
    (hc3 : c^3 = 4*Real.pi/3) :
    3*v^2*c+(∑ x ∈ X, ∑ z ∈ nearNoncontacts X x,
      (158731/100000 : ℝ)^2*(2*Real.pi*(1-physicalDiskCos ‖z-x‖))) ≤
    ∑ x ∈ X, (158731/100000 : ℝ)^2*solidAngle.real (contactFreeUnitDirections X x) := by
  have hne2 : (twicePacking X).Nonempty := Finset.Nonempty.image hne _
  have H := ballUnion_exposure_lower_of_compactBM hBM (twicePacking X) hne2
    (158731/100000) v c (by norm_num) hv hc hv3 hc3
  have hs : (∑ z ∈ twicePacking X,
      solidAngle.real (outsideUnitDirections (twicePacking X) z (158731/100000))) =
      ∑ x ∈ X, solidAngle.real
        (outsideUnitDirections (twicePacking X) ((2 : ℝ) • x) (158731/100000)) := by
    unfold twicePacking
    rw [Finset.sum_image]
    intro a _ b _ he
    exact twicePacking_injective he
  rw [hs,Finset.mul_sum] at H
  have hd := actual_global_noncontact_disk_debit X hX
  linarith

#print axioms actual_noncontact_disk_debit
#print axioms actual_global_noncontact_disk_debit
#print axioms volume_contact_disk_comparison
end Erdos1084.Chain3D.PaperB
