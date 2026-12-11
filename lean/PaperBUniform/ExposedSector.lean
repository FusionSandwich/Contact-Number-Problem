import PaperBUniform.VolumeFloors

/-! The actual exposed radial sector at a site in the same doubled union. -/

namespace Erdos1084.PaperBUniform

open Classical BigOperators MeasureTheory Chain3D Chain3D.PaperB
open scoped ENNReal RealInnerProductSpace

noncomputable section

abbrev sectorInnerRadius : ℝ := 1259 / 1000

def coreExposedSector (Y : Finset Pt) (y : Pt) : Set Pt :=
  (fun p : Pt => (2 : ℝ) • y + p) ''
    annularSector (outsideUnitDirections (twicePacking Y) ((2 : ℝ) • y) uniformRadius)
      sectorInnerRadius uniformRadius

theorem coreExposedSector_subset_cell (Y : Finset Pt) (y : Pt) :
    coreExposedSector Y y ⊆ coreClippedCell Y y := by
  intro p hp
  rcases hp with ⟨_, ⟨u, hu, t, ht, htr, rfl⟩, rfl⟩
  have htn : 0 ≤ t := le_of_lt (lt_trans (by norm_num : 0 < sectorInnerRadius) ht)
  have hout := Set.mem_image_of_mem Subtype.val hu
  rw [outsideUnitDirections_image] at hout
  obtain ⟨hnorm, hrad⟩ := (outsideDirections_radial_iff _ _ _ _ (by norm_num)).mp hout
  refine ⟨(radial_voronoi_iff _ _ _ _).mpr ?_, ?_⟩
  · intro z hz
    rcases le_total 0 ⟪(u : Pt), z - (2 : ℝ) • y⟫ with hi | hi
    · exact (mul_le_mul_of_nonneg_right (by linarith : 2 * t ≤ 2 * uniformRadius) hi).trans
        (hrad z hz)
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hi).trans (sq_nonneg _)
  · rw [Metric.mem_closedBall, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg htn,
      hnorm, mul_one]
    exact htr

theorem coreExposedSector_volume (Y : Finset Pt) (y : Pt) :
    volume.real (coreExposedSector Y y) = sector * coreSiteArea Y y := by
  have hcoef : 0 ≤ (uniformRadius ^ 3 - sectorInnerRadius ^ 3) / 3 := by norm_num
  unfold coreExposedSector coreSiteArea Measure.real
  rw [Set.image_add_left, measure_preimage_add,
    annularSector_volume _ (outsideUnitDirections_isClosed _ _ _).measurableSet _ _
      (by norm_num) (by norm_num), ENNReal.toReal_mul, ENNReal.toReal_ofReal hcoef]
  unfold sector
  ring

/-- A disjoint truncation with the published volume floor yields exactly the
local volume floor after restoring the exposed sector. -/
theorem core_volume_floor_of_disjoint_truncation (Y : Finset Pt) (y : Pt)
    (T : Set Pt) (hT : MeasurableSet T) (hsub : T ⊆ coreClippedCell Y y)
    (hvol : dodecVol ≤ volume.real T) (hdis : Disjoint T (coreExposedSector Y y)) :
    dodecVol + sector * coreSiteArea Y y ≤ volume.real (coreClippedCell Y y) := by
  have hcfin : volume (coreClippedCell Y y) ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_closedBall _ _).measure_lt_top.ne
      (measure_mono Set.inter_subset_right)
  have hs := coreExposedSector_subset_cell Y y
  have hTfin := ne_top_of_le_ne_top hcfin (measure_mono hsub)
  have hsfin := ne_top_of_le_ne_top hcfin (measure_mono hs)
  have hunion : volume.real (coreExposedSector Y y ∪ T) ≤ volume.real (coreClippedCell Y y) :=
    ENNReal.toReal_mono hcfin (measure_mono (Set.union_subset hs hsub))
  rw [measureReal_union hdis.symm hT hsfin hTfin, coreExposedSector_volume] at hunion
  linarith

#print axioms coreExposedSector_subset_cell
#print axioms coreExposedSector_volume
#print axioms core_volume_floor_of_disjoint_truncation

end
end Erdos1084.PaperBUniform
