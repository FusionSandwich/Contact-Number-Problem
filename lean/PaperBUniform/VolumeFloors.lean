import PaperBUniform.ProtectedVolume

/-!
The two global volume estimates follow by adding clipped Voronoi cells of
the actual six-core. The only outstanding local volume input is the
truncated dodecahedral volume plus the exposed sector.
-/

namespace Erdos1084.PaperBUniform

open Classical BigOperators MeasureTheory Chain3D Chain3D.PaperB PaperBSplitWheel
open scoped ENNReal

noncomputable section

abbrev uniformRadius : ℝ := 158731 / 100000

def coreClippedCell (Y : Finset Pt) (y : Pt) : Set Pt :=
  clippedVoronoiCell (twicePacking Y) ((2 : ℝ) • y) uniformRadius

def coreSiteArea (Y : Finset Pt) (y : Pt) : ℝ :=
  uniformRadius ^ 2 * solidAngle.real (outsideUnitDirections (twicePacking Y)
    ((2 : ℝ) • y) uniformRadius)

/-- The paper-specific local floor for an unprotected cell. -/
def DodecahedralSectorBound : Prop :=
  ∀ Y : Finset Pt, UnitSeparated Y → ∀ y ∈ Y \ originalProtected Y,
    dodecVol + sector * coreSiteArea Y y ≤ volume.real (coreClippedCell Y y)

theorem uniform_sum_clipped_cells (Y : Finset Pt) :
    volume.real (retainedBallUnion Y) = ∑ y ∈ Y, volume.real (coreClippedCell Y y) := by
  classical
  rw [← uniform_ballUnion_eq, Measure.real, ballUnion_volume_eq_sum_clipped_cells]
  rw [ENNReal.toReal_sum]
  · unfold twicePacking coreClippedCell
    exact Finset.sum_image (fun _ _ _ _ he => twicePacking_injective he)
  · intro x _
    refine ne_top_of_le_ne_top ?_ (measure_mono Set.inter_subset_right)
    exact (isCompact_closedBall _ _).measure_lt_top.ne

private theorem dodecahedral_le_native : dodecVol ≤ cellVol := by
  have hs : (2.236 : ℝ) ≤ Real.sqrt 5 := Real.le_sqrt_of_sq_le (by norm_num)
  have hc : (1.4 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hd : dodecVol < (5.6 : ℝ) := by
    unfold dodecVol
    apply (Real.sqrt_lt' (by norm_num)).mpr
    linarith
  unfold cellVol
  linarith

/-- Summing over both sorts of cells yields both floors on the same union. -/
theorem uniform_volume_floors_of_dodecahedral_sector
    (hclass : PublishedNativeShellClassification) (hH : PublishedHalesWeightedBound)
    (hD : DodecahedralSectorBound) : UniformVolumeFloors := by
  classical
  intro Y hY h6
  let C := originalProtected Y
  have hC : C ⊆ Y := Finset.filter_subset _ _
  have hsite : ∀ y ∈ Y, (if y ∈ C then cellVol else dodecVol) ≤
      volume.real (coreClippedCell Y y) - sector * coreSiteArea Y y := by
    intro y hy
    by_cases hc : y ∈ C
    · have hvol := uniform_protected_cell_volume hclass hH Y hY y hc
      have hzero : coreSiteArea Y y = 0 := by
        unfold coreSiteArea
        rw [uniform_protected_outside_empty hclass hH Y hY y hc, measureReal_empty, mul_zero]
      rw [if_pos hc, hzero, mul_zero, sub_zero]
      exact hvol.ge
    · rw [if_neg hc]
      have h := hD Y hY y (Finset.mem_sdiff.mpr ⟨hy, hc⟩)
      linarith
  have htotal := Finset.sum_le_sum hsite
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← uniform_sum_clipped_cells] at htotal
  change (∑ y ∈ Y, if y ∈ C then cellVol else dodecVol) ≤
    volume.real (retainedBallUnion Y) - sector * actualOutsideArea Y at htotal
  have hbaseline : dodecVol * (Y.card : ℝ) ≤
      ∑ y ∈ Y, if y ∈ C then cellVol else dodecVol := by
    calc
      _ = ∑ _y ∈ Y, dodecVol := by simp; ring
      _ ≤ _ := Finset.sum_le_sum fun y _ => by
        split_ifs
        · exact dodecahedral_le_native
        · rfl
  have hmix : (∑ y ∈ Y, if y ∈ C then cellVol else dodecVol) =
      cellVol * (Y.card : ℝ) - (cellVol - dodecVol) * ((Y \ C).card : ℝ) := by
    rw [← Finset.sum_sdiff hC]
    have hbad : (∑ y ∈ Y \ C, if y ∈ C then cellVol else dodecVol) =
        ∑ _y ∈ Y \ C, dodecVol := by
      exact Finset.sum_congr rfl fun y hy => if_neg (Finset.mem_sdiff.mp hy).2
    have hgood : (∑ y ∈ C, if y ∈ C then cellVol else dodecVol) = ∑ _y ∈ C, cellVol := by
      exact Finset.sum_congr rfl fun y hy => if_pos hy
    rw [hbad, hgood]
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hcount : ((Y \ C).card : ℝ) + (C.card : ℝ) = Y.card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hC
    rw [← hcount]
    ring
  have hcount := uniform_unprotected_count Y h6 (uniform_degree_cap hH Y hY)
  have hfactor : 0 ≤ cellVol - dodecVol := sub_nonneg.mpr dodecahedral_le_native
  refine ⟨hbaseline.trans htotal, ?_⟩
  rw [hmix] at htotal
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hcount hfactor) _).trans htotal

/-- The same strict all-cardinality guarantee now follows from the named
published inputs and the two remaining local geometric estimates. -/
theorem all_cardinality_from_local_geometry (hH : PublishedHalesWeightedBound)
    (hclass : PublishedNativeShellClassification) (hBM : CompactBrunnMinkowski3)
    (hlocal : UniformPaidLocalPrices) (hD : DodecahedralSectorBound)
    (X : Finset Pt) (hX : UnitSeparated X) (hne : X.Nonempty) :
    splitCoefficient * sizePower X.card < deficit X :=
  all_cardinality_from_area_and_volume hH hBM (uniform_area_prices_of_paid_local hlocal)
    (uniform_volume_floors_of_dodecahedral_sector hclass hH hD) X hX hne

theorem all_cardinality_weak_from_local_geometry (hH : PublishedHalesWeightedBound)
    (hclass : PublishedNativeShellClassification) (hBM : CompactBrunnMinkowski3)
    (hlocal : UniformPaidLocalPrices) (hD : DodecahedralSectorBound)
    (X : Finset Pt) (hX : UnitSeparated X) :
    splitCoefficient * sizePower X.card ≤ deficit X :=
  all_cardinality_weak_from_area_and_volume hH hBM (uniform_area_prices_of_paid_local hlocal)
    (uniform_volume_floors_of_dodecahedral_sector hclass hH hD) X hX

#print axioms uniform_sum_clipped_cells
#print axioms uniform_volume_floors_of_dodecahedral_sector
#print axioms all_cardinality_from_local_geometry
#print axioms all_cardinality_weak_from_local_geometry

end
end Erdos1084.PaperBUniform
