import Chain3D.PaperBAssemblyLedger
import PaperBUniform.ContactCountGeometry

/-!
The uniform coefficient uses the actual ball union, area and degree counts
on the same ordinary six-core. Brunn–Minkowski assumes only nonemptiness
of that finite set. The degree cap comes from the published Hales input.
-/

namespace Erdos1084.PaperBUniform

open Classical BigOperators MeasureTheory Chain3D Chain3D.PaperB PaperBSplitWheel

noncomputable section

/-- The retained union at contact distance two is the ball union used
in the physical area theorem. -/
theorem uniform_ballUnion_eq (Y : Finset Pt) :
    ballUnion (twicePacking Y) (158731 / 100000) = retainedBallUnion Y := by
  unfold ballUnion retainedBallUnion twicePacking
  ext p
  constructor
  · intro hp
    obtain ⟨z, hz, hp⟩ := Set.mem_iUnion₂.mp hp
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    exact Set.mem_iUnion₂.mpr ⟨y, hy, hp⟩
  · intro hp
    obtain ⟨y, hy, hp⟩ := Set.mem_iUnion₂.mp hp
    exact Set.mem_iUnion₂.mpr ⟨(2 : ℝ) • y, Finset.mem_image.mpr ⟨y, hy, rfl⟩, hp⟩

/-- Rescale and reindex the physical area without dropping any sites. -/
theorem uniform_outsideArea_eq (Y : Finset Pt) :
    actualOutsideArea Y = (158731 / 100000 : ℝ)^2 *
      ∑ z ∈ twicePacking Y, solidAngle.real
        (outsideUnitDirections (twicePacking Y) z (158731 / 100000)) := by
  let f : Pt → ℝ := fun z => solidAngle.real
    (outsideUnitDirections (twicePacking Y) z (158731 / 100000))
  have hsum : (∑ z ∈ twicePacking Y, f z) = ∑ y ∈ Y, f ((2 : ℝ) • y) := by
    unfold twicePacking
    apply Finset.sum_image
    intro a _ b _ hab
    exact twicePacking_injective hab
  change (∑ y ∈ Y, (158731 / 100000 : ℝ)^2 * f ((2 : ℝ) • y)) =
    (158731 / 100000 : ℝ)^2 * ∑ z ∈ twicePacking Y, f z
  rw [hsum, Finset.mul_sum]

theorem actual_outsideArea_nonneg (Y : Finset Pt) : 0 ≤ actualOutsideArea Y := by
  unfold actualOutsideArea
  apply Finset.sum_nonneg
  intro x _
  exact mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg

/-- Cubic isoperimetry in exactly the normalisation of the all-size transfer. -/
theorem uniform_ballUnion_isoperimetric (hBM : CompactBrunnMinkowski3)
    (Y : Finset Pt) (hY : Y.Nonempty) :
    (36 * Real.pi) * volume.real (retainedBallUnion Y) ^ 2 ≤ actualOutsideArea Y ^ 3 := by
  let V := volume.real (retainedBallUnion Y)
  let v := V ^ ((1 : ℝ) / 3)
  let k := (4 * Real.pi / 3) ^ ((1 : ℝ) / 3)
  have hv0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hk0 : (0 : ℝ) ≤ 4 * Real.pi / 3 := by positivity
  have hv : 0 ≤ v := Real.rpow_nonneg hv0 _
  have hk : 0 ≤ k := Real.rpow_nonneg hk0 _
  have hv3 : v ^ 3 = V := by
    change (V ^ ((1 : ℝ) / 3)) ^ 3 = V
    rw [← Real.rpow_mul_natCast hv0]
    norm_num
  have hk3 : k ^ 3 = 4 * Real.pi / 3 := by
    change ((4 * Real.pi / 3) ^ ((1 : ℝ) / 3)) ^ 3 = 4 * Real.pi / 3
    rw [← Real.rpow_mul_natCast hk0]
    norm_num
  have hn : (twicePacking Y).Nonempty := hY.image _
  have hroot := ballUnion_exposure_lower_of_compactBM hBM
    (twicePacking Y) hn (158731 / 100000) v k (by norm_num) hv hk
    (by rwa [uniform_ballUnion_eq]) hk3
  rw [← uniform_outsideArea_eq] at hroot
  change (36 * Real.pi) * V ^ 2 ≤ _
  calc
    _ = 27 * v ^ 6 * k ^ 3 := by rw [← hv3, hk3]; ring
    _ = (3 * v ^ 2 * k) ^ 3 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hroot 3

theorem uniform_degree_cap (hH : PublishedHalesWeightedBound) (Y : Finset Pt)
    (hY : UnitSeparated Y) : ∀ x ∈ Y, contactDegree Y x ≤ 12 :=
  original_degree_cap_from_hales Y (original_annular_bound_from_published hH Y hY)

/-- The final degree-resolved bound on actual area, for ordinary six-cores. -/
def UniformAreaPrices : Prop :=
  ∀ Y : Finset Pt, UnitSeparated Y → SixCore Y →
    actualOutsideArea Y ≤ ∑ i, (missing i * degreeCounts Y i) * price i

/-- The two volume floors on the same enlarged ball union. -/
def UniformVolumeFloors : Prop :=
  ∀ Y : Finset Pt, UnitSeparated Y → SixCore Y →
    let V := volume.real (retainedBallUnion Y) - sector * actualOutsideArea Y
    dodecVol * Y.card ≤ V ∧
      cellVol * Y.card - (cellVol - dodecVol) * cellCountBound (degreeCounts Y) ≤ V

theorem physical_geometry_from_area_and_volume (hH : PublishedHalesWeightedBound)
    (hBM : CompactBrunnMinkowski3) (harea : UniformAreaPrices) (hvol : UniformVolumeFloors) :
    PhysicalCoreGeometry := by
  intro Y hY hne h6
  obtain ⟨hu, hr⟩ := hvol Y hY h6
  exact ⟨coreEstimatesOfDegreeCap Y h6 (uniform_degree_cap hH Y hY)
    (actualOutsideArea Y) (volume.real (retainedBallUnion Y))
    (actual_outsideArea_nonneg Y) (harea Y hY h6) (uniform_ballUnion_isoperimetric hBM Y hne)
    hu hr, rfl⟩

theorem all_cardinality_from_area_and_volume (hH : PublishedHalesWeightedBound)
    (hBM : CompactBrunnMinkowski3) (harea : UniformAreaPrices) (hvol : UniformVolumeFloors)
    (X : Finset Pt) (hX : UnitSeparated X) (hne : X.Nonempty) :
    splitCoefficient * sizePower X.card < deficit X :=
  all_cardinality_of_physical (physical_geometry_from_area_and_volume hH hBM harea hvol) X hX hne

theorem all_cardinality_weak_from_area_and_volume (hH : PublishedHalesWeightedBound)
    (hBM : CompactBrunnMinkowski3) (harea : UniformAreaPrices) (hvol : UniformVolumeFloors)
    (X : Finset Pt) (hX : UnitSeparated X) : splitCoefficient * sizePower X.card ≤ deficit X :=
  all_cardinality_weak_of_physical (physical_geometry_from_area_and_volume hH hBM harea hvol) X hX

#print axioms uniform_ballUnion_isoperimetric
#print axioms uniform_degree_cap
#print axioms physical_geometry_from_area_and_volume
#print axioms all_cardinality_from_area_and_volume
#print axioms all_cardinality_weak_from_area_and_volume

end
end Erdos1084.PaperBUniform
