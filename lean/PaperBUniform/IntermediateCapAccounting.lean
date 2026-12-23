import PaperBCompletion.ActualGlobalHoleAdmission
import PaperBUniform.CapBonferroni

/-!
The cap-area and erosion bounds on the actual contact star for a variable
intermediate radius. Triple overlaps are allowed in the pair bound.
-/

namespace Erdos1084.PaperBUniform

open Classical Set BigOperators MeasureTheory Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace

noncomputable section

def intermediateFree (X : Finset Pt) (o : Pt) (c : ℝ) : Set UnitDirections :=
  (⋃ u : ContactStarVertex X o, unitCap (contactStarRay u) c)ᶜ

def intermediateEpsilon (c : ℝ) : ℝ :=
  Real.arccos (100000 / 158731) - Real.arccos c

theorem intermediateFree_measurable (X : Finset Pt) (o : Pt) (c : ℝ) :
    MeasurableSet (intermediateFree X o c) :=
  (MeasurableSet.iUnion (fun u : ContactStarVertex X o =>
    (unitCap_isClosed (contactStarRay u) c).measurableSet)).compl

theorem contact_free_subset_intermediate_erosion (X : Finset Pt) (o : Pt) (c : ℝ)
    (hc : (100000 / 158731 : ℝ) < c) :
    contactFreeUnitDirections X o ⊆ sphericalInnerErosion
      (intermediateFree X o c) (intermediateEpsilon c) := by
  intro p hp
  constructor
  · intro hcap
    obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hcap
    exact (not_le_of_gt hc) ((show c ≤ ⟪(p : Pt), contactStarRay u⟫ from hu).trans
      (physical_contact_free_inner_upper p hp u))
  · intro q hnear hcap
    obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hcap
    have hA := physical_contact_free_angle_lower p hp u
    have hB : InnerProductGeometry.angle (q : Pt) (contactStarRay u) ≤ Real.arccos c := by
      rw [InnerProductGeometry.angle, direction_norm, contactStarRay_norm, one_mul, div_one]
      exact Real.arccos_le_arccos hu
    have htri := actual_unit_angle_triangle (p : Pt) (q : Pt) (contactStarRay u)
      (direction_norm p) (direction_norm q) (contactStarRay_norm u)
    unfold intermediateEpsilon at hnear
    linarith only [hA, hB, htri, hnear]

theorem physical_area_from_intermediate_free (hIso : GeneralSphericalInnerIsoperimetry)
    (X : Finset Pt) (o : Pt) (c : ℝ) (hc : (100000 / 158731 : ℝ) < c)
    (hproper : solidAngle.real (intermediateFree X o c) < 4 * Real.pi) :
    actualContactArea X o ≤ (158731 / 100000 : ℝ)^2 *
      holePhi (intermediateEpsilon c) (solidAngle.real (intermediateFree X o c)) := by
  have hε0 : 0 ≤ intermediateEpsilon c :=
    sub_nonneg.mpr (Real.arccos_le_arccos hc.le)
  have hε1 : intermediateEpsilon c ≤ Real.pi / 2 := by
    have hα := Real.arccos_le_pi_div_two.mpr (by norm_num : (0 : ℝ) ≤ 100000 / 158731)
    unfold intermediateEpsilon
    linarith [Real.arccos_nonneg c]
  have hmono := measureReal_mono (μ := solidAngle) (contact_free_subset_intermediate_erosion X o c hc)
  exact mul_le_mul_of_nonneg_left
    (hmono.trans (hIso _ (intermediateFree_measurable X o c) ENNReal.toReal_nonneg
      hproper _ hε0 hε1)) (sq_nonneg _)

/-- The ordered finite enumerator of this actual contact star. -/
def intermediateCaps (X : Finset Pt) (o : Pt) (c : ℝ)
    (i : Fin (Fintype.card (ContactStarVertex X o))) : Set UnitDirections :=
  unitCap (contactStarRay ((Fintype.equivFin (ContactStarVertex X o)).symm i)) c

theorem intermediate_free_pair_upper (X : Finset Pt) (o : Pt) (c : ℝ)
    (hc : 0 < c) (hc1 : c ≤ 1) :
    solidAngle.real (intermediateFree X o c) ≤
      4 * Real.pi - (contactDeg X o : ℝ) * (2 * Real.pi * (1 - c)) +
        finiteCapPairSum solidAngle (intermediateCaps X o c) := by
  let e := Fintype.equivFin (ContactStarVertex X o)
  have h := finite_cap_free_bonferroni solidAngle _ (intermediateCaps X o c)
    (fun _ => (unitCap_isClosed _ _).measurableSet)
  have hunion : (⋃ i, intermediateCaps X o c i) =
      ⋃ u : ContactStarVertex X o, unitCap (contactStarRay u) c := by
    ext w
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨e.symm i, hi⟩
    · rintro ⟨u, hu⟩
      exact ⟨e u, by simpa only [intermediateCaps, e, Equiv.symm_apply_apply] using hu⟩
  have hcap : ∀ i, solidAngle.real (intermediateCaps X o c i) = 2 * Real.pi * (1 - c) :=
    fun i => unitCap_real_area _ (contactStarRay_norm (e.symm i)) c hc hc1
  rw [hunion, solidAngle_real_univ] at h
  simp_rw [hcap] at h
  simpa only [intermediateFree, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_fin, contactStarVertex_card] using h

private theorem intermediate_lens_forces_point (u v : Pt) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (c : ℝ) (hc : 0 < c) (hdot : ⟪u, v⟫ ≤ 2 * c ^ 2 - 1)
    (p : UnitDirections) (hp : p ∈ unitLens u v c) :
    (p : Pt) = (2 * c)⁻¹ • (u + v) := by
  have hn := norm_add_sq_real u v
  rw [hu, hv] at hn
  have hi : 2 * c ≤ ⟪u + v, (p : Pt)⟫ := by
    rw [inner_add_left]
    have h₁ : c ≤ ⟪u, (p : Pt)⟫ := by
      rw [real_inner_comm]
      exact hp.1
    have h₂ : c ≤ ⟪v, (p : Pt)⟫ := by
      rw [real_inner_comm]
      exact hp.2
    linarith
  have hs := norm_sub_sq_real (u + v) ((2 * c) • (p : Pt))
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < 2 * c by positivity),
    direction_norm p, mul_one, real_inner_smul_right] at hs
  have hprod := mul_nonneg (show 0 ≤ 4 * c by positivity) (sub_nonneg.mpr hi)
  have hz : ‖u + v - (2 * c) • (p : Pt)‖ = 0 := by
    nlinarith [norm_nonneg (u + v - (2 * c) • (p : Pt))]
  have he := sub_eq_zero.mp (norm_eq_zero.mp hz)
  have h := congrArg (fun q : Pt => (2 * c)⁻¹ • q) he
  simpa only [smul_smul, inv_mul_cancel₀ (show 2 * c ≠ 0 by positivity), one_smul] using h.symm

theorem intermediate_lens_null_below_threshold (u v : Pt) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (c : ℝ) (hc : 0 < c) (hdot : ⟪u, v⟫ ≤ 2 * c ^ 2 - 1) :
    solidAngle (unitLens u v c) = 0 := by
  apply solidAngle_subsingleton_zero
  intro p hp q hq
  apply Subtype.ext
  exact (intermediate_lens_forces_point u v hu hv c hc hdot p hp).trans
    (intermediate_lens_forces_point u v hu hv c hc hdot q hq).symm

#print axioms contact_free_subset_intermediate_erosion
#print axioms physical_area_from_intermediate_free
#print axioms intermediate_free_pair_upper
#print axioms intermediate_lens_null_below_threshold

end
end Erdos1084.PaperBUniform
