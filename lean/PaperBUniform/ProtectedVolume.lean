import PaperBUniform.DegreeResolvedArea

/-!
Use the protected cells of the current six-core itself. The protection
labels recognize full native cells, while every degree-six site still
participates in the ordinary six-core.
-/

namespace Erdos1084.PaperBUniform

open Classical BigOperators MeasureTheory Chain3D Chain3D.PaperB
open scoped ENNReal

noncomputable section

private theorem sum_defective_degrees (Y : Finset Pt) (h6 : SixCore Y)
    (h12 : ∀ x ∈ Y, contactDeg Y x ≤ 12) :
    (∑ x ∈ originalDefective Y, ((contactDeg Y x : ℝ) + 2)) =
      ∑ i : DegreeIndex, ((i.val : ℝ) + 8) * degreeCounts Y i := by
  classical
  rw [sum_degreeBins]
  unfold originalDefective
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x hx
  have hlow : 6 ≤ contactDeg Y x := h6 x hx
  have hupp := h12 x hx
  by_cases hd : contactDeg Y x < 12
  · rw [if_pos hd]
    let i : DegreeIndex := ⟨contactDeg Y x - 6, by omega⟩
    have hi : contactDeg Y x = 6 + i.val := by
      dsimp [i]
      omega
    rw [Finset.sum_eq_single i]
    · rw [if_pos (show contactDegree Y x = 6 + i.val from hi)]
      have hreal : (contactDeg Y x : ℝ) = 6 + (i.val : ℝ) := by exact_mod_cast hi
      rw [hreal]
      ring
    · intro j _ hj
      apply if_neg
      intro h
      change contactDeg Y x = 6 + j.val at h
      exact hj (Fin.ext (by omega))
    · simp
  · rw [if_neg hd]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hi := i.isLt
    apply if_neg
    change contactDeg Y x ≠ 6 + i.val
    omega

/-- The degree-resolved protected count from the old incidence ledger. -/
theorem uniform_unprotected_count (Y : Finset Pt) (h6 : SixCore Y)
    (h12 : ∀ x ∈ Y, contactDeg Y x ≤ 12) :
    ((Y \ originalProtected Y).card : ℝ) ≤ cellCountBound (degreeCounts Y) := by
  classical
  have hb := original_full_receiver_invoice Y
  rw [orderedCrossContacts_comm] at hb
  have hc := original_subset_degree_invoice Y (originalDefective Y) (Finset.filter_subset _ _)
  have hn : 0 ≤ (orderedContacts (originalDefective Y) : ℝ) := Nat.cast_nonneg _
  have hs : 0 ≤ ((originalSingleDefectFull Y).card : ℝ) := Nat.cast_nonneg _
  have hdis : Disjoint (originalDefective Y) (originalUnprotectedFull Y) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_sdiff.mp (unprotected_full_subset_original_full Y hy)).2 hx
  have hbinned := sum_defective_degrees Y h6 h12
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hbinned
  rw [original_unprotected_partition Y h12, Finset.card_union_of_disjoint hdis, Nat.cast_add]
  unfold cellCountBound
  linarith

/-- A protected native cell is present in full in the doubled current packing. -/
theorem uniform_protected_cell_volume (hclass : PublishedNativeShellClassification)
    (hH : PublishedHalesWeightedBound) (Y : Finset Pt) (hY : UnitSeparated Y)
    (y : Pt) (hy : y ∈ originalProtected Y) :
    volume.real (clippedVoronoiCell (twicePacking Y) ((2 : ℝ) • y) (158731 / 100000)) =
      cellVol := by
  have hcell := translatedOriginalCell_eq_voronoi hclass hH Y hY y hy
  have hsub := translatedOriginalCell_in_ball hclass hH Y hY y hy
  unfold clippedVoronoiCell
  rw [← hcell, Set.inter_eq_left.mpr hsub, Measure.real,
    translatedOriginalCell_volume hclass hH Y hY y hy, ENNReal.toReal_ofReal (by positivity)]
  rfl

/-- The actual outside directions vanish at a protected cell since its squared
radius is at most two, strictly below the squared enlarged radius. -/
theorem uniform_protected_outside_empty (hclass : PublishedNativeShellClassification)
    (hH : PublishedHalesWeightedBound) (Y : Finset Pt) (hY : UnitSeparated Y)
    (y : Pt) (hy : y ∈ originalProtected Y) :
    outsideUnitDirections (twicePacking Y) ((2 : ℝ) • y) (158731 / 100000) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro u hu
  have hmem := Set.mem_image_of_mem Subtype.val hu
  rw [outsideUnitDirections_image] at hmem
  obtain ⟨hnorm, hv⟩ :=
    (outsideDirections_iff_voronoi _ _ _ _ (by norm_num)).mp hmem
  rw [← translatedOriginalCell_eq_voronoi hclass hH Y hY y hy] at hv
  obtain ⟨p, hp, he⟩ := hv
  have hpr : p = (158731 / 100000 : ℝ) • (u : Pt) := add_left_cancel he
  have hnative := original_protected_shell_native hclass Y hY
    (original_annular_bound_from_published hH Y hY) y hy
  have hs := nativeShell_cell_norm_sq _ hnative p hp
  rw [hpr, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), hnorm] at hs
  norm_num at hs

#print axioms uniform_unprotected_count
#print axioms uniform_protected_cell_volume
#print axioms uniform_protected_outside_empty

end
end Erdos1084.PaperBUniform
