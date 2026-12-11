import Chain3D.PaperBNativeMeasure
import Chain3D.PaperBHalesAdmission

/-!
The published local classification is kept explicit. The conclusions below use
the original packing and original protection labels, even after deletion.
-/

namespace Erdos1084.Chain3D.PaperB

open scoped RealInnerProductSpace
open Classical

/-- The precise local classification input; this is not an internally proved theorem. -/
def PublishedNativeShellClassification : Prop :=
  ∀ S : Finset Pt, S.card = 12 → (∀ s ∈ S, ‖s‖ = 2) →
    (∀ s ∈ S, ∀ t ∈ S, s ≠ t → dist s t = 2 ∨ (63/25 : ℝ) ≤ dist s t) →
    NativeShell S

noncomputable def originalScaledPacking (X : Finset Pt) (x : Pt) : Finset Pt :=
  X.image (fun y => (2 : ℝ) • (y-x))

theorem originalScaledPacking_separated (X : Finset Pt) (hX : UnitSeparated X) (x : Pt) :
    ∀ p ∈ originalScaledPacking X x, ∀ q ∈ originalScaledPacking X x,
      p ≠ q → (2 : ℝ) ≤ dist p q := by
  intro p hp q hq hne
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hq
  have huv : u ≠ v := by intro he; subst v; exact hne rfl
  rw [classification_shell_scaled_distance]
  linarith [hX u hu v hv huv]

theorem original_shell_subset_scaledPacking (X : Finset Pt) (x : Pt) :
    originalClassificationShell X x ⊆ originalScaledPacking X x := by
  apply Finset.image_subset_image
  intro u hu
  exact (Finset.mem_filter.mp hu).1

theorem original_protected_shell_native (hclass : PublishedNativeShellClassification)
    (X : Finset Pt) (hX : UnitSeparated X) (hH : HalesAnnularBound X)
    (x : Pt) (hx : x ∈ originalProtected X) : NativeShell (originalClassificationShell X x) := by
  obtain ⟨hc,hn,hd⟩ := original_protected_classification_hypotheses X hX hH x hx
  exact hclass _ hc hn hd

/-- The native cell equals the full original Voronoi cell in the stated scale. -/
theorem original_protected_native_cell (hclass : PublishedNativeShellClassification)
    (hpub : PublishedHalesWeightedBound) (X : Finset Pt) (hX : UnitSeparated X)
    (x : Pt) (hx : x ∈ originalProtected X) :
    shellCell (originalClassificationShell X x) = originVoronoiCell (originalScaledPacking X x) ∧
      shellCell (originalClassificationShell X x) ⊆ Metric.closedBall 0 (158731/100000) := by
  exact native_original_cell _ _ (original_shell_subset_scaledPacking X x)
    (original_protected_shell_native hclass X hX (original_annular_bound_from_published hpub X hX) x hx)
    (originalScaledPacking_separated X hX x)

/-- Translating back uses scale one half. The original cell survives inside any
surviving centre's ball, regardless of which of its neighbours were deleted. -/
theorem retained_original_cell_in_ball (hclass : PublishedNativeShellClassification)
    (hpub : PublishedHalesWeightedBound) (X Y : Finset Pt) (hX : UnitSeparated X)
    (x : Pt) (hx : x ∈ Y ∩ originalProtected X) :
    (fun p : Pt => x+(1/2 : ℝ) • p) '' shellCell (originalClassificationShell X x) ⊆
      Metric.closedBall x (158731/200000) := by
  have hn := original_protected_native_cell hclass hpub X hX x (Finset.mem_inter.mp hx).2
  rintro _ ⟨p,hp,rfl⟩
  have hb := hn.2 hp
  rw [Metric.mem_closedBall,dist_zero_right] at hb
  rw [Metric.mem_closedBall,dist_self_add_left,norm_smul,Real.norm_eq_abs]
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
  linarith

/-- Exact volume of the full original cell, in centre-separation-two coordinates. -/
theorem original_protected_native_cell_volume (hclass : PublishedNativeShellClassification)
    (hpub : PublishedHalesWeightedBound) (X : Finset Pt) (hX : UnitSeparated X)
    (x : Pt) (hx : x ∈ originalProtected X) :
    MeasureTheory.volume (originVoronoiCell (originalScaledPacking X x)) =
      ENNReal.ofReal (4*Real.sqrt 2) := by
  rw [← (original_protected_native_cell hclass hpub X hX x hx).1]
  exact nativeShell_cell_volume _ (original_protected_shell_native hclass X hX
    (original_annular_bound_from_published hpub X hX) x hx)

#print axioms original_protected_shell_native
#print axioms original_protected_native_cell
#print axioms original_protected_native_cell_volume
end Erdos1084.Chain3D.PaperB
