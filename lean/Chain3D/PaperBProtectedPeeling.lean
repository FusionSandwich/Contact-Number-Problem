import Chain3D.ContactPeeling

/-!
# Paper B peeling with protection frozen in the original configuration

All degrees are the actual degrees in the remaining point set. The original
protected set C is fixed throughout. This proves the deletion and retained-site
accounting; it does not assert FCC/HCP recognition, a volume theorem, or a
perimeter bound. In particular a bound on |X \ C| is an explicit input when used.
-/

namespace Erdos1084.Chain3D.PaperB

open Finset Classical

inductive ProtectedPeelsTo (C : Finset Pt) : Finset Pt → Finset Pt → Prop
  | refl (X : Finset Pt) : ProtectedPeelsTo C X X
  | step {X Y : Finset Pt} {x : Pt} (hx : x ∈ X)
      (hallowed : contactDeg X x ≤ 5 ∨ (contactDeg X x = 6 ∧ x ∉ C))
      (tail : ProtectedPeelsTo C (X.erase x) Y) : ProtectedPeelsTo C X Y

theorem ProtectedPeelsTo.toSixPeelsTo {C X Y : Finset Pt} (h : ProtectedPeelsTo C X Y) :
    SixPeelsTo X Y := by
  induction h with
  | refl X => exact SixPeelsTo.refl X
  | step hx hallowed tail ih =>
      apply SixPeelsTo.step hx _ ih
      rcases hallowed with h | h <;> omega

/-- Surviving shells use the same original contact points; deletion invents no ray. -/
theorem ProtectedPeelsTo.contactNeighbors_subset {C X Y : Finset Pt}
    (h : ProtectedPeelsTo C X Y) (x : Pt) :
    contactNeighbors Y x ⊆ contactNeighbors X x := by
  intro y hy
  rcases Finset.mem_filter.mp hy with ⟨hyY,hcontact⟩
  exact Finset.mem_filter.mpr ⟨h.toSixPeelsTo.subset hyY,hcontact⟩

theorem ProtectedPeelsTo.protected_potential {C X Y : Finset Pt}
    (h : ProtectedPeelsTo C X Y) :
    deficit Y-((Y ∩ C).card : ℝ) ≤ deficit X-((X ∩ C).card : ℝ) := by
  induction h with
  | refl X => exact le_rfl
  | @step X Y x hx hallowed tail ih =>
    have hd := deficit_erase_of_mem hx
    by_cases hxc : x ∈ C
    · have hdegree : contactDeg X x ≤ 5 := by
        rcases hallowed with h | h
        · exact h
        · exact False.elim (h.2 hxc)
      have hreal : (contactDeg X x : ℝ) ≤ 5 := by exact_mod_cast hdegree
      have hcard : ((X.erase x ∩ C).card : ℝ) = ((X ∩ C).card : ℝ)-1 := by
        rw [Finset.erase_inter]
        have hc := Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨hx,hxc⟩)
        have hcr : (((X ∩ C).erase x).card : ℝ)+1 = ((X ∩ C).card : ℝ) := by exact_mod_cast hc
        linarith
      rw [hcard] at ih
      linarith
    · have hnot : x ∉ X ∩ C := by simp [hxc]
      have he : X.erase x ∩ C = X ∩ C := by
        rw [Finset.erase_inter,Finset.erase_eq_of_notMem hnot]
      have hdegree : contactDeg X x ≤ 6 := by
        rcases hallowed with h | h <;> omega
      have hreal : (contactDeg X x : ℝ) ≤ 6 := by exact_mod_cast hdegree
      rw [he] at ih
      linarith

theorem ProtectedPeelsTo.retained_protected {C X Y : Finset Pt}
    (h : ProtectedPeelsTo C X Y) :
    ((X ∩ C).card : ℝ)-deficit X+deficit Y ≤ ((Y ∩ C).card : ℝ) := by
  linarith [h.protected_potential]

theorem ProtectedPeelsTo.card_lower {C X Y : Finset Pt} (h : ProtectedPeelsTo C X Y) :
    (X.card : ℝ)-((X \ C).card : ℝ)-deficit X+deficit Y ≤ (Y.card : ℝ) := by
  have hc := Finset.card_sdiff_add_card_inter X C
  have hcr : ((X \ C).card : ℝ)+((X ∩ C).card : ℝ) = (X.card : ℝ) := by exact_mod_cast hc
  have hsub : ((Y ∩ C).card : ℝ) ≤ (Y.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.inter_subset_left (s₁ := Y) (s₂ := C))
  linarith [h.retained_protected]

/-- Finiteness constructs the actual terminal packing; the protected set is never recomputed. -/
theorem exists_protected_peeling_residual (X C : Finset Pt) :
    ∃ Y : Finset Pt, ProtectedPeelsTo C X Y ∧
      ∀ x ∈ Y, 6 ≤ contactDeg Y x ∧ (contactDeg Y x = 6 → x ∈ C) := by
  refine Finset.strongInductionOn X ?_
  intro X ih
  by_cases hlow : ∃ x ∈ X, contactDeg X x ≤ 5 ∨ (contactDeg X x = 6 ∧ x ∉ C)
  · obtain ⟨x,hx,ha⟩ := hlow
    obtain ⟨Y,hpeel,ht⟩ := ih (X.erase x) (Finset.erase_ssubset hx)
    exact ⟨Y,ProtectedPeelsTo.step hx ha hpeel,ht⟩
  · refine ⟨X,ProtectedPeelsTo.refl X,?_⟩
    intro x hx
    have hn : ¬(contactDeg X x ≤ 5 ∨ (contactDeg X x = 6 ∧ x ∉ C)) :=
      fun h => hlow ⟨x,hx,h⟩
    constructor
    · omega
    · intro hdeg
      by_contra hxc
      exact hn (Or.inr ⟨hdeg,hxc⟩)

/-- Exact all-configuration retained-site invoice from a supplied original 13D bound. -/
theorem protected_peeling_thirteen_deficit_transfer (X C : Finset Pt)
    (hX : UnitSeparated X) (hbudget : ((X \ C).card : ℝ) ≤ 13*deficit X) :
    ∃ Y : Finset Pt, Y ⊆ X ∧ UnitSeparated Y ∧ ProtectedPeelsTo C X Y ∧
      deficit Y ≤ deficit X ∧
      (X.card : ℝ)-14*deficit X+deficit Y ≤ ((Y ∩ C).card : ℝ) ∧
      (X.card : ℝ)-14*deficit X+deficit Y ≤ (Y.card : ℝ) ∧
      ∀ x ∈ Y, 6 ≤ contactDeg Y x ∧ (contactDeg Y x = 6 → x ∈ C) := by
  obtain ⟨Y,hp,ht⟩ := exists_protected_peeling_residual X C
  have hc := Finset.card_sdiff_add_card_inter X C
  have hcr : ((X \ C).card : ℝ)+((X ∩ C).card : ℝ) = (X.card : ℝ) := by exact_mod_cast hc
  have hret : (X.card : ℝ)-14*deficit X+deficit Y ≤ ((Y ∩ C).card : ℝ) := by
    linarith [hp.retained_protected]
  have hcard : (X.card : ℝ)-14*deficit X+deficit Y ≤ (Y.card : ℝ) := by
    linarith [hp.card_lower]
  exact ⟨Y,hp.toSixPeelsTo.subset,hp.toSixPeelsTo.unitSeparated hX,hp,
    hp.toSixPeelsTo.deficit_mono,hret,hcard,ht⟩

#print axioms exists_protected_peeling_residual
#print axioms ProtectedPeelsTo.protected_potential
#print axioms protected_peeling_thirteen_deficit_transfer
end Erdos1084.Chain3D.PaperB
