import Chain3D.PaperBContactLedger

/-!
# Actual contact peeling with a fixed core

This file supplies the finite deletion argument behind the aggregate hypothesis
of `euclidean_six_degenerate_skin_monotonicity`. Degrees are measured in each
actual remaining Euclidean point set, so every remaining core and skin contact
is charged. No lattice, crystalline chart, or selectedness assumption is used.

The terminal reduction does not exclude the remaining degree-at-least-seven
skin. It identifies that residual precisely; it does not prove the sharp bound.
-/

namespace Erdos1084.Chain3D

open Finset BigOperators Classical

@[simp] theorem contactNeighbors_erase_self (X : Finset Pt) (x : Pt) :
    contactNeighbors (X.erase x) x = contactNeighbors X x := by
  ext y
  simp only [contactNeighbors, Finset.mem_filter, Finset.mem_erase]
  constructor
  · intro h
    exact ⟨h.1.2, h.2⟩
  · intro h
    refine ⟨⟨?_, h.1⟩, h.2⟩
    intro hyx
    subst y
    simpa using h.2

@[simp] theorem contactDeg_erase_self (X : Finset Pt) (x : Pt) :
    contactDeg (X.erase x) x = contactDeg X x := by
  simp only [contactDeg, contactNeighbors_erase_self]

@[simp] theorem orderedContacts_singleton (x : Pt) :
    orderedContacts {x} = 0 := by
  simp [orderedContacts, Finset.filter_singleton]

theorem orderedCrossContacts_singleton_cast (X : Finset Pt) (x : Pt) :
    (orderedCrossContacts {x} X : ℝ) = (contactDeg X x : ℝ) := by
  rw [orderedCrossContacts_cast_eq_sum]
  simp only [Finset.sum_singleton, contactDeg, contactNeighbors, Finset.card_filter,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- Deleting an actual vertex loses exactly its actual remaining contact degree. -/
theorem deficit_erase_of_mem {X : Finset Pt} {x : Pt} (hx : x ∈ X) :
    deficit (X.erase x) = deficit X + (contactDeg X x : ℝ) - 6 := by
  have hdisj : Disjoint ({x} : Finset Pt) (X.erase x) := by simp
  have hunion : ({x} : Finset Pt) ∪ X.erase x = X := by
    ext y
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
    constructor
    · intro h
      rcases h with h | h
      · simpa [h] using hx
      · exact h.2
    · intro hy
      by_cases hyx : y = x
      · exact Or.inl hyx
      · exact Or.inr ⟨hyx, hy⟩
  have hpart := euclidean_deficit_core_skin_partition hdisj hunion
  have hsingle : deficit ({x} : Finset Pt) = 6 := by simp [deficit]
  rw [hsingle, orderedCrossContacts_singleton_cast, contactDeg_erase_self] at hpart
  change deficit X = 6 + (deficit (X.erase x) - (contactDeg X x : ℝ)) at hpart
  linarith

/-- One deletion of degree at most six cannot increase the deficit. -/
theorem deficit_erase_le_of_degree_le_six {X : Finset Pt} {x : Pt}
    (hx : x ∈ X) (hdegree : contactDeg X x ≤ 6) :
    deficit (X.erase x) ≤ deficit X := by
  rw [deficit_erase_of_mem hx]
  have hreal : (contactDeg X x : ℝ) ≤ 6 := by exact_mod_cast hdegree
  linarith

/-- A finite certificate of actual deletions, with degree recomputed after each step. -/
inductive SixPeelsTo : Finset Pt → Finset Pt → Prop
  | refl (X : Finset Pt) : SixPeelsTo X X
  | step {X A : Finset Pt} {x : Pt} (hx : x ∈ X)
      (hdegree : contactDeg X x ≤ 6) (tail : SixPeelsTo (X.erase x) A) :
      SixPeelsTo X A

theorem SixPeelsTo.subset {X A : Finset Pt} (h : SixPeelsTo X A) : A ⊆ X := by
  induction h with
  | refl X => exact Finset.Subset.refl X
  | step hx hdegree tail ih => exact Finset.Subset.trans ih (Finset.erase_subset _ _)

theorem SixPeelsTo.deficit_mono {X A : Finset Pt} (h : SixPeelsTo X A) :
    deficit A ≤ deficit X := by
  induction h with
  | refl X => exact le_rfl
  | step hx hdegree tail ih =>
      exact le_trans ih (deficit_erase_le_of_degree_le_six hx hdegree)

theorem SixPeelsTo.unitSeparated {X A : Finset Pt}
    (h : SixPeelsTo X A) (hX : UnitSeparated X) : UnitSeparated A := by
  intro x hx y hy hxy
  exact hX x (h.subset hx) y (h.subset hy) hxy

/-- The peeling certificate discharges the complete aggregate skin invoice. -/
theorem SixPeelsTo.skin_contact_budget {X A S : Finset Pt}
    (h : SixPeelsTo X A) (hdisj : Disjoint A S) (hunion : A ∪ S = X) :
    (orderedContacts S : ℝ) / 2 + (orderedCrossContacts A S : ℝ) ≤
      6 * (S.card : ℝ) := by
  have hpart := euclidean_deficit_core_skin_partition hdisj hunion
  have hmono := h.deficit_mono
  linarith

/-- Repeatedly delete a low-degree point outside the fixed core. Finiteness gives
a residual in which every remaining point outside that core has degree at least seven. -/
theorem exists_six_peeling_residual (X A : Finset Pt) (hA : A ⊆ X) :
    ∃ R : Finset Pt, A ⊆ R ∧ R ⊆ X ∧ SixPeelsTo X R ∧
      ∀ x ∈ R, x ∉ A → 7 ≤ contactDeg R x := by
  revert hA
  refine Finset.strongInductionOn X ?_
  intro X ih hA
  by_cases hlow : ∃ x ∈ X, x ∉ A ∧ contactDeg X x ≤ 6
  · obtain ⟨x, hx, hxA, hdegree⟩ := hlow
    have hAe : A ⊆ X.erase x := by
      intro a ha
      refine Finset.mem_erase.mpr ⟨?_, hA ha⟩
      intro hax
      apply hxA
      simpa [hax] using ha
    obtain ⟨R, hAR, hRe, hpeel, hterminal⟩ :=
      ih (X.erase x) (Finset.erase_ssubset hx) hAe
    exact ⟨R, hAR, Finset.Subset.trans hRe (Finset.erase_subset _ _),
      SixPeelsTo.step hx hdegree hpeel, hterminal⟩
  · refine ⟨X, hA, Finset.Subset.refl X, SixPeelsTo.refl X, ?_⟩
    intro x hx hxA
    have hn : ¬ contactDeg X x ≤ 6 := by
      intro hdegree
      exact hlow ⟨x, hx, hxA, hdegree⟩
    omega

/-- If adding the skin lowers the deficit, a nonempty high-degree residual
survives every terminating low-degree peeling used here. This is a reduction,
not an exclusion of the residual and not a profitable reconstruction theorem. -/
theorem deficit_drop_forces_seven_supported_residual {X A : Finset Pt}
    (hA : A ⊆ X) (hdrop : deficit X < deficit A) :
    ∃ R : Finset Pt, A ⊂ R ∧ R ⊆ X ∧ SixPeelsTo X R ∧
      deficit R ≤ deficit X ∧ ∀ x ∈ R, x ∉ A → 7 ≤ contactDeg R x := by
  obtain ⟨R, hAR, hRX, hpeel, hterminal⟩ := exists_six_peeling_residual X A hA
  have hne : A ≠ R := by
    intro heq
    have hmono := hpeel.deficit_mono
    rw [← heq] at hmono
    exact (not_lt_of_ge hmono) hdrop
  exact ⟨R, Finset.ssubset_iff_subset_ne.mpr ⟨hAR, hne⟩, hRX, hpeel,
    hpeel.deficit_mono, hterminal⟩

#print axioms deficit_erase_of_mem
#print axioms SixPeelsTo.deficit_mono
#print axioms exists_six_peeling_residual
end Erdos1084.Chain3D
