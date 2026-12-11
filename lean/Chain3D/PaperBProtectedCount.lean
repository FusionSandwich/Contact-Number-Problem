import Chain3D.PaperBProtectedPeeling

/-!
# The original protected-site count in Paper B

The sets and every incidence are read from the original actual unit-contact
graph. The only numerical graph hypothesis is the classical degree bound 12;
it is explicit, not asserted proved here. Neither a 13D budget nor native
recognition is assumed by the counting theorem.
-/

namespace Erdos1084.Chain3D.PaperB

open Finset BigOperators Classical

noncomputable def originalDefective (X : Finset Pt) : Finset Pt :=
  X.filter (fun x => contactDeg X x < 12)

noncomputable def originalProtected (X : Finset Pt) : Finset Pt :=
  X.filter (fun x => contactDeg X x = 12 ∧ contactDeg (originalDefective X) x ≤ 1)

noncomputable def originalUnprotectedFull (X : Finset Pt) : Finset Pt :=
  X.filter (fun x => contactDeg X x = 12 ∧ 2 ≤ contactDeg (originalDefective X) x)

noncomputable def originalSingleDefectFull (X : Finset Pt) : Finset Pt :=
  X.filter (fun x => contactDeg X x = 12 ∧ contactDeg (originalDefective X) x = 1)

@[simp] theorem mem_originalDefective (X : Finset Pt) (x : Pt) :
    x ∈ originalDefective X ↔ x ∈ X ∧ contactDeg X x < 12 := by
  simp only [originalDefective,Finset.mem_filter]

@[simp] theorem mem_originalProtected (X : Finset Pt) (x : Pt) :
    x ∈ originalProtected X ↔ x ∈ X ∧ contactDeg X x = 12 ∧
      contactDeg (originalDefective X) x ≤ 1 := by
  simp only [originalProtected,Finset.mem_filter]

theorem degree_to_subset_eq_original_intersection (X Z : Finset Pt) (hZ : Z ⊆ X) (x : Pt) :
    contactNeighbors Z x = contactNeighbors X x ∩ Z := by
  ext y
  simp only [contactNeighbors,Finset.mem_filter,Finset.mem_inter]
  constructor
  · intro h
    exact ⟨⟨hZ h.1,h.2⟩,h.1⟩
  · intro h
    exact ⟨h.2,h.1.2⟩

theorem twice_deficit_eq_degree_shortfall (X : Finset Pt) :
    2*deficit X = ∑ x ∈ X, (12-(contactDeg X x : ℝ)) := by
  rw [deficit_eq_sum_kissingCharge,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _hx
  unfold kissingCharge
  ring

theorem defective_shortfall_identity (X : Finset Pt)
    (hk : ∀ x ∈ X, contactDeg X x ≤ 12) :
    2*deficit X = ∑ x ∈ originalDefective X, (12-(contactDeg X x : ℝ)) := by
  rw [twice_deficit_eq_degree_shortfall,originalDefective,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hd : contactDeg X x < 12
  · simp only [hd,ite_true]
  · have he : contactDeg X x = 12 := by have := hk x hx; omega
    simp only [he]
    norm_num

theorem original_defective_card_le_twice_deficit (X : Finset Pt)
    (hk : ∀ x ∈ X, contactDeg X x ≤ 12) :
    ((originalDefective X).card : ℝ) ≤ 2*deficit X := by
  rw [defective_shortfall_identity X hk]
  calc ((originalDefective X).card : ℝ) = ∑ _x ∈ originalDefective X, (1 : ℝ) := by simp
       _ ≤ ∑ x ∈ originalDefective X, (12-(contactDeg X x : ℝ)) := by
          apply Finset.sum_le_sum
          intro x hx
          have hd := (mem_originalDefective X x).mp hx
          have hnat : contactDeg X x ≤ 11 := by omega
          have hr : (contactDeg X x : ℝ) ≤ 11 := by exact_mod_cast hnat
          linarith

theorem original_defective_degree_sum (X : Finset Pt)
    (hk : ∀ x ∈ X, contactDeg X x ≤ 12) :
    (∑ x ∈ originalDefective X, (contactDeg X x : ℝ)) =
      12*((originalDefective X).card : ℝ)-2*deficit X := by
  have h := defective_shortfall_identity X hk
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at h
  linarith

theorem degree_to_set_sum_eq_cross (A B : Finset Pt) :
    (∑ a ∈ A, (contactDeg B a : ℝ)) = (orderedCrossContacts A B : ℝ) := by
  rw [orderedCrossContacts_cast_eq_sum]
  simp only [contactDeg,contactNeighbors,Finset.card_filter,Nat.cast_sum,
    Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem degree_to_set_sum_reciprocal (A B : Finset Pt) :
    (∑ a ∈ A, (contactDeg B a : ℝ)) = ∑ b ∈ B, (contactDeg A b : ℝ) := by
  rw [degree_to_set_sum_eq_cross,degree_to_set_sum_eq_cross]
  exact (orderedCrossContacts_comm A B).symm

theorem contactDeg_union_disjoint (A B : Finset Pt) (hd : Disjoint A B) (x : Pt) :
    (contactDeg (A ∪ B) x : ℝ) = (contactDeg A x : ℝ)+(contactDeg B x : ℝ) := by
  simp only [contactDeg,contactNeighbors,Finset.card_filter,Nat.cast_sum,
    Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [Finset.sum_union hd]

theorem original_subset_degree_invoice (X Z : Finset Pt) (hZ : Z ⊆ X) :
    (∑ z ∈ Z, (contactDeg X z : ℝ)) =
      (orderedContacts Z : ℝ)+(orderedCrossContacts Z (X \ Z) : ℝ) := by
  have hu : Z ∪ (X \ Z) = X := Finset.union_sdiff_of_subset hZ
  have hd : Disjoint Z (X \ Z) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.mem_sdiff.mp hy).2 hx
  have hs : (∑ z ∈ Z, (contactDeg X z : ℝ)) =
      (∑ z ∈ Z, (contactDeg Z z : ℝ))+(∑ z ∈ Z, (contactDeg (X \ Z) z : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _hz
    calc (contactDeg X z : ℝ) = (contactDeg (Z ∪ (X \ Z)) z : ℝ) := by rw [hu]
         _ = _ := contactDeg_union_disjoint Z (X \ Z) hd z
  rw [hs,degree_to_set_sum_eq_cross Z (X \ Z)]
  rw [orderedContacts_eq_sum_contactDeg,Nat.cast_sum]

theorem unprotected_full_subset_original_full (X : Finset Pt) :
    originalUnprotectedFull X ⊆ X \ originalDefective X := by
  intro x hx
  rcases Finset.mem_filter.mp hx with ⟨hx,hd,hn⟩
  apply Finset.mem_sdiff.mpr
  refine ⟨hx,?_⟩
  simp only [mem_originalDefective,hd]
  omega

theorem single_defect_full_subset_original_full (X : Finset Pt) :
    originalSingleDefectFull X ⊆ X \ originalDefective X := by
  intro x hx
  rcases Finset.mem_filter.mp hx with ⟨hx,hd,hn⟩
  apply Finset.mem_sdiff.mpr
  refine ⟨hx,?_⟩
  simp only [mem_originalDefective,hd]
  omega

theorem original_receiver_sets_disjoint (X : Finset Pt) :
    Disjoint (originalUnprotectedFull X) (originalSingleDefectFull X) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  have h1 := (Finset.mem_filter.mp hx).2.2
  have h2 := (Finset.mem_filter.mp hy).2.2
  omega

theorem original_full_receiver_invoice (X : Finset Pt) :
    2*((originalUnprotectedFull X).card : ℝ)+((originalSingleDefectFull X).card : ℝ) ≤
      (orderedCrossContacts (X \ originalDefective X) (originalDefective X) : ℝ) := by
  rw [← degree_to_set_sum_eq_cross]
  have hR : 2*((originalUnprotectedFull X).card : ℝ) ≤
      ∑ x ∈ originalUnprotectedFull X, (contactDeg (originalDefective X) x : ℝ) := by
    calc 2*((originalUnprotectedFull X).card : ℝ) =
        ∑ _x ∈ originalUnprotectedFull X, (2 : ℝ) := by simp; ring
         _ ≤ _ := by
          apply Finset.sum_le_sum
          intro x hx
          exact_mod_cast (Finset.mem_filter.mp hx).2.2
  have hS : ((originalSingleDefectFull X).card : ℝ) =
      ∑ x ∈ originalSingleDefectFull X, (contactDeg (originalDefective X) x : ℝ) := by
    symm
    calc (∑ x ∈ originalSingleDefectFull X, (contactDeg (originalDefective X) x : ℝ)) =
         ∑ _x ∈ originalSingleDefectFull X, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [(Finset.mem_filter.mp hx).2.2]
          norm_num
         _ = _ := by simp
  have hsub : originalUnprotectedFull X ∪ originalSingleDefectFull X ⊆ X \ originalDefective X :=
    Finset.union_subset (unprotected_full_subset_original_full X) (single_defect_full_subset_original_full X)
  have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun x _hx _hn => (Nat.cast_nonneg (contactDeg (originalDefective X) x) : (0 : ℝ) ≤ _))
  rw [Finset.sum_union (original_receiver_sets_disjoint X)] at hs
  linarith

theorem original_unprotected_partition (X : Finset Pt)
    (hk : ∀ x ∈ X, contactDeg X x ≤ 12) :
    X \ originalProtected X = originalDefective X ∪ originalUnprotectedFull X := by
  ext x
  simp only [Finset.mem_sdiff,mem_originalProtected,Finset.mem_union,mem_originalDefective,
    originalUnprotectedFull,Finset.mem_filter]
  constructor
  · intro h
    have hd := hk x h.1
    by_cases hlt : contactDeg X x < 12
    · exact Or.inl ⟨h.1,hlt⟩
    · right
      have he : contactDeg X x = 12 := by omega
      refine ⟨h.1,he,?_⟩
      by_contra hn
      have hle : contactDeg (originalDefective X) x ≤ 1 := by omega
      exact h.2 ⟨h.1,he,hle⟩
  · intro h
    rcases h with h | h
    · refine ⟨h.1,?_⟩
      intro hp
      omega
    · refine ⟨h.1,?_⟩
      intro hp
      omega

theorem original_unprotected_card_partition (X : Finset Pt)
    (hk : ∀ x ∈ X, contactDeg X x ≤ 12) :
    ((X \ originalProtected X).card : ℝ) =
      ((originalDefective X).card : ℝ)+((originalUnprotectedFull X).card : ℝ) := by
  rw [original_unprotected_partition X hk]
  have hd : Disjoint (originalDefective X) (originalUnprotectedFull X) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have h1 := (mem_originalDefective X x).mp hx
    have h2 := (Finset.mem_filter.mp hy).2.1
    omega
  rw [Finset.card_union_of_disjoint hd,Nat.cast_add]

/-- Every original internal-defect contact and singleton receiver is retained explicitly. -/
theorem original_unprotected_refined_invoice (X : Finset Pt)
    (hk : ∀ x ∈ X, contactDeg X x ≤ 12) :
    ((X \ originalProtected X).card : ℝ) ≤
      7*((originalDefective X).card : ℝ)-deficit X-
      (orderedContacts (originalDefective X) : ℝ)/2-
      ((originalSingleDefectFull X).card : ℝ)/2 := by
  have hZ : originalDefective X ⊆ X := Finset.filter_subset _ _
  have hdeg := original_defective_degree_sum X hk
  have hpart := original_subset_degree_invoice X (originalDefective X) hZ
  have hrecv := original_full_receiver_invoice X
  rw [orderedCrossContacts_comm] at hrecv
  rw [original_unprotected_card_partition X hk]
  linarith

/-- The actual original 13D budget is derived, not assumed. The standard kissing
degree bound remains an explicit input to this finite-graph theorem. -/
theorem original_unprotected_card_le_thirteen_deficit (X : Finset Pt)
    (hk : ∀ x ∈ X, contactDeg X x ≤ 12) :
    ((X \ originalProtected X).card : ℝ) ≤ 13*deficit X := by
  have hi := original_unprotected_refined_invoice X hk
  have hz := original_defective_card_le_twice_deficit X hk
  have ho : (0 : ℝ) ≤ (orderedContacts (originalDefective X) : ℝ) := Nat.cast_nonneg _
  have hs : (0 : ℝ) ≤ ((originalSingleDefectFull X).card : ℝ) := Nat.cast_nonneg _
  linarith

/-- A retained-site correction, kept in the original count/volume account. -/
noncomputable def originalProtectionReserve (X : Finset Pt) : ℝ :=
  7*(2*deficit X-((originalDefective X).card : ℝ))+
    (orderedContacts (originalDefective X) : ℝ)/2+
    ((originalSingleDefectFull X).card : ℝ)/2

theorem originalProtectionReserve_nonneg (X : Finset Pt)
    (hk : ∀ x ∈ X, contactDeg X x ≤ 12) : 0 ≤ originalProtectionReserve X := by
  have hz := original_defective_card_le_twice_deficit X hk
  have ho : (0 : ℝ) ≤ (orderedContacts (originalDefective X) : ℝ) := Nat.cast_nonneg _
  have hs : (0 : ℝ) ≤ ((originalSingleDefectFull X).card : ℝ) := Nat.cast_nonneg _
  unfold originalProtectionReserve
  linarith

theorem original_unprotected_count_with_reserve (X : Finset Pt)
    (hk : ∀ x ∈ X, contactDeg X x ≤ 12) :
    ((X \ originalProtected X).card : ℝ)+originalProtectionReserve X ≤ 13*deficit X := by
  have hi := original_unprotected_refined_invoice X hk
  unfold originalProtectionReserve
  linarith

/-- The correction survives the actual deletion process, with every label frozen. -/
theorem exists_original_protected_residual_with_reserve (X : Finset Pt)
    (hX : UnitSeparated X) (hk : ∀ x ∈ X, contactDeg X x ≤ 12) :
    ∃ Y : Finset Pt, Y ⊆ X ∧ UnitSeparated Y ∧ ProtectedPeelsTo (originalProtected X) X Y ∧
      deficit Y ≤ deficit X ∧
      (X.card : ℝ)-14*deficit X+deficit Y+originalProtectionReserve X ≤
        ((Y ∩ originalProtected X).card : ℝ) ∧
      (X.card : ℝ)-14*deficit X+deficit Y+originalProtectionReserve X ≤ (Y.card : ℝ) ∧
      ∀ x ∈ Y, 6 ≤ contactDeg Y x ∧ (contactDeg Y x = 6 → x ∈ originalProtected X) := by
  obtain ⟨Y,hp,ht⟩ := exists_protected_peeling_residual X (originalProtected X)
  have hcount := original_unprotected_count_with_reserve X hk
  have hc := Finset.card_sdiff_add_card_inter X (originalProtected X)
  have hcr : ((X \ originalProtected X).card : ℝ)+((X ∩ originalProtected X).card : ℝ) =
      (X.card : ℝ) := by exact_mod_cast hc
  have hret : (X.card : ℝ)-14*deficit X+deficit Y+originalProtectionReserve X ≤
      ((Y ∩ originalProtected X).card : ℝ) := by
    linarith [hp.retained_protected]
  have hcard : (X.card : ℝ)-14*deficit X+deficit Y+originalProtectionReserve X ≤ (Y.card : ℝ) := by
    have hsub : ((Y ∩ originalProtected X).card : ℝ) ≤ (Y.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.inter_subset_left (s₁ := Y) (s₂ := originalProtected X))
    linarith
  exact ⟨Y,hp.toSixPeelsTo.subset,hp.toSixPeelsTo.unitSeparated hX,hp,
    hp.toSixPeelsTo.deficit_mono,hret,hcard,ht⟩

/-- Every pair in a protected shell has a genuinely full original endpoint. -/
theorem protected_shell_pair_has_full_endpoint (X : Finset Pt)
    (hk : ∀ x ∈ X, contactDeg X x ≤ 12) (x : Pt) (hx : x ∈ originalProtected X)
    (u v : Pt) (hu : u ∈ contactNeighbors X x) (hv : v ∈ contactNeighbors X x)
    (hne : u ≠ v) : contactDeg X u = 12 ∨ contactDeg X v = 12 := by
  have hp := (mem_originalProtected X x).mp hx
  have huX := (Finset.mem_filter.mp hu).1
  have hvX := (Finset.mem_filter.mp hv).1
  by_contra hf
  push_neg at hf
  have hdu : contactDeg X u < 12 := by have := hk u huX; omega
  have hdv : contactDeg X v < 12 := by have := hk v hvX; omega
  have huZ : u ∈ contactNeighbors (originalDefective X) x :=
    Finset.mem_filter.mpr ⟨(mem_originalDefective X u).mpr ⟨huX,hdu⟩,(Finset.mem_filter.mp hu).2⟩
  have hvZ : v ∈ contactNeighbors (originalDefective X) x :=
    Finset.mem_filter.mpr ⟨(mem_originalDefective X v).mpr ⟨hvX,hdv⟩,(Finset.mem_filter.mp hv).2⟩
  have hsub : ({u,v} : Finset Pt) ⊆ contactNeighbors (originalDefective X) x := by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact huZ
    · exact hvZ
  have hc := Finset.card_le_card hsub
  have hpair : ({u,v} : Finset Pt).card = 2 := by simp [hne]
  have hprotected := hp.2.2
  change (contactNeighbors (originalDefective X) x).card ≤ 1 at hprotected
  omega

/-- The exact local pair-gap hypothesis required by Hales's shell classification. -/
theorem protected_shell_distance_gap (X : Finset Pt)
    (hk : ∀ x ∈ X, contactDeg X x ≤ 12)
    (hgap : ∀ u ∈ X, contactDeg X u = 12 → ∀ v ∈ X, u ≠ v →
      dist u v = 1 ∨ (63/50 : ℝ) ≤ dist u v)
    (x : Pt) (hx : x ∈ originalProtected X) :
    ∀ u ∈ contactNeighbors X x, ∀ v ∈ contactNeighbors X x, u ≠ v →
      dist u v = 1 ∨ (63/50 : ℝ) ≤ dist u v := by
  intro u hu v hv hne
  have huX := (Finset.mem_filter.mp hu).1
  have hvX := (Finset.mem_filter.mp hv).1
  rcases protected_shell_pair_has_full_endpoint X hk x hx u v hu hv hne with hf | hf
  · exact hgap u huX hf v hvX hne
  · simpa only [dist_comm] using hgap v hvX hf u huX (Ne.symm hne)

/-- The constructed protected residual needs no separately supplied 13D hypothesis. -/
theorem exists_original_protected_residual (X : Finset Pt) (hX : UnitSeparated X)
    (hk : ∀ x ∈ X, contactDeg X x ≤ 12) :
    ∃ Y : Finset Pt, Y ⊆ X ∧ UnitSeparated Y ∧ ProtectedPeelsTo (originalProtected X) X Y ∧
      deficit Y ≤ deficit X ∧
      (X.card : ℝ)-14*deficit X+deficit Y ≤ ((Y ∩ originalProtected X).card : ℝ) ∧
      (X.card : ℝ)-14*deficit X+deficit Y ≤ (Y.card : ℝ) ∧
      ∀ x ∈ Y, 6 ≤ contactDeg Y x ∧ (contactDeg Y x = 6 → x ∈ originalProtected X) := by
  exact protected_peeling_thirteen_deficit_transfer X (originalProtected X) hX
    (original_unprotected_card_le_thirteen_deficit X hk)

#print axioms original_unprotected_card_le_thirteen_deficit
#print axioms exists_original_protected_residual_with_reserve
#print axioms protected_shell_distance_gap
#print axioms exists_original_protected_residual
end Erdos1084.Chain3D.PaperB
