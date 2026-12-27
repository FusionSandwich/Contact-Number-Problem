import Chain3D.PaperBProtectedCount
import Mathlib.Tactic.Abel

/-!
# Exact local use of the published Hales weighted-neighbour input

At contact distance one, Hales's h0=1.26 weight is (63-50d)/13 on
1<=d<=63/50. The annular inequality is an explicit external hypothesis,
not an axiom or a theorem proved by this file. From that one input we derive
the degree cap, the full-site gap, the protected count and the exact twelve-
point radius-two shell hypotheses used by the external local classification.
-/

namespace Erdos1084.Chain3D.PaperB

open Finset BigOperators Classical

noncomputable def halesWeight (d : ℝ) : ℝ := (63-50*d)/13

noncomputable def originalAnnulus (X : Finset Pt) (x : Pt) : Finset Pt :=
  X.filter (fun y => 1 ≤ dist x y ∧ dist x y ≤ (63/50 : ℝ))

def HalesAnnularBound (X : Finset Pt) : Prop :=
  ∀ x ∈ X, (∑ y ∈ originalAnnulus X x, halesWeight (dist x y)) ≤ 12

@[simp] theorem halesWeight_one : halesWeight 1 = 1 := by norm_num [halesWeight]

theorem halesWeight_nonneg {d : ℝ} (hd : d ≤ 63/50) : 0 ≤ halesWeight d := by
  unfold halesWeight
  linarith

theorem original_contacts_in_annulus (X : Finset Pt) (x : Pt) :
    contactNeighbors X x ⊆ originalAnnulus X x := by
  intro y hy
  rcases Finset.mem_filter.mp hy with ⟨hyX,hd⟩
  apply Finset.mem_filter.mpr
  refine ⟨hyX,?_⟩
  rw [hd]
  norm_num

theorem original_contact_weight_sum (X : Finset Pt) (x : Pt) :
    (∑ y ∈ contactNeighbors X x, halesWeight (dist x y)) = (contactDeg X x : ℝ) := by
  calc (∑ y ∈ contactNeighbors X x, halesWeight (dist x y)) =
       ∑ _y ∈ contactNeighbors X x, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro y hy
        rw [(Finset.mem_filter.mp hy).2,halesWeight_one]
       _ = _ := by simp [contactDeg]

theorem original_degree_cap_from_hales (X : Finset Pt) (hH : HalesAnnularBound X) :
    ∀ x ∈ X, contactDeg X x ≤ 12 := by
  intro x hx
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (original_contacts_in_annulus X x)
    (fun y hy _hn => halesWeight_nonneg (Finset.mem_filter.mp hy).2.2)
  rw [original_contact_weight_sum] at hs
  have hh := hH x hx
  have hd : (contactDeg X x : ℝ) ≤ 12 := le_trans hs hh
  exact_mod_cast hd

/-- An extra centre in the open forbidden annulus contradicts the same weight sum. -/
theorem original_full_site_gap_from_hales (X : Finset Pt) (hX : UnitSeparated X)
    (hH : HalesAnnularBound X) :
    ∀ x ∈ X, contactDeg X x = 12 → ∀ y ∈ X, x ≠ y →
      dist x y = 1 ∨ (63/50 : ℝ) ≤ dist x y := by
  intro x hx hfull y hy hne
  by_cases hunit : dist x y = 1
  · exact Or.inl hunit
  · right
    by_contra hfar
    have hd : dist x y < (63/50 : ℝ) := lt_of_not_ge hfar
    have hsep := hX x hx y hy hne
    have hyA : y ∈ originalAnnulus X x := Finset.mem_filter.mpr ⟨hy,hsep,le_of_lt hd⟩
    have hyN : y ∉ contactNeighbors X x := by simp [contactNeighbors,hunit]
    have hsub : insert y (contactNeighbors X x) ⊆ originalAnnulus X x :=
      Finset.insert_subset hyA (original_contacts_in_annulus X x)
    have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun z hz _hn => halesWeight_nonneg (Finset.mem_filter.mp hz).2.2)
    rw [Finset.sum_insert hyN,original_contact_weight_sum,hfull] at hs
    have hh := hH x hx
    have hw : 0 < halesWeight (dist x y) := by unfold halesWeight; linarith
    norm_num at hs
    linarith

theorem original_protected_shell_gap_from_hales (X : Finset Pt) (hX : UnitSeparated X)
    (hH : HalesAnnularBound X) (x : Pt) (hx : x ∈ originalProtected X) :
    ∀ u ∈ contactNeighbors X x, ∀ v ∈ contactNeighbors X x, u ≠ v →
      dist u v = 1 ∨ (63/50 : ℝ) ≤ dist u v := by
  exact protected_shell_distance_gap X (original_degree_cap_from_hales X hH)
    (original_full_site_gap_from_hales X hX hH) x hx

noncomputable def originalClassificationShell (X : Finset Pt) (x : Pt) : Finset Pt :=
  (contactNeighbors X x).image (fun u => (2 : ℝ) • (u-x))

theorem classification_shell_scaled_distance (x u v : Pt) :
    dist ((2 : ℝ) • (u-x)) ((2 : ℝ) • (v-x)) = 2*dist u v := by
  have he : (u-x)-(v-x) = u-v := by abel
  rw [dist_eq_norm,← smul_sub,he,norm_smul,Real.norm_eq_abs]
  norm_num
  rw [dist_eq_norm]

/-- All hypotheses of Hales's local radius-two shell class are produced explicitly.
No FCC/HCP classification conclusion is assumed or proved in this theorem. -/
theorem original_protected_classification_hypotheses (X : Finset Pt)
    (hX : UnitSeparated X) (hH : HalesAnnularBound X)
    (x : Pt) (hx : x ∈ originalProtected X) :
    (originalClassificationShell X x).card = 12 ∧
      (∀ p ∈ originalClassificationShell X x, ‖p‖ = 2) ∧
      ∀ p ∈ originalClassificationShell X x, ∀ q ∈ originalClassificationShell X x,
        p ≠ q → dist p q = 2 ∨ (63/25 : ℝ) ≤ dist p q := by
  have hinj : Function.Injective (fun u : Pt => (2 : ℝ) • (u-x)) := by
    intro u v he
    change (2 : ℝ) • (u-x) = (2 : ℝ) • (v-x) at he
    have hd : dist ((2 : ℝ) • (u-x)) ((2 : ℝ) • (v-x)) = 0 := by rw [he]; simp
    rw [classification_shell_scaled_distance] at hd
    have hz : dist u v = 0 := by linarith
    exact dist_eq_zero.mp hz
  constructor
  · rw [originalClassificationShell,Finset.card_image_of_injective _ hinj]
    exact ((mem_originalProtected X x).mp hx).2.1
  · constructor
    · intro p hp
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
      have hd := (Finset.mem_filter.mp hu).2
      have hn : ‖u-x‖ = 1 := by rw [← dist_eq_norm,dist_comm]; exact hd
      rw [norm_smul,hn]
      norm_num
    · intro p hp q hq hne
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hq
      have huv : u ≠ v := by intro he; exact hne (congrArg (fun z : Pt => (2 : ℝ) • (z-x)) he)
      have hg := original_protected_shell_gap_from_hales X hX hH x hx u hu v hv huv
      rw [classification_shell_scaled_distance]
      rcases hg with h | h
      · exact Or.inl (by rw [h]; norm_num)
      · exact Or.inr (by linarith)

theorem original_unprotected_bound_from_hales (X : Finset Pt) (hH : HalesAnnularBound X) :
    ((X \ originalProtected X).card : ℝ) ≤ 13*deficit X := by
  exact original_unprotected_card_le_thirteen_deficit X (original_degree_cap_from_hales X hH)

/-- One published local-weight input now supplies the original count and the
constructive terminal reduction, with neither an independent 13D nor degree-cap premise. -/
theorem original_protected_residual_from_hales (X : Finset Pt) (hX : UnitSeparated X)
    (hH : HalesAnnularBound X) :
    ∃ Y : Finset Pt, Y ⊆ X ∧ UnitSeparated Y ∧ ProtectedPeelsTo (originalProtected X) X Y ∧
      deficit Y ≤ deficit X ∧
      (X.card : ℝ)-14*deficit X+deficit Y ≤ ((Y ∩ originalProtected X).card : ℝ) ∧
      (X.card : ℝ)-14*deficit X+deficit Y ≤ (Y.card : ℝ) ∧
      ∀ x ∈ Y, 6 ≤ contactDeg Y x ∧ (contactDeg Y x = 6 → x ∈ originalProtected X) := by
  exact exists_original_protected_residual X hX (original_degree_cap_from_hales X hH)

/-- Exact rational form of L(h)=(h0-h)/(h0-1), h0=1.26. -/
theorem halesWeight_eq_published (d : ℝ) :
    halesWeight d = ((63/50 : ℝ)-d)/((63/50 : ℝ)-1) := by
  unfold halesWeight
  ring

/-- The literal finite-packing statement of the external Hales Lemma 1,
at unit ball radius and centre separation two. This is a declared proposition,
not an axiom or an internally proved published theorem. -/
def PublishedHalesWeightedBound : Prop :=
  ∀ V : Finset Pt,
    (∀ u ∈ V, ∀ v ∈ V, u ≠ v → (2 : ℝ) ≤ dist u v) →
    (∀ v ∈ V, (2 : ℝ) ≤ ‖v‖ ∧ ‖v‖ ≤ (63/25 : ℝ)) →
    (∑ v ∈ V, halesWeight (‖v‖/2)) ≤ 12

theorem classification_shell_scaled_norm (x u : Pt) :
    ‖(2 : ℝ) • (u-x)‖ = 2*dist x u := by
  have he : ‖u-x‖ = dist x u := by rw [dist_comm,dist_eq_norm]
  rw [norm_smul,he]
  norm_num

/-- Formal normalization and hypothesis matching: every original annulus is
translated and scaled into precisely the published finite-packing class. -/
theorem original_annular_bound_from_published (hpub : PublishedHalesWeightedBound)
    (X : Finset Pt) (hX : UnitSeparated X) : HalesAnnularBound X := by
  intro x _hx
  let A := originalAnnulus X x
  let V := A.image (fun u => (2 : ℝ) • (u-x))
  have hinj : Function.Injective (fun u : Pt => (2 : ℝ) • (u-x)) := by
    intro u v he
    change (2 : ℝ) • (u-x) = (2 : ℝ) • (v-x) at he
    have hd : dist ((2 : ℝ) • (u-x)) ((2 : ℝ) • (v-x)) = 0 := by rw [he]; simp
    rw [classification_shell_scaled_distance] at hd
    exact dist_eq_zero.mp (by linarith)
  have hsep : ∀ p ∈ V, ∀ q ∈ V, p ≠ q → (2 : ℝ) ≤ dist p q := by
    intro p hp q hq hne
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hq
    have huv : u ≠ v := by intro he; exact hne (congrArg (fun z : Pt => (2 : ℝ) • (z-x)) he)
    have huX := (Finset.mem_filter.mp hu).1
    have hvX := (Finset.mem_filter.mp hv).1
    have hd := hX u huX v hvX huv
    rw [classification_shell_scaled_distance]
    linarith
  have hnorm : ∀ p ∈ V, (2 : ℝ) ≤ ‖p‖ ∧ ‖p‖ ≤ (63/25 : ℝ) := by
    intro p hp
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
    have hd := (Finset.mem_filter.mp hu).2
    rw [classification_shell_scaled_norm]
    constructor <;> linarith
  have hs := hpub V hsep hnorm
  dsimp only [V] at hs
  rw [Finset.sum_image (fun u _hu v _hv he => hinj he)] at hs
  calc (∑ u ∈ originalAnnulus X x, halesWeight (dist x u)) =
       ∑ u ∈ A, halesWeight (‖(2 : ℝ) • (u-x)‖/2) := by
        apply Finset.sum_congr rfl
        intro u _hu
        rw [classification_shell_scaled_norm]
        congr 1
        ring
       _ ≤ 12 := hs

/-- The actual original residual, including the retained-site correction, from
the single precisely normalized published-weight input. -/
theorem original_protected_residual_from_published (hpub : PublishedHalesWeightedBound)
    (X : Finset Pt) (hX : UnitSeparated X) :
    ∃ Y : Finset Pt, Y ⊆ X ∧ UnitSeparated Y ∧ ProtectedPeelsTo (originalProtected X) X Y ∧
      deficit Y ≤ deficit X ∧
      (X.card : ℝ)-14*deficit X+deficit Y+originalProtectionReserve X ≤
        ((Y ∩ originalProtected X).card : ℝ) ∧
      (X.card : ℝ)-14*deficit X+deficit Y+originalProtectionReserve X ≤ (Y.card : ℝ) ∧
      ∀ x ∈ Y, 6 ≤ contactDeg Y x ∧ (contactDeg Y x = 6 → x ∈ originalProtected X) := by
  have hH := original_annular_bound_from_published hpub X hX
  exact exists_original_protected_residual_with_reserve X hX (original_degree_cap_from_hales X hH)

#print axioms original_annular_bound_from_published
#print axioms original_protected_classification_hypotheses
#print axioms original_protected_residual_from_published
end Erdos1084.Chain3D.PaperB
