import Mathlib.Algebra.BigOperators.Field
import Chain3D.Statement
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-! Exact proof-body extraction from ExactContactCutLedger.
Only actual contact, charge, and disjoint-partition accounting are selected.
No virial calibration, sharp coefficient, or crystalline registration is imported. -/
namespace Erdos1084.Chain3D
open Finset BigOperators Classical

open Classical in
/-- The actual unit-contact neighbors of `x` in `X : Finset Pt`. -/
noncomputable def contactNeighbors (X : Finset Pt) (x : Pt) : Finset Pt :=
  X.filter (fun y => dist x y = 1)

/-- The actual unit-contact degree `deg_X(x)` in `X : Finset Pt`. -/
noncomputable def contactDeg (X : Finset Pt) (x : Pt) : ℕ :=
  (contactNeighbors X x).card

/-- Pointwise kissing charge `q_X(x) = (12 - deg_X(x)) / 2`. -/
noncomputable def kissingCharge (X : Finset Pt) (x : Pt) : ℝ :=
  (12 - (contactDeg X x : ℝ)) / 2

/-- No point in `ℝ³` is a unit-contact neighbor of itself (`dist x x = 0 ≠ 1`). -/
theorem not_mem_contactNeighbors_self (X : Finset Pt) (x : Pt) :
    x ∉ contactNeighbors X x := by
  classical
  simp [contactNeighbors]

/-- Symmetry of the Euclidean unit-contact relation on `X`. -/
theorem mem_contactNeighbors_comm {X : Finset Pt} {x y : Pt} (hx : x ∈ X) (hy : y ∈ X) :
    y ∈ contactNeighbors X x ↔ x ∈ contactNeighbors X y := by
  classical
  simp only [contactNeighbors, Finset.mem_filter, hx, hy, true_and]
  rw [dist_comm]

/-- Euclidean Handshake Bridge: `orderedContacts X` from `Chain3D.Statement` equals
the sum of `contactDeg X x` over `x ∈ X`. -/
theorem orderedContacts_eq_sum_contactDeg (X : Finset Pt) :
    orderedContacts X = ∑ x ∈ X, contactDeg X x := by
  classical
  simp only [orderedContacts, contactDeg, contactNeighbors, Finset.card_filter]
  rw [Finset.sum_product]

/-- Euclidean Kissing-Charge Representation of `deficit X`:
`deficit X = ∑ x ∈ X, kissingCharge X x`. -/
theorem deficit_eq_sum_kissingCharge (X : Finset Pt) :
    deficit X = ∑ x ∈ X, kissingCharge X x := by
  simp only [deficit, kissingCharge, orderedContacts_eq_sum_contactDeg, Nat.cast_sum]
  have h1 : (∑ x ∈ X, (12 - (contactDeg X x : ℝ)) / 2) =
      ∑ x ∈ X, ((6 : ℝ) - (contactDeg X x : ℝ) / 2) := by
    apply Finset.sum_congr rfl
    intro x _hx
    ring
  rw [h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div]
  ring

/-- Number of ordered unit contacts with first endpoint in `A` and second endpoint in `S`. -/
noncomputable def orderedCrossContacts (A S : Finset Pt) : ℕ :=
  ((A ×ˢ S).filter (fun p => dist p.1 p.2 = 1)).card

/-- Double-sum representation of `orderedCrossContacts A S`. -/
theorem orderedCrossContacts_cast_eq_sum (A S : Finset Pt) :
    (orderedCrossContacts A S : ℝ) =
      ∑ x ∈ A, ∑ y ∈ S, (if dist x y = 1 then (1 : ℝ) else 0) := by
  simp only [orderedCrossContacts, Finset.card_filter, Finset.sum_product, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- Symmetry of cross-contacts between `A` and `S` (`dist x y = dist y x`). -/
theorem orderedCrossContacts_comm (A S : Finset Pt) :
    (orderedCrossContacts S A : ℝ) = (orderedCrossContacts A S : ℝ) := by
  rw [orderedCrossContacts_cast_eq_sum, orderedCrossContacts_cast_eq_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _hx
  apply Finset.sum_congr rfl
  intro y _hy
  rw [dist_comm]

/-- Unconditional Euclidean Contact Partition Across `X = A ∪ S`:
For any disjoint partition `X = A ∪ S`,
`orderedContacts X = orderedContacts A + orderedContacts S + 2 * orderedCrossContacts A S`. -/
theorem orderedContacts_partition {X A S : Finset Pt}
    (hdisj : Disjoint A S) (hunion : A ∪ S = X) :
    (orderedContacts X : ℝ) =
      (orderedContacts A : ℝ) + (orderedContacts S : ℝ) + 2 * (orderedCrossContacts A S : ℝ) := by
  have hcard : ∀ U : Finset Pt, (orderedContacts U : ℝ) =
      ∑ x ∈ U, ∑ y ∈ U, (if dist x y = 1 then (1 : ℝ) else 0) := by
    intro U
    simp only [orderedContacts, Finset.card_filter, Finset.sum_product, Nat.cast_sum,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hcard X, hcard A, hcard S, ← hunion, Finset.sum_union hdisj]
  have hA : (∑ x ∈ A, ∑ y ∈ A ∪ S, (if dist x y = 1 then (1 : ℝ) else 0)) =
      (∑ x ∈ A, ∑ y ∈ A, (if dist x y = 1 then (1 : ℝ) else 0)) +
      (orderedCrossContacts A S : ℝ) := by
    rw [orderedCrossContacts_cast_eq_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _hx
    exact Finset.sum_union hdisj
  have hS : (∑ x ∈ S, ∑ y ∈ A ∪ S, (if dist x y = 1 then (1 : ℝ) else 0)) =
      (orderedCrossContacts S A : ℝ) +
      (∑ x ∈ S, ∑ y ∈ S, (if dist x y = 1 then (1 : ℝ) else 0)) := by
    rw [orderedCrossContacts_cast_eq_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _hx
    exact Finset.sum_union hdisj
  have hcomm := orderedCrossContacts_comm A S
  linarith [hA, hS, hcomm]

/-- Unconditional Euclidean Deficit Partition Identity Across `X = A ∪ S`:
For any disjoint partition `X = A ∪ S`,
`deficit X = deficit A + (6 * |S| - orderedContacts S / 2 - orderedCrossContacts A S)`. -/
theorem euclidean_deficit_core_skin_partition {X A S : Finset Pt}
    (hdisj : Disjoint A S) (hunion : A ∪ S = X) :
    deficit X = deficit A +
      (6 * (S.card : ℝ) - (orderedContacts S : ℝ) / 2 - (orderedCrossContacts A S : ℝ)) := by
  have hcard : (X.card : ℝ) = (A.card : ℝ) + (S.card : ℝ) := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
  have hcontacts := orderedContacts_partition hdisj hunion
  simp only [deficit]
  linarith [hcard, hcontacts]


#print axioms orderedContacts_eq_sum_contactDeg
#print axioms deficit_eq_sum_kissingCharge
#print axioms orderedContacts_partition
#print axioms euclidean_deficit_core_skin_partition
end Erdos1084.Chain3D
