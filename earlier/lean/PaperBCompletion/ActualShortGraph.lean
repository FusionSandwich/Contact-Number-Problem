import Chain3D.PaperBGeometry
import Chain3D.PaperBContactLedger
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Card

/-!
# The short graph constructed from an actual packing

Vertices are precisely original unit-contact neighbours. Their rays and graph
edges are constructed, not supplied as an admitted spherical graph. Noncrossing
and cap coverage below reuse the actual Euclidean geometry.
The facial-walk/rotation system and its measure decomposition remain separate.
-/
namespace Erdos1084.PaperBCompletion

open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace

noncomputable section

noncomputable def contactStarSites (X : Finset Pt) (o : Pt) : Finset Pt := by
  classical
  exact X.filter (fun u => dist u o = 1)

theorem contactStarSites_eq_neighbors (X : Finset Pt) (o : Pt) :
    contactStarSites X o = contactNeighbors X o := by
  classical
  ext u
  simp only [contactStarSites, contactNeighbors, Finset.mem_filter, dist_comm]

abbrev ContactStarVertex (X : Finset Pt) (o : Pt) :=
  {u : Pt // u ∈ contactStarSites X o}

theorem contactStarVertex_card (X : Finset Pt) (o : Pt) :
    Fintype.card (ContactStarVertex X o) = contactDeg X o := by
  classical
  change Fintype.card (contactStarSites X o) = (contactNeighbors X o).card
  rw [Fintype.card_coe, contactStarSites_eq_neighbors]

def contactStarRay {X : Finset Pt} {o : Pt} (u : ContactStarVertex X o) : Pt :=
  u.1 - o

theorem contactStarVertex_mem {X : Finset Pt} {o : Pt}
    (u : ContactStarVertex X o) : u.1 ∈ X := by
  classical
  have H := u.2
  change u.1 ∈ X.filter (fun v => dist v o = 1) at H
  exact (Finset.mem_filter.mp H).1

theorem contactStarVertex_dist {X : Finset Pt} {o : Pt}
    (u : ContactStarVertex X o) : dist u.1 o = 1 := by
  classical
  have H := u.2
  change u.1 ∈ X.filter (fun v => dist v o = 1) at H
  exact (Finset.mem_filter.mp H).2

theorem contactStarRay_norm {X : Finset Pt} {o : Pt}
    (u : ContactStarVertex X o) : ‖contactStarRay u‖ = 1 := by
  simpa only [contactStarRay, dist_eq_norm] using contactStarVertex_dist u

theorem contactStarRay_injective (X : Finset Pt) (o : Pt) :
    Function.Injective (@contactStarRay X o) := by
  intro u v h
  apply Subtype.ext
  have H := congrArg (fun p : Pt => p + o) h
  simpa only [contactStarRay, sub_add_cancel] using H

theorem contactStarRay_inner_le_half {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u v : ContactStarVertex X o) (huv : u ≠ v) :
    ⟪contactStarRay u, contactStarRay v⟫ ≤ (1/2 : ℝ) := by
  apply original_contact_directions_inner_le_half X hX o u.1 v.1
    (contactStarVertex_mem u) (contactStarVertex_mem v)
  · intro h
    exact huv (Subtype.ext h)
  · exact contactStarVertex_dist u
  · exact contactStarVertex_dist v

def contactShortGraph (X : Finset Pt) (o : Pt) :
    SimpleGraph (ContactStarVertex X o) where
  Adj u v := u ≠ v ∧ (1/3 : ℝ) < ⟪contactStarRay u, contactStarRay v⟫
  symm := by
    constructor
    intro u v h
    refine ⟨Ne.symm h.1, ?_⟩
    rw [real_inner_comm]
    exact h.2
  loopless := by
    constructor
    intro u h
    exact h.1 rfl

def contactShortArc {X : Finset Pt} {o : Pt}
    (u v : ContactStarVertex X o) : Set Pt :=
  minorArc (contactStarRay u) (contactStarRay v)

/-- All nonincident edges of the graph constructed from X are disjoint. -/
theorem actual_contact_edges_noncrossing {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u v a b : ContactStarVertex X o)
    (huv : (contactShortGraph X o).Adj u v)
    (hab : (contactShortGraph X o).Adj a b)
    (hua : u ≠ a) (hub : u ≠ b) (hva : v ≠ a) (hvb : v ≠ b) :
    Disjoint (contactShortArc u v) (contactShortArc a b) := by
  exact nonincident_short_arcs_disjoint
    (contactStarRay u) (contactStarRay v) (contactStarRay a) (contactStarRay b)
    (contactStarRay_norm u) (contactStarRay_norm v)
    (contactStarRay_norm a) (contactStarRay_norm b)
    (le_of_lt huv.2) (le_of_lt hab.2)
    (contactStarRay_inner_le_half hX u a hua)
    (contactStarRay_inner_le_half hX u b hub)
    (contactStarRay_inner_le_half hX v a hva)
    (contactStarRay_inner_le_half hX v b hvb)

/-- An actual nonincident vertex's physical cap misses every short arc. -/
theorem actual_nonincident_physical_cap_clearance {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u v z : ContactStarVertex X o)
    (huv : (contactShortGraph X o).Adj u v)
    (hzu : z ≠ u) (hzv : z ≠ v)
    (p : Pt) (hp : p ∈ contactShortArc u v) :
    (158731/100000 : ℝ) * ⟪contactStarRay z,p⟫ < 1 := by
  exact nonincident_arc_physical_cap_exclusion
    (contactStarRay z) (contactStarRay u) (contactStarRay v)
    (contactStarRay_norm u) (contactStarRay_norm v) (le_of_lt huv.2)
    (contactStarRay_inner_le_half hX z u hzu)
    (contactStarRay_inner_le_half hX z v hzv) p hp

/-- Actual edge coverage at the exact R threshold, without a sampled direction. -/
theorem actual_short_edge_R_coverage {X : Finset Pt} {o : Pt}
    (u v : ContactStarVertex X o) (huv : (contactShortGraph X o).Adj u v)
    (p : Pt) (hp : p ∈ contactShortArc u v) :
    Real.sqrt (2/3) ≤ ⟪contactStarRay u,p⟫ ∨
      Real.sqrt (2/3) ≤ ⟪contactStarRay v,p⟫ := by
  exact short_arc_R_coverage (contactStarRay u) (contactStarRay v)
    (contactStarRay_norm u) (contactStarRay_norm v) (le_of_lt huv.2) p hp

/-- Every actual minor triangular cycle is covered by the physical alpha caps. -/
theorem actual_short_triangle_physical_coverage {X : Finset Pt} {o : Pt}
    (u v w : ContactStarVertex X o)
    (huv : (contactShortGraph X o).Adj u v)
    (huw : (contactShortGraph X o).Adj u w)
    (hvw : (contactShortGraph X o).Adj v w)
    (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : 0 < a+b+c) :
    let p := rayPoint (a • contactStarRay u+b • contactStarRay v+c • contactStarRay w)
    1 < (158731/100000 : ℝ)*⟪contactStarRay u,p⟫ ∨
      1 < (158731/100000 : ℝ)*⟪contactStarRay v,p⟫ ∨
      1 < (158731/100000 : ℝ)*⟪contactStarRay w,p⟫ := by
  exact short_triangle_physical_cap_coverage
    (contactStarRay u) (contactStarRay v) (contactStarRay w)
    (contactStarRay_norm u) (contactStarRay_norm v) (contactStarRay_norm w)
    (le_of_lt huv.2) (le_of_lt huw.2) (le_of_lt hvw.2) a b c ha hb hc hs

#print axioms actual_contact_edges_noncrossing
#print axioms actual_nonincident_physical_cap_clearance
#print axioms actual_short_edge_R_coverage
#print axioms actual_short_triangle_physical_coverage

end
end Erdos1084.PaperBCompletion
