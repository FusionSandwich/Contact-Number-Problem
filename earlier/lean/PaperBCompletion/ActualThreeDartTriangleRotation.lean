import PaperBCompletion.ActualShortTriangleRegionsCornerRegistration
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! Pure original-rotation consequences used to distinguish a bounded short
triangle from the opposite three-dart cycle. No facial realization assumed. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped RealInnerProductSpace BigOperators
noncomputable section

theorem threeDart_index_rotation {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (i : DartAngleIndex u) :
    actualNeighborRotation hX u ((actualNeighborIndexEquiv hX u).symm i)=
      (actualNeighborIndexEquiv hX u).symm (dartNextAngleIndex i) := by
  apply (actualNeighborIndexEquiv hX u).injective
  rw [actualNeighborRotation_index,Equiv.apply_symm_apply,Equiv.apply_symm_apply,
    dartNextAngleIndex_eq_finRotate]

theorem threeDart_bounded_corner_transition {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) :
    (actualNeighborRotation hX t.a ⟨t.b,t.ab⟩=⟨t.c,t.ac⟩ ∧
      actualCyclicSectorRegion hX t.a (actualNeighborIndexEquiv hX t.a ⟨t.b,t.ab⟩)=actualShortTriangleFace hX t) ∨
    (actualNeighborRotation hX t.a ⟨t.c,t.ac⟩=⟨t.b,t.ab⟩ ∧
      actualCyclicSectorRegion hX t.a (actualNeighborIndexEquiv hX t.a ⟨t.c,t.ac⟩)=actualShortTriangleFace hX t) := by
  obtain ⟨i,hi⟩ := actualShortTriangle_corner_cyclic_sector_exists hX t
  have H := threeDart_index_rotation hX t.a i
  obtain h|h := actualShortTriangle_gap_endpoint_pair hX t i hi
  · have h0 : (actualNeighborIndexEquiv hX t.a).symm i=⟨t.b,t.ab⟩ := Subtype.ext h.1
    have h1 : (actualNeighborIndexEquiv hX t.a).symm (dartNextAngleIndex i)=⟨t.c,t.ac⟩ := Subtype.ext h.2
    have hind := congrArg (actualNeighborIndexEquiv hX t.a) h0
    simp only [Equiv.apply_symm_apply] at hind
    exact Or.inl ⟨by rwa [h0,h1] at H,by rwa [←hind]⟩
  · have h0 : (actualNeighborIndexEquiv hX t.a).symm i=⟨t.c,t.ac⟩ := Subtype.ext h.1
    have h1 : (actualNeighborIndexEquiv hX t.a).symm (dartNextAngleIndex i)=⟨t.b,t.ab⟩ := Subtype.ext h.2
    have hind := congrArg (actualNeighborIndexEquiv hX t.a) h0
    simp only [Equiv.apply_symm_apply] at hind
    exact Or.inr ⟨by rwa [h0,h1] at H,by rwa [←hind]⟩

theorem threeDart_exterior_opposite_transition {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o)
    (hne : actualCyclicSectorRegion hX t.a (actualNeighborIndexEquiv hX t.a ⟨t.c,t.ac⟩)≠actualShortTriangleFace hX t) :
    actualNeighborRotation hX t.a ⟨t.b,t.ab⟩=⟨t.c,t.ac⟩ := by
  obtain h|h := threeDart_bounded_corner_transition hX t
  · exact h.1
  · exact False.elim (hne h.2)

private theorem threeDart_next_two_cycle_card {n : ℕ} (i j : Fin n) (hne : i≠j)
    (hij : dartNextAngleIndex i=j) (hji : dartNextAngleIndex j=i) : n=2 := by
  have hi0 := i.isLt
  have hj0 := j.isLt
  have H := congrArg Fin.val hij
  have K := congrArg Fin.val hji
  by_cases hi : i.val+1<n
  · by_cases hj : j.val+1<n
    · simp only [dartNextAngleIndex,dif_pos hi,dif_pos hj] at H K
      omega
    · simp only [dartNextAngleIndex,dif_pos hi,dif_neg hj] at H K
      omega
  · by_cases hj : j.val+1<n
    · simp only [dartNextAngleIndex,dif_neg hi,dif_pos hj] at H K
      omega
    · simp only [dartNextAngleIndex,dif_neg hi,dif_neg hj] at H K
      exact False.elim (hne (Fin.ext (by omega)))

/-- Two opposite transitions in the actual full cyclic permutation force
there to be no third original neighbour. -/
theorem threeDart_two_rotation_exhausts {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (v w : ActualShortNeighbor u)
    (hvw : v≠w) (hvwrot : actualNeighborRotation hX u v=w)
    (hwvrot : actualNeighborRotation hX u w=v) :
    ∀z : ActualShortNeighbor u,z=v ∨ z=w := by
  let i := actualNeighborIndexEquiv hX u v
  let j := actualNeighborIndexEquiv hX u w
  have hij : dartNextAngleIndex i=j := by
    have H := actualNeighborRotation_index hX u v
    rw [hvwrot,←dartNextAngleIndex_eq_finRotate] at H
    exact H.symm
  have hji : dartNextAngleIndex j=i := by
    have H := actualNeighborRotation_index hX u w
    rw [hwvrot,←dartNextAngleIndex_eq_finRotate] at H
    exact H.symm
  have hne : i≠j := fun h=>hvw ((actualNeighborIndexEquiv hX u).injective h)
  have hn := threeDart_next_two_cycle_card i j hne hij hji
  intro z
  let k := actualNeighborIndexEquiv hX u z
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  have hvals : i.val≠j.val := fun h=>hne (Fin.ext h)
  have he : k=i ∨ k=j := by
    have H : k.val=i.val ∨ k.val=j.val := by omega
    exact H.elim (fun h=>Or.inl (Fin.ext h)) (fun h=>Or.inr (Fin.ext h))
  exact he.elim (fun h=>Or.inl ((actualNeighborIndexEquiv hX u).injective h))
    (fun h=>Or.inr ((actualNeighborIndexEquiv hX u).injective h))

/-- General finite-graph closure, used only after all original neighbour
sets at the three actual nodes have been proved exhausted. -/
theorem threeDart_connected_closed_triple_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected) (a b c : V)
    (hclosed : ∀v : V,v=a ∨ v=b ∨ v=c → ∀w : V,G.Adj v w → w=a ∨ w=b ∨ w=c) :
    Fintype.card V≤3 := by
  have hwalk : ∀{v w : V},G.Walk v w → (v=a ∨ v=b ∨ v=c) → (w=a ∨ w=b ∨ w=c) := by
    intro v w p
    induction p with
    | nil=>exact id
    | @cons v z w hvz p ih=>
      intro hv
      exact ih (hclosed v hv z hvz)
  have hall (v : V) : v=a ∨ v=b ∨ v=c := by
    obtain ⟨p⟩ := hconn a v
    exact hwalk p (Or.inl rfl)
  have hs : (Finset.univ : Finset V)⊆{a,b,c} := by
    intro v _
    rcases hall v with rfl|rfl|rfl <;> simp
  have H := Finset.card_le_card hs
  have hcap : ({a,b,c} : Finset V).card≤3 := by
    calc
      _≤({b,c} : Finset V).card+1 := Finset.card_insert_le _ _
      _≤(({c} : Finset V).card+1)+1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _=3 := by simp
  have hfirst : Fintype.card V≤({a,b,c} : Finset V).card := by simpa only [Finset.card_univ] using H
  exact hfirst.trans hcap

#print axioms threeDart_bounded_corner_transition
#print axioms threeDart_exterior_opposite_transition
#print axioms threeDart_two_rotation_exhausts
#print axioms threeDart_connected_closed_triple_card_le
end
end Erdos1084.PaperBCompletion
