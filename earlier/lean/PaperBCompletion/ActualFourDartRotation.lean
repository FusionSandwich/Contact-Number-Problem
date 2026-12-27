import PaperBCompletion.ActualFourDartPeriod

/-! A closed set of a genuine full neighbour cycle exhausts that cycle.
Repeated entries are allowed; these are finite rotation facts, not a face
or geometric admission premise. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem fourDart_sameCycle_mem_closed {A : Type*} [Fintype A] [DecidableEq A]
    (σ : Equiv.Perm A) (S : Finset A) (a : A) (ha : a∈S)
    (hclosed : ∀b∈S,σ b∈S) (b : A) (hab : σ.SameCycle a b) : b∈S := by
  have H (n : ℕ) : (σ^n) a∈S := by
    induction n with
    | zero=>simpa only [pow_zero,Equiv.Perm.one_apply] using ha
    | succ n ih=>
      rw [pow_succ',Equiv.Perm.mul_apply]
      exact hclosed _ ih
  obtain ⟨n,_,he⟩ := hab.exists_pow_eq'
  rw [←he]
  exact H n

theorem fourDart_neighbor_two_cycle_exhausts {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (v w : ActualShortNeighbor u)
    (hv : actualNeighborRotation hX u v=w) (hw : actualNeighborRotation hX u w=v) :
    ∀z : ActualShortNeighbor u,z=v ∨ z=w := by
  classical
  intro z
  have H := fourDart_sameCycle_mem_closed (actualNeighborRotation hX u) {v,w} v (by simp)
    (by intro b hb
        simp only [Finset.mem_insert,Finset.mem_singleton] at hb
        rcases hb with rfl|rfl
        · rw [hv];simp
        · rw [hw];simp) z
    (actualNeighborRotation_sameCycle hX u v z)
  simpa only [Finset.mem_insert,Finset.mem_singleton] using H

theorem fourDart_neighbor_three_cycle_exhausts {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (v w z : ActualShortNeighbor u)
    (hv : actualNeighborRotation hX u v=w) (hw : actualNeighborRotation hX u w=z)
    (hz : actualNeighborRotation hX u z=v) :
    ∀q : ActualShortNeighbor u,q=v ∨ q=w ∨ q=z := by
  classical
  intro q
  have H := fourDart_sameCycle_mem_closed (actualNeighborRotation hX u) {v,w,z} v (by simp)
    (by intro b hb
        simp only [Finset.mem_insert,Finset.mem_singleton] at hb
        rcases hb with rfl|rfl|rfl
        · rw [hv];simp
        · rw [hw];simp
        · rw [hz];simp) q (actualNeighborRotation_sameCycle hX u v q)
  simpa only [Finset.mem_insert,Finset.mem_singleton] using H

theorem fourDart_rotation_two_darts_exhausts {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d e : ActualStarDart X o) (hfst : d.fst=e.fst)
    (hd : actualDartRotation hX d=e) (he : actualDartRotation hX e=d) :
    ∀w : ActualShortNeighbor d.fst,w.val=d.snd ∨ w.val=e.snd := by
  classical
  rcases d with ⟨⟨a,b⟩,hab⟩
  rcases e with ⟨⟨c,d⟩,hcd⟩
  change a=c at hfst
  subst c
  let v : ActualShortNeighbor a := ⟨b,hab⟩
  let z : ActualShortNeighbor a := ⟨d,hcd⟩
  have hv : actualNeighborRotation hX a v=z := by
    apply Subtype.ext
    exact congrArg (fun q : ActualStarDart X o=>q.snd) hd
  have hz : actualNeighborRotation hX a z=v := by
    apply Subtype.ext
    exact congrArg (fun q : ActualStarDart X o=>q.snd) he
  intro w
  exact (fourDart_neighbor_two_cycle_exhausts hX a v z hv hz w).elim
    (fun h=>Or.inl (congrArg Subtype.val h)) (fun h=>Or.inr (congrArg Subtype.val h))

#print axioms fourDart_sameCycle_mem_closed
#print axioms fourDart_neighbor_two_cycle_exhausts
#print axioms fourDart_neighbor_three_cycle_exhausts
#print axioms fourDart_rotation_two_darts_exhausts
end
end Erdos1084.PaperBCompletion
