import PaperBCompletion.GraphRotationEulerBound
import PaperBCompletion.ActualDartOrbits
import Mathlib.GroupTheory.Perm.Fin

/-! The combinatorial upper Euler bound for the ORIGINAL contact short graph
and its actual oriented-angle rotation. Local cyclicity is derived from the
constructed finite angle index equivalence, including valence one. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Classical
noncomputable section

private theorem permutation_sameCycle_map {D C : Type*} [Fintype D]
    (σ : Equiv.Perm D) (τ : Equiv.Perm C) (f : D→C)
    (hf : ∀d,f (σ d)=τ (f d)) {a b : D} (hab : σ.SameCycle a b) :
    τ.SameCycle (f a) (f b) := by
  have H (n : ℕ) (d : D) : f ((σ^n) d)=(τ^n) (f d) := by
    induction n with
    | zero=>rfl
    | succ n ih=>rw [pow_succ',Equiv.Perm.mul_apply,hf,ih,pow_succ',Equiv.Perm.mul_apply]
  obtain ⟨n,_,hn⟩ := hab.exists_pow_eq'
  exact ⟨(n:ℤ),by rw [zpow_natCast,←H,hn]⟩

private theorem finiteRotation_sameCycle {n : ℕ} (a b : Fin n) :
    (finRotate n).SameCycle a b := by
  cases n with
  | zero=>exact Fin.elim0 a
  | succ n=>
    cases n with
    | zero=>
        have h : a=b := Fin.ext (by omega)
        simpa only [h] using Equiv.Perm.SameCycle.refl (finRotate 1) b
    | succ n=>
        apply Equiv.Perm.IsCycle.sameCycle (isCycle_finRotate (n:=n))
        · exact Equiv.Perm.mem_support.mp (by simp only [support_finRotate,Finset.mem_univ])
        · exact Equiv.Perm.mem_support.mp (by simp only [support_finRotate,Finset.mem_univ])

theorem actualNeighborRotation_sameCycle {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (v w : ActualShortNeighbor u) :
    (actualNeighborRotation hX u).SameCycle v w := by
  let e := actualNeighborIndexEquiv hX u
  have H := permutation_sameCycle_map (finRotate (orientedIncidentAngleSet u).card)
    (actualNeighborRotation hX u) e.symm (by
      intro i
      apply e.injective
      rw [actualNeighborRotation_index]
      simp only [e,Equiv.apply_symm_apply])
    (finiteRotation_sameCycle (e v) (e w))
  simpa only [Equiv.symm_apply_apply] using H

theorem actualDartRotation_sameCycle_iff {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d e : ActualStarDart X o) :
    (actualDartRotation hX).SameCycle d e ↔ d.fst=e.fst := by
  constructor
  · intro h
    have H (n : ℕ) (d : ActualStarDart X o) : (((actualDartRotation hX)^n) d).fst=d.fst := by
      induction n with
      | zero=>rfl
      | succ n ih=>rw [pow_succ',Equiv.Perm.mul_apply];exact ih
    obtain ⟨n,_,hn⟩ := h.exists_pow_eq'
    rw [←hn,H]
  · intro h
    let u := d.fst
    let v : ActualShortNeighbor u := ⟨d.snd,d.adj⟩
    let w : ActualShortNeighbor u := ⟨e.snd,by dsimp only [u];rw [h];exact e.adj⟩
    let f : ActualShortNeighbor u→ActualStarDart X o := fun t=>⟨(u,t.val),t.property⟩
    have H := permutation_sameCycle_map (actualNeighborRotation hX u)
      (actualDartRotation hX) f (fun _=>rfl) (actualNeighborRotation_sameCycle hX u v w)
    have hv : f v=d := by apply SimpleGraph.Dart.ext;rfl
    have hw : f w=e := by apply SimpleGraph.Dart.ext;exact Prod.ext h rfl
    rwa [hv,hw] at H

/-- This inequality is DERIVED from the actual graph and original cyclic
angle orders. It is not a supplied planar or favorable facial condition. -/
theorem actual_rotation_euler_upper_bound {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) [Nontrivial (ContactStarVertex X o)]
    (hconn : (contactShortGraph X o).Connected) :
    Fintype.card (ContactStarVertex X o)+Fintype.card (ActualDartOrbit (o:=o) hX) ≤
      (contactShortGraph X o).edgeFinset.card+2 := by
  have hnoiso (u : ContactStarVertex X o) :
      ∃v:ContactStarVertex X o,(contactShortGraph X o).Adj u v := by
    obtain ⟨v,hvu⟩ := exists_ne u
    obtain ⟨p⟩ := hconn u v
    cases p with
    | nil=>exact False.elim (hvu rfl)
    | cons h p=>exact ⟨_,h⟩
  let u := Classical.choice hconn.nonempty
  obtain ⟨v,huv⟩ := hnoiso u
  let d : ActualStarDart X o := ⟨(u,v),huv⟩
  have H := graphRotation_euler_upper_bound (contactShortGraph X o)
    (actualDartRotation hX) (actualDartRotation_sameCycle_iff hX) hconn hnoiso d
  exact H

#print axioms actualNeighborRotation_sameCycle
#print axioms actualDartRotation_sameCycle_iff
#print axioms actual_rotation_euler_upper_bound
end
end Erdos1084.PaperBCompletion
