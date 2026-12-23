import PaperBCompletion.PermutationEulerConnected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! A combinatorial upper Euler bound for finite connected graphs equipped
with cyclic dart orders at their vertices. No geometric embedding or face
bijection is a premise or conclusion. -/
namespace Erdos1084.PaperBCompletion
open Module Classical
noncomputable section
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def graphDartReverse : Equiv.Perm G.Dart where
  toFun := SimpleGraph.Dart.symm
  invFun := SimpleGraph.Dart.symm
  left_inv := SimpleGraph.Dart.symm_symm
  right_inv := SimpleGraph.Dart.symm_symm

private theorem invariant_sameCycle {D C : Type*} [Fintype D]
    (σ : Equiv.Perm D) (f : D→C) (hf : ∀d,f (σ d)=f d)
    {a b : D} (hab : σ.SameCycle a b) : f a=f b := by
  have H (n : ℕ) (d : D) : f ((σ^n) d)=f d := by
    induction n with
    | zero=>rfl
    | succ n ih=>rw [pow_succ',Equiv.Perm.mul_apply,hf,ih]
  obtain ⟨n,_,hn⟩ := hab.exists_pow_eq'
  rw [←hn,H]

def graphReverseCycleToEdge : FullPermutationCycle (graphDartReverse G)→G.edgeSet :=
  Quotient.lift (fun d=>⟨d.edge,d.edge_mem⟩) (by
    intro a b hab
    apply Subtype.ext
    exact invariant_sameCycle (graphDartReverse G) (fun d=>d.edge)
      (fun d=>d.edge_symm) hab)

theorem graphReverseCycleToEdge_bijective : Function.Bijective (graphReverseCycleToEdge G) := by
  constructor
  · intro q r
    refine Quotient.inductionOn₂ q r ?_
    intro d e h
    have he : d.edge=e.edge := congrArg Subtype.val h
    apply Quotient.sound
    rcases (SimpleGraph.dart_edge_eq_iff d e).mp he with hde|hde
    · rw [hde]
    · refine ⟨1,?_⟩
      rw [zpow_one]
      change d.symm = e
      exact (congrArg SimpleGraph.Dart.symm hde).trans e.symm_symm
  · rintro ⟨e,he⟩
    induction e using Sym2.ind with
    | _ u v=>exact ⟨Quotient.mk _ ⟨(u,v),he⟩,Subtype.ext rfl⟩

theorem graphReverse_fullCycle_card :
    Fintype.card (FullPermutationCycle (graphDartReverse G))=G.edgeFinset.card := by
  rw [Fintype.card_congr (Equiv.ofBijective _ (graphReverseCycleToEdge_bijective G)),
    ←G.edgeFinset_card]

variable (R : Equiv.Perm G.Dart)
  (hR : ∀d e:G.Dart,R.SameCycle d e ↔ d.fst=e.fst)

def graphRotationCycleToVertex : FullPermutationCycle R→V :=
  Quotient.lift (fun d=>d.fst) (fun a b h=>(hR a b).mp h)

theorem graphRotationCycleToVertex_bijective
    (hnoiso : ∀u:V,∃v:V,G.Adj u v) :
    Function.Bijective (graphRotationCycleToVertex G R hR) := by
  constructor
  · intro q r
    refine Quotient.inductionOn₂ q r ?_
    intro d e h
    exact Quotient.sound ((hR d e).mpr h)
  · intro u
    obtain ⟨v,huv⟩ := hnoiso u
    exact ⟨Quotient.mk _ ⟨(u,v),huv⟩,rfl⟩

include hR in
theorem graphRotation_fullCycle_card (hnoiso : ∀u:V,∃v:V,G.Adj u v) :
    Fintype.card (FullPermutationCycle R)=Fintype.card V :=
  Fintype.card_congr (Equiv.ofBijective _ (graphRotationCycleToVertex_bijective G R hR hnoiso))

private theorem rotation_sameCycle_pairRel {d e : G.Dart} (hde : R.SameCycle d e) :
    Relation.EqvGen (fun x y=>y=graphDartReverse G x ∨ y=R x) d e := by
  obtain ⟨n,_,hn⟩ := hde.exists_pow_eq'
  have H (n : ℕ) : Relation.EqvGen
      (fun x y=>y=graphDartReverse G x ∨ y=R x) d ((R^n) d) := by
    induction n with
    | zero=>exact Relation.EqvGen.refl _
    | succ n ih=>
        rw [pow_succ',Equiv.Perm.mul_apply]
        exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ (Or.inr rfl))
  rw [←hn]
  exact H n

include hR in
theorem graphRotation_pair_connected (hconn : G.Connected) :
    PermutationPairConnected (graphDartReverse G) R := by
  let rel : G.Dart→G.Dart→Prop :=
    Relation.EqvGen (fun x y=>y=graphDartReverse G x ∨ y=R x)
  have same_fst (d e : G.Dart) (h : d.fst=e.fst) : rel d e :=
    rotation_sameCycle_pairRel G R ((hR d e).mpr h)
  have walkH : ∀ (u v : V), G.Walk u v → ∀ d e : G.Dart, d.fst=u → e.fst=v → rel d e := by
    intro u v p
    induction p with
    | nil=>
        intro d e hd he
        exact same_fst d e (hd.trans he.symm)
    | @cons u v w huv p ih=>
        intro d e hd he
        let f : G.Dart := ⟨(u,v),huv⟩
        have H₁ : rel d f := same_fst d f hd
        have H₂ : rel f f.symm := Relation.EqvGen.rel _ _ (Or.inl rfl)
        have H₃ : rel f.symm e := ih f.symm e rfl he
        exact Relation.EqvGen.trans _ _ _ H₁ (Relation.EqvGen.trans _ _ _ H₂ H₃)
  intro d e
  obtain ⟨p⟩ := hconn d.fst e.fst
  exact walkH _ _ p d e rfl rfl

include hR in
/-- The number B of full successor cycles satisfies V+B≤E+2. Geometric
planarity would give equality and must be established separately. -/
theorem graphRotation_euler_upper_bound (hconn : G.Connected)
    (hnoiso : ∀u:V,∃v:V,G.Adj u v) (d : G.Dart) :
    Fintype.card V+Fintype.card (FullPermutationCycle (R*graphDartReverse G))≤
      G.edgeFinset.card+2 := by
  have H := fullPermutationCycle_connected_upper_bound
    (graphDartReverse G) R (graphRotation_pair_connected G R hR hconn) d
  rw [graphReverse_fullCycle_card,graphRotation_fullCycle_card G R hR hnoiso,
    G.dart_card_eq_twice_card_edges] at H
  omega

#print axioms graphReverse_fullCycle_card
#print axioms graphRotation_fullCycle_card
#print axioms graphRotation_pair_connected
#print axioms graphRotation_euler_upper_bound
end
end Erdos1084.PaperBCompletion
