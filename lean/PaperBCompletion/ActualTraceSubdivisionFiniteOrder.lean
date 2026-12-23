import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-! Exact consecutive-pair count for a finite linearly ordered set. -/
namespace Erdos1084.PaperBCompletion
open Set Classical
noncomputable section

def traceOrderLeft {α : Type*} [LinearOrder α] (P : Finset α) (i : Fin (P.card-1)) : Fin P.card :=
  ⟨i.val,by have H:=i.isLt;omega⟩
def traceOrderRight {α : Type*} [LinearOrder α] (P : Finset α) (i : Fin (P.card-1)) : Fin P.card :=
  ⟨i.val+1,by have H:=i.isLt;omega⟩
def traceOrderSegment {α : Type*} [LinearOrder α] (P : Finset α) (i : Fin (P.card-1)) : Finset α :=
  {P.orderEmbOfFin rfl (traceOrderLeft P i),P.orderEmbOfFin rfl (traceOrderRight P i)}
def traceOrderSegments {α : Type*} [LinearOrder α] (P : Finset α) : Finset (Finset α) :=
  Finset.univ.image (traceOrderSegment P)

theorem traceOrderSegment_injective {α : Type*} [LinearOrder α] (P : Finset α) :
    Function.Injective (traceOrderSegment P) := by
  intro i j he
  have hli : P.orderEmbOfFin rfl (traceOrderLeft P i) < P.orderEmbOfFin rfl (traceOrderRight P i) :=
    (P.orderEmbOfFin rfl).strictMono (by change i.val < i.val+1;omega)
  have hlj : P.orderEmbOfFin rfl (traceOrderLeft P j) < P.orderEmbOfFin rfl (traceOrderRight P j) :=
    (P.orderEmbOfFin rfl).strictMono (by change j.val < j.val+1;omega)
  have hi : P.orderEmbOfFin rfl (traceOrderLeft P i)∈traceOrderSegment P j := by rw [←he];simp [traceOrderSegment]
  have hj : P.orderEmbOfFin rfl (traceOrderLeft P j)∈traceOrderSegment P i := by rw [he];simp [traceOrderSegment]
  simp only [traceOrderSegment,Finset.mem_insert,Finset.mem_singleton] at hi hj
  have heL : P.orderEmbOfFin rfl (traceOrderLeft P i)=P.orderEmbOfFin rfl (traceOrderLeft P j) := by
    apply le_antisymm
    · rcases hj with H|H
      · exact H.ge
      · exact (H.symm ▸ hli).le
    · rcases hi with H|H
      · exact H.ge
      · exact (H.symm ▸ hlj).le
  have H := (P.orderEmbOfFin rfl).injective heL
  exact Fin.ext (congrArg (fun z : Fin P.card => z.val) H)

theorem traceOrderSegments_card {α : Type*} [LinearOrder α] (P : Finset α) :
    (traceOrderSegments P).card=P.card-1 := by
  rw [traceOrderSegments,Finset.card_image_of_injective _ (traceOrderSegment_injective P)]
  simp

theorem traceOrderSegments_mem_iff {α : Type*} [LinearOrder α] (P : Finset α) (e : Finset α) :
    e∈traceOrderSegments P ↔ ∃s∈P,∃t∈P,s<t ∧
      (∀r∈P,¬(s<r ∧ r<t)) ∧ e={s,t} := by
  constructor
  · intro he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    let f := P.orderEmbOfFin rfl
    refine ⟨f (traceOrderLeft P i),P.orderEmbOfFin_mem rfl _,
      f (traceOrderRight P i),P.orderEmbOfFin_mem rfl _,
      f.strictMono (by change i.val < i.val+1;omega),?_,rfl⟩
    intro r hr H
    let k := (P.orderIsoOfFin rfl).symm ⟨r,hr⟩
    have hk : f k=r := congrArg Subtype.val ((P.orderIsoOfFin rfl).apply_symm_apply ⟨r,hr⟩)
    have h1 : traceOrderLeft P i < k := f.lt_iff_lt.mp (by rw [hk];exact H.1)
    have h2 : k < traceOrderRight P i := f.lt_iff_lt.mp (by rw [hk];exact H.2)
    change i.val < k.val at h1
    change k.val < i.val+1 at h2
    omega
  · rintro ⟨s,hs,t,ht,hst,hgap,rfl⟩
    let f := P.orderEmbOfFin rfl
    let a := (P.orderIsoOfFin rfl).symm ⟨s,hs⟩
    let b := (P.orderIsoOfFin rfl).symm ⟨t,ht⟩
    have ha : f a=s := congrArg Subtype.val ((P.orderIsoOfFin rfl).apply_symm_apply ⟨s,hs⟩)
    have hb : f b=t := congrArg Subtype.val ((P.orderIsoOfFin rfl).apply_symm_apply ⟨t,ht⟩)
    have hab : a < b := f.lt_iff_lt.mp (by rwa [ha,hb])
    have hnext : b.val=a.val+1 := by
      by_contra hn
      have hak : a.val+1 < b.val := by change a.val < b.val at hab;omega
      let k : Fin P.card := ⟨a.val+1,hak.trans b.isLt⟩
      apply hgap (f k) (P.orderEmbOfFin_mem rfl k)
      constructor
      · rw [←ha];exact f.strictMono (by change a.val < a.val+1;omega)
      · rw [←hb];exact f.strictMono hak
    let i : Fin (P.card-1) := ⟨a.val,by have H:=b.isLt;omega⟩
    apply Finset.mem_image.mpr
    refine ⟨i,Finset.mem_univ _,?_⟩
    have hL : traceOrderLeft P i=a := Fin.ext rfl
    have hR : traceOrderRight P i=b := Fin.ext hnext.symm
    unfold traceOrderSegment
    change ({f (traceOrderLeft P i),f (traceOrderRight P i)}:Finset α)={s,t}
    rw [hL,hR,ha,hb]

#print axioms traceOrderSegment_injective
#print axioms traceOrderSegments_card
#print axioms traceOrderSegments_mem_iff
end
end Erdos1084.PaperBCompletion
