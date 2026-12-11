import PaperBCompletion.ActualTraceSubdivisionOriginalEdges
import PaperBCompletion.ActualDartRegionInjectiveAssembly
import PaperBCompletion.ActualRegionGeometricEnvelope
import Mathlib.Data.Fintype.BigOperators

/-! Literal original edge-side occurrences. The two orientations are kept
even when their RIGHT regions coincide. The original canonical-edge times
Bool enumeration is proved bijective onto ALL actual original darts. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {X : Finset Pt} {o : Pt}

def actualWholeWalkOrientedDart : ActualSubdivisionOriginalEdge X o × Bool → ActualStarDart X o
  | (e,false) => actualSubdivisionOriginalDart e
  | (e,true) => (actualSubdivisionOriginalDart e).symm

theorem actualWholeWalkOrientedDart_bijective :
    Function.Bijective (actualWholeWalkOrientedDart (X:=X) (o:=o)) := by
  constructor
  · rintro ⟨e,b⟩ ⟨f,c⟩ H
    have hf : e=f := by
      apply actualSubdivisionOriginalDart_unique e f
      cases b <;> cases c
      · exact Or.inl ⟨congrArg (fun d : ActualStarDart X o=>d.fst) H,
          congrArg (fun d : ActualStarDart X o=>d.snd) H⟩
      · exact Or.inr ⟨congrArg (fun d : ActualStarDart X o=>d.fst) H,
          congrArg (fun d : ActualStarDart X o=>d.snd) H⟩
      · exact Or.inr ⟨congrArg (fun d : ActualStarDart X o=>d.snd) H,
          congrArg (fun d : ActualStarDart X o=>d.fst) H⟩
      · exact Or.inl ⟨congrArg (fun d : ActualStarDart X o=>d.snd) H,
          congrArg (fun d : ActualStarDart X o=>d.fst) H⟩
    subst f
    cases b <;> cases c
    · rfl
    · exact ((actualSubdivisionOriginalDart e).fst_ne_snd
        (congrArg (fun d : ActualStarDart X o=>d.fst) H)).elim
    · exact ((actualSubdivisionOriginalDart e).snd_ne_fst
        (congrArg (fun d : ActualStarDart X o=>d.fst) H)).elim
    · rfl
  · intro d
    obtain ⟨e,he⟩ := actualSubdivisionOriginalDart_covers d
    rcases he with ⟨h0,h1⟩|⟨h0,h1⟩
    · exact ⟨(e,false),SimpleGraph.Dart.ext _ _ (Prod.ext h0 h1)⟩
    · exact ⟨(e,true),SimpleGraph.Dart.ext _ _ (Prod.ext h1 h0)⟩

def actualWholeWalkDartEquiv :
    (ActualSubdivisionOriginalEdge X o × Bool) ≃ ActualStarDart X o :=
  Equiv.ofBijective actualWholeWalkOrientedDart actualWholeWalkOrientedDart_bijective

def actualWholeWalkEdgeWeight (hX : UnitSeparated X)
    (e : ActualSubdivisionOriginalEdge X o) (F : ActualComplementaryFace X o) : ℕ :=
  (if F=actualDartRightRegion hX (actualSubdivisionOriginalDart e) then 1 else 0)+
    (if F=actualDartRightRegion hX (actualSubdivisionOriginalDart e).symm then 1 else 0)

def actualWholeWalkInsertedCount (hX : UnitSeparated X) (e : ActualSubdivisionOriginalEdge X o) : ℕ :=
  (actualArcStrictMeshVertices hX (actualSubdivisionOriginalDart e)).card

def actualWholeWalkLength (hX : UnitSeparated X) (F : ActualComplementaryFace X o) : ℕ :=
  ∑e : ActualSubdivisionOriginalEdge X o,actualWholeWalkEdgeWeight hX e F

theorem actualWholeWalkEdgeWeight_cast (hX : UnitSeparated X)
    (e : ActualSubdivisionOriginalEdge X o) (F : ActualComplementaryFace X o) :
    (actualWholeWalkEdgeWeight hX e F:ℝ)=
      (if F=actualDartRightRegion hX (actualSubdivisionOriginalDart e) then (1:ℝ) else 0)+
      (if F=actualDartRightRegion hX (actualSubdivisionOriginalDart e).symm then (1:ℝ) else 0) := by
  simp only [actualWholeWalkEdgeWeight,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem actualWholeWalkLength_eq_dart_sum (hX : UnitSeparated X) (F : ActualComplementaryFace X o) :
    actualWholeWalkLength hX F=
      ∑d : ActualStarDart X o,if F=actualDartRightRegion hX d then (1:ℕ) else 0 := by
  have H := (actualWholeWalkDartEquiv (X:=X) (o:=o)).sum_comp
    (fun d=>if F=actualDartRightRegion hX d then (1:ℕ) else 0)
  rw [Fintype.sum_prod_type] at H
  simp only [actualWholeWalkLength,actualWholeWalkEdgeWeight,Fintype.sum_bool,
    actualWholeWalkDartEquiv,Equiv.ofBijective_apply,actualWholeWalkOrientedDart,add_comm] at H ⊢
  convert H using 1
  congr!

abbrev ActualWholeWalkFaceDart (hX : UnitSeparated X) (F : ActualComplementaryFace X o) :=
  {d : ActualStarDart X o // F=actualDartRightRegion hX d}

theorem actualWholeWalkLength_eq_dart_fiber (hX : UnitSeparated X) (F : ActualComplementaryFace X o) :
    actualWholeWalkLength hX F=Fintype.card (ActualWholeWalkFaceDart hX F) := by
  rw [actualWholeWalkLength_eq_dart_sum,Fintype.card_subtype]
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter]

def actualWholeWalkFaceDartEquivOrbit (hX : UnitSeparated X) [Nontrivial (ContactStarVertex X o)]
    (hconn : (contactShortGraph X o).Connected) (F : ActualComplementaryFace X o) :
    ActualWholeWalkFaceDart hX F ≃ ActualOrbitDart hX ((actualDartOrbitRegionEquiv hX hconn).symm F) := by
  let E := actualDartOrbitRegionEquiv hX hconn
  have hp (d : ActualStarDart X o) :
      F=actualDartRightRegion hX d ↔ actualDartOrbitClass hX d=E.symm F := by
    constructor
    · intro H
      apply E.injective
      change actualDartRightRegion hX d=E (E.symm F)
      rw [E.apply_symm_apply]
      exact H.symm
    · intro H
      have H' := congrArg E H
      change actualDartRightRegion hX d=E (E.symm F) at H'
      rw [E.apply_symm_apply] at H'
      exact H'.symm
  exact {
    toFun := fun d=>⟨d.val,(hp d.val).mp d.property⟩
    invFun := fun d=>⟨d.val,(hp d.val).mpr d.property⟩
    left_inv := fun d=>Subtype.ext rfl
    right_inv := fun d=>Subtype.ext rfl }

theorem actualWholeWalkLength_eq_orbitLength (hX : UnitSeparated X) [Nontrivial (ContactStarVertex X o)]
    (hconn : (contactShortGraph X o).Connected) (F : ActualComplementaryFace X o) :
    actualWholeWalkLength hX F=actualDartOrbitLength hX ((actualDartOrbitRegionEquiv hX hconn).symm F) := by
  rw [actualWholeWalkLength_eq_dart_fiber]
  exact Fintype.card_congr (actualWholeWalkFaceDartEquivOrbit hX hconn F)

#print axioms actualWholeWalkOrientedDart_bijective
#print axioms actualWholeWalkLength_eq_dart_sum
#print axioms actualWholeWalkLength_eq_orbitLength
end
end Erdos1084.PaperBCompletion
