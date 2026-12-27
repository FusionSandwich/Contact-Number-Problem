import PaperBCompletion.ActualDartRightTransportEndpoints

/-! Right-region successor consistency for the FROZEN actual reverse--rotate
permutation. Neither orbit/face surjectivity nor Euler is supplied or concluded. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D
noncomputable section

def actualDartRightRegion {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) : ActualComplementaryFace X o :=
  actualDartTerminalRightSectorRegion hX d

/-- Derived from the actual SAME signed midpoint in both endpoint sectors. -/
theorem rightRegion_successor {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) :
    actualDartRightRegion hX (actualFaceSuccessor hX d)=actualDartRightRegion hX d := by
  unfold actualDartRightRegion
  rw [←rightTransport_endpoint_sector_eq hX (actualFaceSuccessor hX d)]
  change actualCyclicSectorRegion hX d.snd
    (rightTransportPredIndex (actualNeighborIndexEquiv hX d.snd
      ⟨(actualFaceSuccessor hX d).snd,(actualFaceSuccessor hX d).adj⟩))=
      actualCyclicSectorRegion hX d.snd (actualNeighborIndexEquiv hX d.snd
        ⟨d.fst,(contactShortGraph X o).adj_symm d.adj⟩)
  erw [rightTransport_successor_neighbor hX d]
  rw [rightTransport_pred_rotation]

theorem rightRegion_predecessor {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) :
    actualDartRightRegion hX ((actualFaceSuccessor hX).symm d)=actualDartRightRegion hX d := by
  have H := rightRegion_successor hX ((actualFaceSuccessor hX).symm d)
  rw [Equiv.apply_symm_apply] at H
  exact H.symm

theorem rightRegion_pow {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (n : ℕ) (d : ActualStarDart X o) :
    actualDartRightRegion hX (((actualFaceSuccessor hX)^n) d)=actualDartRightRegion hX d := by
  induction n generalizing d with
  | zero=>simp only [pow_zero,Equiv.Perm.one_apply]
  | succ n ih=>
    rw [pow_succ,Equiv.Perm.mul_apply]
    exact (ih (actualFaceSuccessor hX d)).trans (rightRegion_successor hX d)

theorem rightRegion_sameCycle {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    {d e : ActualStarDart X o} (h : Equiv.Perm.SameCycle (actualFaceSuccessor hX) d e) :
    actualDartRightRegion hX d=actualDartRightRegion hX e := by
  classical
  obtain ⟨n,_,he⟩ := h.exists_pow_eq'
  rw [←he]
  exact (rightRegion_pow hX n d).symm

/-- Every actual dart orbit has a well-defined GENUINE region. This map is
not asserted surjective or injective: disconnected drawings can have multiple
boundary orbits of the same region, and isolated vertices have no darts. -/
def actualDartOrbitRegion {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) :
    ActualDartOrbit (o:=o) hX→ActualComplementaryFace X o :=
  Quotient.lift (actualDartRightRegion hX) (fun _ _ h=>rightRegion_sameCycle hX h)

theorem actualDartOrbitRegion_class {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) :
    actualDartOrbitRegion hX (actualDartOrbitClass hX d)=actualDartRightRegion hX d := rfl

#print axioms rightRegion_successor
#print axioms rightRegion_predecessor
#print axioms actualDartOrbitRegion_class
end
end Erdos1084.PaperBCompletion
