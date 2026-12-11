import PaperBCompletion.ActualDartRightTransportPhase

/-! Exact frozen rotation indices and the lifted endpoint of a predecessor
sector. All original neighbour incidences are preserved. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
noncomputable section

theorem rightTransport_angle_index {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u : ContactStarVertex X o) (v : ActualShortNeighbor u) :
    dartAngleIndexValue u (actualNeighborIndexEquiv hX u v)=orientedIncidentAngle u v := by
  change (((orientedIncidentAngleSet u).orderIsoOfFin rfl)
    (((orientedIncidentAngleSet u).orderIsoOfFin rfl).symm (actualNeighborAngleEquiv hX u v))).val=_
  rw [OrderIso.apply_symm_apply]
  rfl

def rightTransportPredIndex {n : ℕ} (i : Fin n) : Fin n := (finRotate n).symm i

theorem rightTransport_next_pred {n : ℕ} (i : Fin n) :
    dartNextAngleIndex (rightTransportPredIndex i)=i := by
  rw [dartNextAngleIndex_eq_finRotate]
  exact (finRotate n).apply_symm_apply i

theorem rightTransport_pred_rotation {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u : ContactStarVertex X o) (v : ActualShortNeighbor u) :
    rightTransportPredIndex (actualNeighborIndexEquiv hX u (actualNeighborRotation hX u v))=
      actualNeighborIndexEquiv hX u v := by
  rw [actualNeighborRotation_index]
  exact (finRotate _).symm_apply_apply _

theorem rightTransport_pred_sector_end {X : Finset Pt} {o : Pt} (u : ContactStarVertex X o)
    (i : DartAngleIndex u) :
    dartCyclicSectorEnd u (rightTransportPredIndex i)=dartAngleIndexValue u i ∨
      dartCyclicSectorEnd u (rightTransportPredIndex i)=dartAngleIndexValue u i+2*Real.pi := by
  unfold dartCyclicSectorEnd
  rw [rightTransport_next_pred]
  split_ifs <;> simp

theorem rightTransport_pred_end_angular {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u : ContactStarVertex X o) (v : ActualShortNeighbor u) (φ : ℝ) :
    dartAngularTangent (contactStarRay u)
      (dartCyclicSectorEnd u (rightTransportPredIndex (actualNeighborIndexEquiv hX u v))-φ)=
      dartAngularTangent (contactStarRay u) (orientedIncidentAngle u v-φ) := by
  rcases rightTransport_pred_sector_end u (actualNeighborIndexEquiv hX u v) with he|he
  · rw [he,rightTransport_angle_index]
  · rw [he,rightTransport_angle_index]
    have hs : orientedIncidentAngle u v+2*Real.pi-φ=(orientedIncidentAngle u v-φ)+2*Real.pi := by ring
    rw [hs,rightTransportAngular_add_two_pi]

/-- The frozen reverse--rotate successor uses the original next neighbour. -/
theorem rightTransport_successor_neighbor {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) :
    (⟨(actualFaceSuccessor hX d).snd,(actualFaceSuccessor hX d).adj⟩ :
      ActualShortNeighbor (actualFaceSuccessor hX d).fst)=
      actualNeighborRotation hX d.snd ⟨d.fst,(contactShortGraph X o).adj_symm d.adj⟩ := rfl

#print axioms rightTransport_pred_end_angular
#print axioms rightTransport_successor_neighbor
end
end Erdos1084.PaperBCompletion

