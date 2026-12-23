import PaperBCompletion.ActualIsolatedCapOrbitShape
import PaperBCompletion.ActualDisconnectedShortGraphBounds

/-! UNQUALIFIED OFFLINE candidate. The ORIGINAL disconnected11-contact,
23-short-edge case constructs its literal10-site restriction and ORIGINAL
isolate, then the genuine quad containing the isolate's full Rfree cap.
No supplied packing/face/shape/cap placement/area premise is accepted. The
subsequent universal coarse/perimeter/numerical contradiction is separate. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
noncomputable section
set_option maxHeartbeats 600000
variable {X : Finset Pt} {o : Pt}

theorem actual_disconnected_eleven_twenty_three_isolated_quad (hX : UnitSeparated X)
    (hN : Fintype.card (ContactStarVertex X o)=11)
    (hd : ¬(contactShortGraph X o).Connected)
    (hE : (contactShortGraph X o).edgeFinset.card=23) :
    ∃D : ActualShortComponent X o,
      let S := actualShortComponentVertices D
      Fintype.card (ContactStarVertex (actualContactStarSubsetSites S) o)=10 ∧
      (contactShortGraph (actualContactStarSubsetSites S) o).edgeFinset.card=23 ∧
      ∃u : ContactStarVertex X o,u∉S ∧(∀v : ContactStarVertex X o,¬(contactShortGraph X o).Adj u v) ∧
      ∃f : ActualDartOrbit (o:=o) (actualContactStarSubsetSites_unitSeparated hX S),
        actualDartOrbitLength (actualContactStarSubsetSites_unitSeparated hX S) f=4 ∧
        actualRCap u⊆(actualDartOrbitRegion (actualContactStarSubsetSites_unitSeparated hX S) f).val ∧
        2*Real.pi*(1-Real.sqrt (2/3))≤solidAngle.real
          ((actualDartOrbitRegion (actualContactStarSubsetSites_unitSeparated hX S) f).val∩
            actualRFree (actualContactStarSubsetSites S) o) ∧
        ((Finset.univ : Finset (ActualDartOrbit (o:=o) (actualContactStarSubsetSites_unitSeparated hX S))).filter
          (fun g=>actualDartOrbitLength (actualContactStarSubsetSites_unitSeparated hX S) g=3)).card=14 := by
  obtain ⟨D,I,hDI,_,hND,hED,hNI,_⟩ :=
    actual_disconnected_eleven_equality_twenty_three hX hN hd hE
  obtain ⟨u,hI,hIso⟩ := actualShortComponent_singleton_isolated I hNI
  let S := actualShortComponentVertices D
  have huI : u∈actualShortComponentVertices I := by rw [hI];exact Finset.mem_singleton_self _
  have hu : u∉S := by
    intro huD
    have HU : (contactShortGraph X o).connectedComponentMk u=I := (Finset.mem_filter.mp huI).2
    have HD : (contactShortGraph X o).connectedComponentMk u=D := (Finset.mem_filter.mp huD).2
    exact hDI (HD.symm.trans HU)
  have HN : Fintype.card (ContactStarVertex (actualContactStarSubsetSites S) o)=10 := by
    rw [actualContactStarSubsetVertex_card]
    exact hND
  have HE : (contactShortGraph (actualContactStarSubsetSites S) o).edgeFinset.card=23 := by
    rw [actualContactStarSubset_edges_card]
    exact hED
  have HC : (contactShortGraph (actualContactStarSubsetSites S) o).Connected :=
    (actualContactStarSubsetGraphIso S).connected_iff.mpr (actualShortComponentVertices_connected D)
  obtain ⟨f,hf,hcap,harea,htri⟩ := actual_isolated_cap_ten_twenty_three_quad hX S u hu
    (fun v _=>hIso v) HC HN HE
  exact ⟨D,HN,HE,u,hu,hIso,f,hf,hcap,harea,htri⟩

#print axioms actual_disconnected_eleven_twenty_three_isolated_quad
end
end Erdos1084.PaperBCompletion
