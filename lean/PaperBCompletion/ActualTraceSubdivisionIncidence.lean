import PaperBCompletion.ActualTraceSubdivisionParameters

/-! Original strict arc interiors are disjoint and contain no other original
contact ray. Reversing an original dart does not create another edge. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped RealInnerProductSpace
noncomputable section

theorem actualTraceSubdivision_original_vertex_on_arc {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o) (z : ContactStarVertex X o)
    (hp : contactStarRay z∈contactShortArc d.fst d.snd) : z=d.fst ∨ z=d.snd := by
  by_cases hz0 : z=d.fst
  · exact Or.inl hz0
  by_cases hz1 : z=d.snd
  · exact Or.inr hz1
  have H := actual_nonincident_physical_cap_clearance hX d.fst d.snd z d.adj hz0 hz1 (contactStarRay z) hp
  rw [real_inner_self_eq_norm_sq,contactStarRay_norm] at H
  norm_num at H

theorem actualTraceSubdivision_arc_comm {X : Finset Pt} {o : Pt}
    (u v : ContactStarVertex X o) : contactShortArc u v=contactShortArc v u :=
  complementary_minorArc_comm _ _

/-- A point strictly away from an original arc endpoints determines exactly
one UNORIENTED original edge, even though both dart directions exist. -/
theorem actualTraceSubdivision_strict_arc_unique {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d e : ActualStarDart X o) (p : Pt)
    (hpd : p∈contactShortArc d.fst d.snd) (hpe : p∈contactShortArc e.fst e.snd)
    (hp0 : p≠contactStarRay d.fst) (hp1 : p≠contactStarRay d.snd) :
    (e.fst=d.fst ∧ e.snd=d.snd) ∨ (e.fst=d.snd ∧ e.snd=d.fst) := by
  by_cases h00 : d.fst=e.fst
  · by_cases h11 : d.snd=e.snd
    · exact Or.inl ⟨h00.symm,h11.symm⟩
    · have he : (contactShortGraph X o).Adj d.fst e.snd := by rw [h00];exact e.adj
      have hpE : p∈contactShortArc d.fst e.snd := by rw [h00];exact hpe
      exact False.elim (hp0 (actual_incident_arcs_meet_only_at_vertex hX d.fst d.snd e.snd d.adj he h11 p hpd hpE))
  by_cases h01 : d.fst=e.snd
  · by_cases h10 : d.snd=e.fst
    · exact Or.inr ⟨h10.symm,h01.symm⟩
    · have he : (contactShortGraph X o).Adj d.fst e.fst := by rw [h01];exact e.adj.symm
      have hpE : p∈contactShortArc d.fst e.fst := by rw [h01,actualTraceSubdivision_arc_comm];exact hpe
      exact False.elim (hp0 (actual_incident_arcs_meet_only_at_vertex hX d.fst d.snd e.fst d.adj he h10 p hpd hpE))
  by_cases h10 : d.snd=e.fst
  · have he : (contactShortGraph X o).Adj d.snd e.snd := by rw [h10];exact e.adj
    have hpD : p∈contactShortArc d.snd d.fst := by rw [actualTraceSubdivision_arc_comm];exact hpd
    have hpE : p∈contactShortArc d.snd e.snd := by rw [h10];exact hpe
    exact False.elim (hp1 (actual_incident_arcs_meet_only_at_vertex hX d.snd d.fst e.snd d.adj.symm he h01 p hpD hpE))
  by_cases h11 : d.snd=e.snd
  · have he : (contactShortGraph X o).Adj d.snd e.fst := by rw [h11];exact e.adj.symm
    have hpD : p∈contactShortArc d.snd d.fst := by rw [actualTraceSubdivision_arc_comm];exact hpd
    have hpE : p∈contactShortArc d.snd e.fst := by rw [h11,actualTraceSubdivision_arc_comm];exact hpe
    exact False.elim (hp1 (actual_incident_arcs_meet_only_at_vertex hX d.snd d.fst e.fst d.adj.symm he h00 p hpD hpE))
  exact False.elim (Set.disjoint_left.mp (actual_contact_edges_noncrossing hX d.fst d.snd e.fst e.snd
    d.adj e.adj h00 h01 h10 h11) hpd hpe)

#print axioms actualTraceSubdivision_original_vertex_on_arc
#print axioms actualTraceSubdivision_strict_arc_unique
end
end Erdos1084.PaperBCompletion
