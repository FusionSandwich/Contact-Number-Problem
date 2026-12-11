import PaperBCompletion.ActualTraceSubdivisionArcCount
import PaperBCompletion.ActualShortEdgeCount

/-! One canonical dart per ORIGINAL unordered short edge. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
noncomputable section

abbrev ActualSubdivisionOriginalEdge (X : Finset Pt) (o : Pt) := ↥(actualRShortPairs X o)

def actualSubdivisionOriginalDart {X : Finset Pt} {o : Pt}
    (e : ActualSubdivisionOriginalEdge X o) : ActualStarDart X o :=
  ⟨(actualRCapEnumeration X o e.val.1,actualRCapEnumeration X o e.val.2),
    ((Finset.mem_filter.mp e.property).2).2⟩

theorem actualSubdivisionOriginalDart_unique {X : Finset Pt} {o : Pt}
    (e f : ActualSubdivisionOriginalEdge X o)
    (H : ((actualSubdivisionOriginalDart e).fst=(actualSubdivisionOriginalDart f).fst ∧
      (actualSubdivisionOriginalDart e).snd=(actualSubdivisionOriginalDart f).snd) ∨
      ((actualSubdivisionOriginalDart e).fst=(actualSubdivisionOriginalDart f).snd ∧
      (actualSubdivisionOriginalDart e).snd=(actualSubdivisionOriginalDart f).fst)) : e=f := by
  have he := ((Finset.mem_filter.mp e.property).2).1
  have hf := ((Finset.mem_filter.mp f.property).2).1
  have hinj := (actualRCapEnumeration X o).injective
  rcases H with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact Subtype.ext (Prod.ext (hinj h1) (hinj h2))
  · have h1' := hinj h1
    have h2' := hinj h2
    change e.val.1=f.val.2 at h1'
    change e.val.2=f.val.1 at h2'
    rw [h1',h2'] at he
    exact (lt_asymm he hf).elim

theorem actualSubdivisionOriginalDart_covers {X : Finset Pt} {o : Pt}
    (d : ActualStarDart X o) : ∃e : ActualSubdivisionOriginalEdge X o,
      ((actualSubdivisionOriginalDart e).fst=d.fst ∧ (actualSubdivisionOriginalDart e).snd=d.snd) ∨
      ((actualSubdivisionOriginalDart e).fst=d.snd ∧ (actualSubdivisionOriginalDart e).snd=d.fst) := by
  let E := actualRCapEnumeration X o
  let i := E.symm d.fst
  let j := E.symm d.snd
  have hi : E i=d.fst := E.apply_symm_apply _
  have hj : E j=d.snd := E.apply_symm_apply _
  have hij : i≠j := by intro H;exact d.adj.1 (hi.symm.trans ((congrArg E H).trans hj))
  rcases lt_or_gt_of_ne hij with H|H
  · have hp : (i,j)∈actualRShortPairs X o := Finset.mem_filter.mpr ⟨Finset.mem_univ _,H,by
      change (contactShortGraph X o).Adj (E i) (E j);rw [hi,hj];exact d.adj⟩
    exact ⟨⟨(i,j),hp⟩,Or.inl ⟨hi,hj⟩⟩
  · have hp : (j,i)∈actualRShortPairs X o := Finset.mem_filter.mpr ⟨Finset.mem_univ _,H,by
      change (contactShortGraph X o).Adj (E j) (E i);rw [hi,hj];exact d.adj.symm⟩
    exact ⟨⟨(j,i),hp⟩,Or.inr ⟨hj,hi⟩⟩

theorem actualSubdivisionOriginalEdge_card (X : Finset Pt) (o : Pt) :
    Fintype.card (ActualSubdivisionOriginalEdge X o)=(contactShortGraph X o).edgeFinset.card := by
  rw [Fintype.card_coe,actual_R_short_pairs_card]

theorem actualSubdivisionOriginalArc_subarc {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) (a b : Pt) (ha : ‖a‖=1) (hb : ‖b‖=1)
    (haA : a∈contactShortArc d.fst d.snd) (hbA : b∈contactShortArc d.fst d.snd) :
    sphericalMinorArc a b⊆sphericalMinorArc (contactStarRay d.fst) (contactStarRay d.snd) := by
  obtain ⟨E,M,N,hE,hM,hN,hchar⟩ := actualOriginalArc_three_planes hX d
  let au : UnitDirections := ⟨a,by simpa only [Metric.mem_sphere,dist_zero_right] using ha⟩
  let bu : UnitDirections := ⟨b,by simpa only [Metric.mem_sphere,dist_zero_right] using hb⟩
  obtain ⟨hEa,hMa,hNa⟩ := (hchar au).mp haA
  obtain ⟨hEb,hMb,hNb⟩ := (hchar bu).mp hbA
  intro p hp
  exact (hchar p).mpr (minorArc_linear_conditions E M N a b hEa hEb hMa hMb hNa hNb p.val hp)

#print axioms actualSubdivisionOriginalDart_unique
#print axioms actualSubdivisionOriginalDart_covers
#print axioms actualSubdivisionOriginalEdge_card
#print axioms actualSubdivisionOriginalArc_subarc
end
end Erdos1084.PaperBCompletion
