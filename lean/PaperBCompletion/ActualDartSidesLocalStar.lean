import PaperBCompletion.ActualComplementaryFinite

/-! Quantitative actual local trace isolation at every original contact vertex.
No incident-star chart or local drawing is admitted as a premise. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section

theorem actualDart_nonincident_vertex_clearance {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (d : ActualStarDart X o)
    (hu0 : u≠d.fst) (hu1 : u≠d.snd) (p : UnitDirections)
    (hp : p∈sphericalMinorArc (contactStarRay d.fst) (contactStarRay d.snd)) :
    ⟪contactStarRay u,(p:Pt)⟫<(5/8:ℝ) :=
  nonincident_arc_clearance _ _ _ (contactStarRay_norm _) (contactStarRay_norm _) d.adj.2.le
    (contactStarRay_inner_le_half hX _ _ hu0) (contactStarRay_inner_le_half hX _ _ hu1) _ hp

/-- The entire original drawing in this explicit cap is exactly the incident
star, retaining original vertex and every original edge occurrence. -/
theorem actualDart_local_trace_iff {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u : ContactStarVertex X o) (p : UnitDirections)
    (hnear : (3/4:ℝ)<⟪contactStarRay u,(p:Pt)⟫) :
    p∈actualSphericalTrace X o ↔ (p:Pt)=contactStarRay u ∨
      ∃v : ContactStarVertex X o,(contactShortGraph X o).Adj u v ∧
        (p:Pt)∈contactShortArc u v := by
  constructor
  · intro hp
    rcases hp with hv|he
    · obtain ⟨v,he⟩ := hv
      by_cases huv : u=v
      · left
        rw [huv]
        exact congrArg Subtype.val he.symm
      · have H := contactStarRay_inner_le_half hX u v huv
        have hh : (p:Pt)=contactStarRay v := congrArg Subtype.val he.symm
        rw [hh] at hnear
        linarith
    · obtain ⟨d,hd⟩ := Set.mem_iUnion.mp he
      by_cases h0 : u=d.fst
      · exact Or.inr ⟨d.snd,h0.symm ▸ d.adj,h0.symm ▸ hd⟩
      · by_cases h1 : u=d.snd
        · refine Or.inr ⟨d.fst,?_,?_⟩
          · rw [h1];exact (contactShortGraph X o).adj_symm d.adj
          · rw [h1]
            change (p:Pt)∈minorArc (contactStarRay d.snd) (contactStarRay d.fst)
            rw [←complementary_minorArc_comm]
            exact hd
        · have H := actualDart_nonincident_vertex_clearance hX u d h0 h1 p hd
          linarith
  · rintro (hv|⟨v,huv,hp⟩)
    · left
      exact ⟨u,Subtype.ext hv.symm⟩
    · right
      exact Set.mem_iUnion.mpr ⟨⟨(u,v),huv⟩,hp⟩

/-- Local complement membership is exact avoidance of the genuine radial
incident arc set, not an assumed favorable sector. -/
theorem actualDart_local_complement_iff {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u : ContactStarVertex X o) (p : UnitDirections)
    (hnear : (3/4:ℝ)<⟪contactStarRay u,(p:Pt)⟫) :
    p∈actualComplement X o ↔ (p:Pt)≠contactStarRay u ∧
      ∀v : ContactStarVertex X o,(contactShortGraph X o).Adj u v→(p:Pt)∉contactShortArc u v := by
  change (p∉actualSphericalTrace X o)↔_
  rw [actualDart_local_trace_iff hX u p hnear]
  push_neg
  rfl

#print axioms actualDart_local_trace_iff
#print axioms actualDart_local_complement_iff
end
end Erdos1084.PaperBCompletion
