import PaperBCompletion.FiniteProperMeshAnglesNeighborhood

/-! Away from the actual unit vertex, intersection of two incident
conforming facets forces a SECOND literal common vertex. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped RealInnerProductSpace
noncomputable section

abbrev FiniteMeshVertexIncident {I : Type*} (T : I→Pt×Pt×Pt) (u : Pt) :=
  {i : I // u∈finiteMeshTripleVertices (T i)}

def finiteMeshVertexLinkRel {I : Type*} (T : I→Pt×Pt×Pt) (u : Pt)
    (i j : FiniteMeshVertexIncident T u) : Prop :=
  ∃v : Pt,v≠u ∧ v∈finiteMeshTripleVertices (T i.val) ∧ v∈finiteMeshTripleVertices (T j.val)

theorem finiteVertexLink_intersection_other_vertex (t s : Pt×Pt×Pt)
    (hconf : ConeTrianglesConforming t.1 t.2.1 t.2.2 s.1 s.2.1 s.2.2)
    (u : Pt) (hu : ‖u‖=1) (_hut : u∈finiteMeshTripleVertices t) (_hus : u∈finiteMeshTripleVertices s)
    (p : UnitDirections) (hp : (p:Pt)≠u)
    (hpt : p∈sphericalMinorTriangle t.1 t.2.1 t.2.2)
    (hps : p∈sphericalMinorTriangle s.1 s.2.1 s.2.2) :
    ∃v : Pt,v≠u ∧ v∈finiteMeshTripleVertices t ∧ v∈finiteMeshTripleVertices s := by
  by_contra hn
  have hgen (q : Pt) (hq : q∈finiteMeshTripleVertices t) :
      ∃r : ℝ,0≤r ∧ (if q∈({s.1,s.2.1,s.2.2}:Set Pt) then q else 0)=r • u := by
    by_cases hs : q∈({s.1,s.2.1,s.2.2}:Set Pt)
    · have he : q=u := by
        by_contra hne
        exact hn ⟨q,hne,hq,hs⟩
      subst q
      exact ⟨1,by norm_num,by simp only [if_pos hs,one_smul]⟩
    · exact ⟨0,le_refl _,by simp only [if_neg hs,zero_smul]⟩
  have hc : (p:Pt)∈coneCommonFace t.1 t.2.1 t.2.2 s.1 s.2.1 s.2.2 := by
    rw [←hconf]
    exact ⟨hpt,hps⟩
  obtain ⟨A,B,C,hA,hB,hC,he⟩ := hc
  obtain ⟨a,ha,hea⟩ := hgen t.1 (by simp [finiteMeshTripleVertices])
  obtain ⟨b,hb,heb⟩ := hgen t.2.1 (by simp [finiteMeshTripleVertices])
  obtain ⟨c,hc,hec⟩ := hgen t.2.2 (by simp [finiteMeshTripleVertices])
  replace he : (p:Pt)=A • (a • u)+B • (b • u)+C • (c • u) :=
    he.trans (by rw [← hea,← heb,← hec] <;> congr!)
  let r := A*a+B*b+C*c
  have hr : 0≤r := add_nonneg (add_nonneg (mul_nonneg hA ha) (mul_nonneg hB hb)) (mul_nonneg hC hc)
  have hep : (p:Pt)=r • u := by rw [he];dsimp [r];module
  have hpn : ‖(p:Pt)‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using p.property
  have H := congrArg norm hep
  rw [hpn,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,hu,mul_one] at H
  have hr1 : r=1 := H.symm
  rw [hr1,one_smul] at hep
  exact hp hep

#print axioms finiteVertexLink_intersection_other_vertex
end
end Erdos1084.PaperBCompletion
