import PaperBCompletion.ActualTraceSubdivisionStrictEdge

/-! Consecutive original-arc mesh vertices are actual literal mesh edges.
The converse excludes hanging vertices by conformance, not a supplied
subdivision or planar-topology premise. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 600000

theorem actualTraceSubdivision_no_parameter_between {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o)
    (S : Set Pt) (hS : S∈(actualOriginalPlaneMesh (o:=o) hX).facets)
    (s t : ComplementaryArcInterval)
    (hs : complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd) s∈S)
    (ht : complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd) t∈S)
    (r : ComplementaryArcInterval) (hr : r∈actualArcMeshParameters hX d)
    (hsr : (s:ℝ)<r) (hrt : (r:ℝ)<t) : False := by
  obtain ⟨A,B,hA,hB,he⟩ := actualTraceSubdivision_arc_between_positive hX d s r t hsr hrt
  have hrV := (actualArcMeshParameters_mem_iff hX d r).mp hr
  obtain ⟨T,hT,hpT⟩ := (actualSubdivisionMeshVertices_mem_iff (o:=o) hX _).mp hrV
  apply meshStrictEdge_no_vertex (actualOriginalPlaneMesh (o:=o) hX) S T hS hT
    _ _ _ hs ht _ hpT A B hA hB he
  intro H
  have H' := complementaryArcPoint_injective _ _ (contactStarRay_norm _) (contactStarRay_norm _)
    d.adj.2.le (contactStarRay_inner_le_half hX _ _ d.adj.1) H
  have H'' := congrArg (fun z : ComplementaryArcInterval=>(z:ℝ)) H'
  linarith

theorem actualTraceSubdivision_bracketing_edge {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o) (r : ComplementaryArcInterval)
    (hr : r∉actualArcMeshParameters hX d) :
    ∃S∈(actualOriginalPlaneMesh (o:=o) hX).facets,∃s t : ComplementaryArcInterval,
      s∈actualArcMeshParameters hX d ∧ t∈actualArcMeshParameters hX d ∧
      (s:ℝ)<r ∧ (r:ℝ)<t ∧
      complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd) s∈S ∧
      complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd) t∈S := by
  let C := actualOriginalPlaneMesh (o:=o) hX
  obtain ⟨S,hS,a,b,ha,hb,hab,A,B,hA,hB,he,hsub⟩ :=
    actualTraceSubdivision_strict_mesh_edge_at hX d r hr
  have haN := meshFacetVertex_norm C S hS a ha
  have hbN := meshFacetVertex_norm C S hS b hb
  have haArc : a∈contactShortArc d.fst d.snd := by
    have H : (⟨a,by simpa only [Metric.mem_sphere,dist_zero_right] using haN⟩:UnitDirections)∈sphericalMinorArc a b := by
      refine ⟨1,0,by norm_num,by norm_num,by norm_num,?_⟩
      simp [rayPoint,haN]
    exact hsub H
  have hbArc : b∈contactShortArc d.fst d.snd := by
    have H : (⟨b,by simpa only [Metric.mem_sphere,dist_zero_right] using hbN⟩:UnitDirections)∈sphericalMinorArc a b := by
      refine ⟨0,1,by norm_num,by norm_num,by norm_num,?_⟩
      simp [rayPoint,hbN]
    exact hsub H
  let s := actualOriginalArcParameter hX d a
  let t := actualOriginalArcParameter hX d b
  have hsP := actualOriginalArcParameter_point hX d a haArc
  have htP := actualOriginalArcParameter_point hX d b hbArc
  have hsMem : s∈actualArcMeshParameters hX d := (actualArcMeshParameters_mem_iff hX d s).mpr (by
    rw [hsP]
    exact (actualSubdivisionMeshVertices_mem_iff (o:=o) hX a).mpr ⟨S,hS,ha⟩)
  have htMem : t∈actualArcMeshParameters hX d := (actualArcMeshParameters_mem_iff hX d t).mpr (by
    rw [htP]
    exact (actualSubdivisionMeshVertices_mem_iff (o:=o) hX b).mpr ⟨S,hS,hb⟩)
  have hst : s≠t := by
    intro H
    have Hp := congrArg (complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd)) H
    rw [hsP,htP] at Hp
    exact hab Hp
  have he' : complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd) r=
      A • complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd) s+
      B • complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd) t := by rwa [hsP,htP]
  rcases actualTraceSubdivision_arc_strict_between hX d s t r hst A B hA hB he' with H|H
  · exact ⟨S,hS,s,t,hsMem,htMem,H.1,H.2,by rwa [hsP],by rwa [htP]⟩
  · exact ⟨S,hS,t,s,htMem,hsMem,H.1,H.2,by rwa [htP],by rwa [hsP]⟩

theorem actualTraceSubdivision_consecutive_edge {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o) (s t : ComplementaryArcInterval)
    (hs : s∈actualArcMeshParameters hX d) (ht : t∈actualArcMeshParameters hX d)
    (hst : (s:ℝ)<t)
    (hgap : ∀r∈actualArcMeshParameters hX d,¬((s:ℝ)<r ∧ (r:ℝ)<t)) :
    ∃S∈(actualOriginalPlaneMesh (o:=o) hX).facets,
      complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd) s∈S ∧
      complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd) t∈S := by
  let r : ComplementaryArcInterval := ⟨((s:ℝ)+t)/2,by constructor <;> linarith [s.property.1,t.property.2]⟩
  have hsr : (s:ℝ)<r := by dsimp only [r];linarith
  have hrt : (r:ℝ)<t := by dsimp only [r];linarith
  have hr : r∉actualArcMeshParameters hX d := fun H=>hgap r H ⟨hsr,hrt⟩
  obtain ⟨S,hS,a,b,ha,hb,har,hrb,hpa,hpb⟩ := actualTraceSubdivision_bracketing_edge hX d r hr
  have has : a=s := by
    apply Subtype.ext
    rcases lt_trichotomy (a:ℝ) s with H|H|H
    · exact (actualTraceSubdivision_no_parameter_between hX d S hS a b hpa hpb s hs H (hsr.trans hrb)).elim
    · exact H
    · exact (hgap a ha ⟨H,har.trans hrt⟩).elim
  have hbt : b=t := by
    apply Subtype.ext
    rcases lt_trichotomy (b:ℝ) t with H|H|H
    · exact (hgap b hb ⟨hsr.trans hrb,H⟩).elim
    · exact H
    · exact (actualTraceSubdivision_no_parameter_between hX d S hS a b hpa hpb t ht (har.trans hrt) H).elim
  exact ⟨S,hS,by rwa [←has],by rwa [←hbt]⟩

#print axioms actualTraceSubdivision_no_parameter_between
#print axioms actualTraceSubdivision_bracketing_edge
#print axioms actualTraceSubdivision_consecutive_edge
end
end Erdos1084.PaperBCompletion
