import PaperBCompletion.ActualTraceSubdivisionStrictEdge
import PaperBCompletion.ActualTraceSubdivisionIncidence
import PaperBCompletion.FiniteProperMeshAnglesNeighborhood

/-! At a strict ORIGINAL short-arc point, a derived actual closed cap sees
exactly its supporting great circle in the FULL original trace. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 600000

def auxiliarySameEdge {X : Finset Pt} {o : Pt} (d e : ActualStarDart X o) : Prop :=
  (e.fst=d.fst ∧ e.snd=d.snd) ∨ (e.fst=d.snd ∧ e.snd=d.fst)

def auxiliaryOtherTrace {X : Finset Pt} {o : Pt} (d : ActualStarDart X o) : Set UnitDirections :=
  Set.range (@complementaryVertexDirection X o) ∪
    ⋃e : ActualStarDart X o,if auxiliarySameEdge d e then ∅ else
      sphericalMinorArc (contactStarRay e.fst) (contactStarRay e.snd)

theorem auxiliaryOtherTrace_isClosed {X : Finset Pt} {o : Pt} (d : ActualStarDart X o) :
    IsClosed (auxiliaryOtherTrace d) := by
  apply (Set.finite_range (@complementaryVertexDirection X o)).isClosed.union
  apply isClosed_iUnion_of_finite
  intro e
  split_ifs
  · exact isClosed_empty
  · exact (complementary_sphericalArc_isCompact _ _ (contactStarRay_norm _) (contactStarRay_norm _)
      e.adj.2.le).isClosed

theorem auxiliary_strict_point_not_other {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) (p : UnitDirections)
    (hp : (p:Pt)∈contactShortArc d.fst d.snd)
    (hp0 : (p:Pt)≠contactStarRay d.fst) (hp1 : (p:Pt)≠contactStarRay d.snd) :
    p∉auxiliaryOtherTrace d := by
  rintro (hvertex|hother)
  · obtain ⟨u,hu⟩ := hvertex
    have huval : contactStarRay u=(p:Pt) := congrArg Subtype.val hu
    have huArc : contactStarRay u∈contactShortArc d.fst d.snd := by rwa [huval]
    rcases actualTraceSubdivision_original_vertex_on_arc hX d u huArc with H|H
    · exact hp0 (huval.symm.trans (congrArg contactStarRay H))
    · exact hp1 (huval.symm.trans (congrArg contactStarRay H))
  · obtain ⟨e,he⟩ := Set.mem_iUnion.mp hother
    by_cases hsame : auxiliarySameEdge d e
    · simp only [if_pos hsame,Set.mem_empty_iff_false] at he
    · have hpE : (p:Pt)∈contactShortArc e.fst e.snd := by
        rw [if_neg hsame] at he
        exact he
      exact hsame (actualTraceSubdivision_strict_arc_unique hX d e p.val hp hpE hp0 hp1)

theorem auxiliary_normal_endpoint {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) :
    ⟪complementaryEdgeNormal hX d,contactStarRay d.fst⟫=0 ∧
      ⟪complementaryEdgeNormal hX d,contactStarRay d.snd⟫=0 := by
  constructor
  · have H : complementaryVertexDirection d.fst∈sphericalMinorArc (contactStarRay d.fst) (contactStarRay d.snd) := by
      refine ⟨1,0,by norm_num,by norm_num,by norm_num,?_⟩
      simp [rayPoint,contactStarRay_norm,complementaryVertexDirection]
    exact (complementaryEdgeNormal_spec hX d).2 H
  · have H : complementaryVertexDirection d.snd∈sphericalMinorArc (contactStarRay d.fst) (contactStarRay d.snd) := by
      refine ⟨0,1,by norm_num,by norm_num,by norm_num,?_⟩
      simp [rayPoint,contactStarRay_norm,complementaryVertexDirection]
    exact (complementaryEdgeNormal_spec hX d).2 H

theorem actual_auxiliary_trace_cap_local {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) (p : UnitDirections)
    (hp : (p:Pt)∈contactShortArc d.fst d.snd)
    (hp0 : (p:Pt)≠contactStarRay d.fst) (hp1 : (p:Pt)≠contactStarRay d.snd) :
    ∃c0 : ℝ,0<c0 ∧ c0<1 ∧ ∀c : ℝ,c0≤c → c≤1 → ∀q : UnitDirections,
      c≤⟪(q:Pt),(p:Pt)⟫ →
      (q∈actualSphericalTrace X o ↔ ⟪complementaryEdgeNormal hX d,(q:Pt)⟫=0) := by
  have hcL : -1<⟪contactStarRay d.fst,contactStarRay d.snd⟫ := by linarith [d.adj.2.le]
  have hcU : ⟪contactStarRay d.fst,contactStarRay d.snd⟫<1 :=
    lt_of_le_of_lt (contactStarRay_inner_le_half hX _ _ d.adj.1) (by norm_num)
  obtain ⟨M,_,hMu,hMv⟩ := actualEndpointPlane_exists hX d.fst d.snd hcL hcU
  obtain ⟨N,_,hNv,hNu⟩ := actualEndpointPlane_exists hX d.snd d.fst
    (by simpa only [real_inner_comm] using hcL) (by simpa only [real_inner_comm] using hcU)
  obtain ⟨A,B,hA,hB,hrep⟩ := actualTraceSubdivision_edge_positive_coefficients _ _
    (contactStarRay_norm _) (contactStarRay_norm _) (by linarith [d.adj.2.le]) p hp hp0 hp1
  have hMp : 0<M (p:Pt) := by
    rw [hrep,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hMu,mul_zero,zero_add]
    exact mul_pos hB hMv
  have hNp : 0<N (p:Pt) := by
    rw [hrep,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hNv,mul_zero,add_zero]
    exact mul_pos hA hNu
  let O : Set UnitDirections := {q|0<M (q:Pt) ∧ 0<N (q:Pt)}∩(auxiliaryOtherTrace d)ᶜ
  have hOM : Continuous (fun q : UnitDirections=>M (q:Pt)) :=
    M.continuous_of_finiteDimensional.comp continuous_subtype_val
  have hON : Continuous (fun q : UnitDirections=>N (q:Pt)) :=
    N.continuous_of_finiteDimensional.comp continuous_subtype_val
  have hOpen : IsOpen O := by
    have h1 : IsOpen {q : UnitDirections | 0 < M (q:Pt)} := isOpen_lt continuous_const hOM
    have h2 : IsOpen {q : UnitDirections | 0 < N (q:Pt)} := isOpen_lt continuous_const hON
    exact (h1.inter h2).inter (auxiliaryOtherTrace_isClosed d).isOpen_compl
  have hpO : p∈O := ⟨⟨hMp,hNp⟩,auxiliary_strict_point_not_other hX d p hp hp0 hp1⟩
  obtain ⟨c0,hc0,hc1,Hcap⟩ := finiteMesh_closed_cap_subset_open p O hOpen hpO
  refine ⟨c0,hc0,hc1,?_⟩
  intro c hc _ q hq
  obtain ⟨⟨hqM,hqN⟩,hqOther⟩ := Hcap q (hc.trans hq)
  constructor
  · rintro (hqV|hqE)
    · exact (hqOther (Or.inl hqV)).elim
    · obtain ⟨e,he⟩ := Set.mem_iUnion.mp hqE
      by_cases hsame : auxiliarySameEdge d e
      · have hqd : q∈sphericalMinorArc (contactStarRay d.fst) (contactStarRay d.snd) := by
          rcases hsame with ⟨h0,h1⟩|⟨h0,h1⟩
          · simpa only [h0,h1] using he
          · have he' : (q:Pt)∈contactShortArc d.snd d.fst := by
              simp only [h0,h1] at he
              exact he
            rwa [actualTraceSubdivision_arc_comm] at he'
        exact (complementaryEdgeNormal_spec hX d).2 hqd
      · exact (hqOther (Or.inr (Set.mem_iUnion.mpr ⟨e,by simpa only [if_neg hsame] using he⟩))).elim
  · intro hplane
    have hcsq : ⟪contactStarRay d.fst,contactStarRay d.snd⟫^2<1 := by
      nlinarith [d.adj.2.le,contactStarRay_inner_le_half hX _ _ d.adj.1]
    obtain ⟨hnu,hnv⟩ := auxiliary_normal_endpoint hX d
    have hArc := (arcPair_halfspaces _ _ _ (contactStarRay_norm _) (contactStarRay_norm _) hcsq
      (complementaryEdgeNormal_spec hX d).1 hnu hnv M N hMu hMv hNv hNu q).mpr
        ⟨hplane,hqM.le,hqN.le⟩
    exact Or.inr (Set.mem_iUnion.mpr ⟨d,hArc⟩)

#print axioms auxiliaryOtherTrace_isClosed
#print axioms auxiliary_strict_point_not_other
#print axioms auxiliary_normal_endpoint
#print axioms actual_auxiliary_trace_cap_local
end
end Erdos1084.PaperBCompletion
