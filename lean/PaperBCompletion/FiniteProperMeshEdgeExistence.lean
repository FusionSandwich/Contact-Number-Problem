import PaperBCompletion.FiniteProperMeshEdgeNeighborhood
import PaperBCompletion.ActualDartRegionInjectiveExposedFaces

/-! Every actual mesh edge has another incident facet. Both the separating
functional and the nearby point across that plane are derived, not supplied. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set Classical
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 500000

theorem finiteMesh_edge_support (a b c u v : Pt) (h : ActualProperConeTriangle a b c)
    (hu : u∈({a,b,c}:Set Pt)) (hv : v∈({a,b,c}:Set Pt)) :
    ∃L : Pt →ₗ[ℝ] ℝ,L≠0 ∧ L u=0 ∧ L v=0 ∧
      (∀p∈nonnegativeThreeCone a b c,0≤L p) := by
  obtain ⟨L,hLn,hLv,hface⟩ := faceSupport_common_face_exposed a b c u v v h.independent
  have hnot : ∃w∈({a,b,c}:Set Pt),w∉({u,v}:Set Pt) := by
    by_contra! H
    obtain ⟨hab,hac,hbc⟩ := properSplit_literal_distinct a b c h.independent
    have ha := H a (by simp)
    have hb := H b (by simp)
    have hc := H c (by simp)
    rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hc with hc|hc <;> simp_all
  refine ⟨L,?_,?_,?_,hLn⟩
  · intro he
    obtain ⟨w,hw,hwn⟩ := hnot
    have hz : L w=0 := by rw [he,LinearMap.zero_apply]
    have H := (hLv w hw).mp hz
    exact hwn (by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff,or_self] using H)
  · exact (hLv u hu).mpr (by simp)
  · exact (hLv v hv).mpr (by simp)

theorem finiteMesh_edge_negative_facet {ι : Type*} [Fintype ι]
    (T : ι → Pt×Pt×Pt)
    (hT : ∀i,ActualProperConeTriangle (T i).1 (T i).2.1 (T i).2.2)
    (hconf : ∀i j,ConeTrianglesConforming (T i).1 (T i).2.1 (T i).2.2
      (T j).1 (T j).2.1 (T j).2.2)
    (hcover : (⋃i,sphericalMinorTriangle (T i).1 (T i).2.1 (T i).2.2)=univ)
    (i : ι) (u v : Pt) (hu : u∈finiteMeshTripleVertices (T i))
    (hv : v∈finiteMeshTripleVertices (T i))
    (L : Pt →ₗ[ℝ] ℝ) (hL : L≠0) (hLu : L u=0) (hLv : L v=0) :
    ∃j,u∈finiteMeshTripleVertices (T j) ∧ v∈finiteMeshTripleVertices (T j) ∧
      ∃w∈finiteMeshTripleVertices (T j),L w<0 := by
  obtain ⟨C,hC0,hC1,hC⟩ := finiteMesh_edge_midpoint_uniform_clearance T hT hconf i u v hu hv
  have hn := finiteMesh_edge_sum_norm_pos _ _ _ u v (hT i) hu hv
  have hm : ‖rayPoint (u+v)‖=1 := by
    rw [rayPoint,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hn,inv_mul_cancel₀ hn.ne']
  have hLm : L (rayPoint (u+v))=0 := by
    simp only [rayPoint,_root_.map_smul,map_add,hLu,hLv,add_zero,smul_zero]
  obtain ⟨p,hp,hpL⟩ := (finiteMesh_cap_both_sides (rayPoint (u+v)) hm L hL hLm C hC0 hC1).2
  have hpU : p∈⋃j,sphericalMinorTriangle (T j).1 (T j).2.1 (T j).2.2 := by rw [hcover];trivial
  obtain ⟨j,hpj⟩ := Set.mem_iUnion.mp hpU
  obtain ⟨huj,hvj⟩ := hC p hp j hpj
  refine ⟨j,huj,hvj,?_⟩
  by_contra! H
  have hLa := H (T j).1 (by simp [finiteMeshTripleVertices])
  have hLb := H (T j).2.1 (by simp [finiteMeshTripleVertices])
  have hLc := H (T j).2.2 (by simp [finiteMeshTripleVertices])
  obtain ⟨A,B,C,hA,hB,hC,he⟩ := hpj
  have hnonneg : 0≤L (p:Pt) := by
    rw [he,map_add,map_add,_root_.map_smul,_root_.map_smul,_root_.map_smul]
    simp only [smul_eq_mul]
    exact add_nonneg (add_nonneg (mul_nonneg hA hLa) (mul_nonneg hB hLb)) (mul_nonneg hC hLc)
  exact (not_lt_of_ge hnonneg hpL)

theorem finiteProperMesh_edge_has_other_facet {ι : Type*} [Fintype ι]
    (T : ι → Pt×Pt×Pt)
    (hT : ∀i,ActualProperConeTriangle (T i).1 (T i).2.1 (T i).2.2)
    (hconf : ∀i j,ConeTrianglesConforming (T i).1 (T i).2.1 (T i).2.2
      (T j).1 (T j).2.1 (T j).2.2)
    (hcover : (⋃i,sphericalMinorTriangle (T i).1 (T i).2.1 (T i).2.2)=univ)
    (i : ι) (u v : Pt) (hu : u∈finiteMeshTripleVertices (T i))
    (hv : v∈finiteMeshTripleVertices (T i)) :
    ∃j,j≠i ∧ u∈finiteMeshTripleVertices (T j) ∧ v∈finiteMeshTripleVertices (T j) := by
  obtain ⟨L,hL,hLu,hLv,hLn⟩ := finiteMesh_edge_support _ _ _ u v (hT i) hu hv
  obtain ⟨j,huj,hvj,w,hw,hwL⟩ := finiteMesh_edge_negative_facet T hT hconf hcover i u v hu hv L hL hLu hLv
  refine ⟨j,?_,huj,hvj⟩
  intro he
  subst j
  exact (not_lt_of_ge (hLn w (faceSupport_generator_mem _ _ _ w (Or.inr hw))) hwL)

#print axioms finiteMesh_edge_support
#print axioms finiteMesh_edge_negative_facet
#print axioms finiteProperMesh_edge_has_other_facet
end
end Erdos1084.PaperBCompletion
