import PaperBCompletion.FiniteProperMeshDualEndpoints
import PaperBCompletion.FiniteProperMeshEdgeNeighborhood
import PaperBCompletion.FiniteProperMeshEdgeUniquenessReorder

/-! Actual one-sided closed-cap coverage at a mesh-edge midpoint. The
two facets are selected from the derived exact-two incidence theorem;
their orientation is determined by a genuine nonzero supporting linear
functional. No local half-disk or local facet coverage is assumed. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set Classical
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

theorem finiteMesh_linear_nonneg_on_cone (u v a p : Pt) (L : Pt →ₗ[ℝ] ℝ)
    (hu : 0≤L u) (hv : 0≤L v) (ha : 0≤L a)
    (hp : p∈nonnegativeThreeCone u v a) : 0≤L p := by
  obtain ⟨A,B,C,hA,hB,hC,hp⟩ := hp
  rw [hp,map_add,map_add,_root_.map_smul,_root_.map_smul,_root_.map_smul]
  exact add_nonneg (add_nonneg (mul_nonneg hA hu) (mul_nonneg hB hv)) (mul_nonneg hC ha)

private theorem oriented_edge_halfcaps {ι : Type*} [Fintype ι]
    (T : ι → Pt×Pt×Pt)
    (hT : ∀i,ActualProperConeTriangle (T i).1 (T i).2.1 (T i).2.2)
    (hc : ∀i j,ConeTrianglesConforming (T i).1 (T i).2.1 (T i).2.2
      (T j).1 (T j).2.1 (T j).2.2)
    (hcover : (⋃i,sphericalMinorTriangle (T i).1 (T i).2.1 (T i).2.2)=univ)
    (i j : ι) (u v a b : Pt)
    (hi : finiteMeshTripleVertices (T i)=({u,v,a}:Set Pt))
    (hj : finiteMeshTripleVertices (T j)=({u,v,b}:Set Pt))
    (hpair : ∀k,(u∈finiteMeshTripleVertices (T k) ∧ v∈finiteMeshTripleVertices (T k)) ↔ k=i ∨ k=j)
    (L : Pt →ₗ[ℝ] ℝ) (hu : L u=0) (hv : L v=0) (ha : 0<L a) (hb : L b<0) :
    ∃c0 : ℝ,0<c0 ∧ c0<1 ∧ ∀p : UnitDirections,
      c0≤⟪(p:Pt),rayPoint (u+v)⟫ →
      (0<L (p:Pt) → p∈sphericalMinorTriangle (T i).1 (T i).2.1 (T i).2.2) ∧
      (L (p:Pt)<0 → p∈sphericalMinorTriangle (T j).1 (T j).2.1 (T j).2.2) := by
  have hui : u∈finiteMeshTripleVertices (T i) := by rw [hi];simp
  have hvi : v∈finiteMeshTripleVertices (T i) := by rw [hi];simp
  obtain ⟨c0,hc0,hc1,H⟩ := finiteMesh_edge_midpoint_uniform_clearance T hT hc i u v hui hvi
  have Hpos (p : UnitDirections) (hp : p∈sphericalMinorTriangle (T i).1 (T i).2.1 (T i).2.2) :
      0≤L (p:Pt) := by
    have hp' : (p:Pt)∈nonnegativeThreeCone u v a := by
      change (p:Pt)∈coneClipTripleCone (u,v,a)
      rw [←finiteMesh_cone_vertex_set_congr (T i) (u,v,a) hi]
      exact hp
    exact finiteMesh_linear_nonneg_on_cone u v a p.val L hu.ge hv.ge ha.le hp'
  have Hneg (p : UnitDirections) (hp : p∈sphericalMinorTriangle (T j).1 (T j).2.1 (T j).2.2) :
      L (p:Pt)≤0 := by
    have hp' : (p:Pt)∈nonnegativeThreeCone u v b := by
      change (p:Pt)∈coneClipTripleCone (u,v,b)
      rw [←finiteMesh_cone_vertex_set_congr (T j) (u,v,b) hj]
      exact hp
    have hn := finiteMesh_linear_nonneg_on_cone u v b p.val (-L)
      (by simp [hu]) (by simp [hv]) (by simpa using hb.le) hp'
    simpa only [LinearMap.neg_apply,neg_nonneg] using hn
  refine ⟨c0,hc0,hc1,?_⟩
  intro p hp
  have hpU : p∈⋃k,sphericalMinorTriangle (T k).1 (T k).2.1 (T k).2.2 := by rw [hcover];trivial
  obtain ⟨k,hpk⟩ := Set.mem_iUnion.mp hpU
  have hk := (hpair k).mp (H p hp k hpk)
  constructor
  · intro hpos
    rcases hk with rfl|rfl
    · exact hpk
    · exact False.elim ((not_lt_of_ge (Hneg p hpk)) hpos)
  · intro hneg
    rcases hk with rfl|rfl
    · exact False.elim ((not_lt_of_ge (Hpos p hpk)) hneg)
    · exact hpk

theorem finiteProperMesh_edge_halfcaps {ι : Type*} [Fintype ι]
    (T : ι → Pt×Pt×Pt)
    (hT : ∀i,ActualProperConeTriangle (T i).1 (T i).2.1 (T i).2.2)
    (hd : ∀i j,i≠j → finiteMeshTripleVertices (T i)≠finiteMeshTripleVertices (T j))
    (hc : ∀i j,ConeTrianglesConforming (T i).1 (T i).2.1 (T i).2.2
      (T j).1 (T j).2.1 (T j).2.2)
    (hcover : (⋃i,sphericalMinorTriangle (T i).1 (T i).2.1 (T i).2.2)=univ)
    (u v : Pt) (huv : u≠v)
    (hUV : ∃i,u∈finiteMeshTripleVertices (T i) ∧ v∈finiteMeshTripleVertices (T i))
    (L : Pt →ₗ[ℝ] ℝ) (hL : L≠0) (hu : L u=0) (hv : L v=0) :
    ∃i j : ι,∃c0 : ℝ,i≠j ∧ 0<c0 ∧ c0<1 ∧
      (∀k,(u∈finiteMeshTripleVertices (T k) ∧ v∈finiteMeshTripleVertices (T k)) ↔ k=i ∨ k=j) ∧
      ∀p : UnitDirections,c0≤⟪(p:Pt),rayPoint (u+v)⟫ →
        (0<L (p:Pt) → p∈sphericalMinorTriangle (T i).1 (T i).2.1 (T i).2.2) ∧
        (L (p:Pt)<0 → p∈sphericalMinorTriangle (T j).1 (T j).2.1 (T j).2.2) := by
  classical
  have he : ({u,v}:Finset Pt)∈finiteMeshEdgeFinset T := by
    obtain ⟨k,huk,hvk⟩ := hUV
    exact (finiteMesh_edgeFinset_mem T _).mpr
      ⟨k,(finiteMesh_pair_mem_facet_edges (T k) u v huv).mpr ⟨huk,hvk⟩⟩
  obtain ⟨i,j,hij,Hpair⟩ := finiteMesh_edge_facet_pair_exists T hT hd hc hcover {u,v} he
  have Hpair' (k : ι) : (u∈finiteMeshTripleVertices (T k) ∧ v∈finiteMeshTripleVertices (T k)) ↔ k=i ∨ k=j :=
    (finiteMesh_pair_mem_facet_edges (T k) u v huv).symm.trans (Hpair k)
  have hi := (Hpair' i).mpr (Or.inl rfl)
  have hj := (Hpair' j).mpr (Or.inr rfl)
  obtain ⟨a,ha,hiA⟩ := finiteMesh_reorder_literal_edge (T i) (hT i) u v hi.1 hi.2 huv
  obtain ⟨b,hb,hjB⟩ := finiteMesh_reorder_literal_edge (T j) (hT j) u v hj.1 hj.2 huv
  have hab : a≠b := by
    intro heq
    exact hd i j hij (hiA.trans (by rw [heq,←hjB]))
  have hconf : ConeTrianglesConforming u v a u v b :=
    finiteMesh_conforming_vertex_set_congr (T i) (T j) (u,v,a) (u,v,b) hiA hjB (hc i j)
  have hLa : L a≠0 := fun hz=>hL (properSplit_linear_zero L u v a ha.independent hu hv hz)
  by_cases hpos : 0<L a
  · have hneg := finiteMesh_edge_other_negative u v a b ha.independent hb.independent hab hconf L hu hv hpos
    obtain ⟨c0,hc0,hc1,H⟩ := oriented_edge_halfcaps T hT hc hcover i j u v a b hiA hjB Hpair' L hu hv hpos hneg
    exact ⟨i,j,c0,hij,hc0,hc1,Hpair',H⟩
  · have hneg : L a<0 := lt_of_le_of_ne (le_of_not_gt hpos) hLa
    have hposb : 0<L b := by
      have H := finiteMesh_edge_other_negative u v a b ha.independent hb.independent hab hconf (-L)
        (by simpa using hu) (by simpa using hv) (by simpa using hneg)
      simpa only [LinearMap.neg_apply,neg_lt_zero] using H
    have Hpair'' (k : ι) : (u∈finiteMeshTripleVertices (T k) ∧ v∈finiteMeshTripleVertices (T k)) ↔ k=j ∨ k=i :=
      (Hpair' k).trans or_comm
    obtain ⟨c0,hc0,hc1,H⟩ := oriented_edge_halfcaps T hT hc hcover j i u v b a hjB hiA Hpair'' L hu hv hposb hneg
    exact ⟨j,i,c0,hij.symm,hc0,hc1,Hpair'',H⟩

#print axioms finiteMesh_linear_nonneg_on_cone
#print axioms finiteProperMesh_edge_halfcaps
end
end Erdos1084.PaperBCompletion
