import PaperBCompletion.FiniteProperMeshAnglesSupport
import PaperBCompletion.ActualProperConeSplitSphere

/-! Opposite-side incidence at a literal shared edge, by an actual
same-side cone-overlap construction. No mesh incidence count is assumed. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set Classical
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

theorem finiteMesh_edge_basis_coordinates (u v a p : Pt)
    (h : LinearIndependent ℝ ![u,v,a]) :
    ∃α β γ : ℝ,p=α • u+β • v+γ • a := by
  let B := basisOfLinearIndependentOfCardEqFinrank h (by simp [Pt])
  have hB (i : Fin 3) : B i=![u,v,a] i := by simp [B]
  refine ⟨B.repr p 0,B.repr p 1,B.repr p 2,?_⟩
  have H := B.sum_repr p
  simp_rw [hB] at H
  simpa [Fin.sum_univ_succ,add_assoc] using H.symm

theorem finiteMesh_edge_same_side_overlap (u v a b : Pt)
    (h : LinearIndependent ℝ ![u,v,a]) (L : Pt →ₗ[ℝ] ℝ)
    (hu : L u=0) (hv : L v=0) (ha : 0<L a) (hb : 0<L b) :
    ∃p : Pt,p∈nonnegativeThreeCone u v a ∧ p∈nonnegativeThreeCone u v b ∧ 0<L p := by
  obtain ⟨α,β,γ,hbcoord⟩ := finiteMesh_edge_basis_coordinates u v a b h
  have hγ : L b=γ*L a := by
    have H := congrArg L hbcoord
    simpa only [map_add,_root_.map_smul,hu,hv,smul_eq_mul,mul_zero,zero_add] using H
  have hγpos : 0<γ := by
    by_contra H
    have hn := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt H) ha.le
    linarith only [hγ,hb,hn]
  let M : ℝ := max (-α) 0
  let N : ℝ := max (-β) 0
  have hM : 0≤M := le_max_right _ _
  have hN : 0≤N := le_max_right _ _
  have hα : 0≤M+α := by have H : -α≤M := le_max_left _ _;linarith only [H]
  have hβ : 0≤N+β := by have H : -β≤N := le_max_left _ _;linarith only [H]
  refine ⟨M • u+N • v+b,⟨M+α,N+β,γ,hα,hβ,hγpos.le,?_⟩,
    ⟨M,N,1,hM,hN,by norm_num,by simp⟩,?_⟩
  · rw [hbcoord]
    module
  · simpa only [map_add,_root_.map_smul,hu,hv,smul_eq_mul,mul_zero,zero_add] using hb

theorem finiteMesh_edge_common_cone (u v a b : Pt)
    (h : LinearIndependent ℝ ![u,v,a]) (hab : a≠b)
    (hc : ConeTrianglesConforming u v a u v b) :
    nonnegativeThreeCone u v a∩nonnegativeThreeCone u v b=nonnegativeThreeCone u v 0 := by
  obtain ⟨_,hua,hva⟩ := properSplit_literal_distinct u v a h
  simpa [ConeTrianglesConforming,coneCommonFace,Ne.symm hua,Ne.symm hva,hab] using hc

theorem finiteMesh_edge_other_negative (u v a b : Pt)
    (h1 : LinearIndependent ℝ ![u,v,a]) (h2 : LinearIndependent ℝ ![u,v,b])
    (hab : a≠b) (hc : ConeTrianglesConforming u v a u v b)
    (L : Pt →ₗ[ℝ] ℝ) (hu : L u=0) (hv : L v=0) (ha : 0<L a) : L b<0 := by
  have hb0 : L b≠0 := by
    intro he
    have hz := properSplit_linear_zero L u v b h2 hu hv he
    have H : L a=0 := by rw [hz,LinearMap.zero_apply]
    linarith only [H,ha]
  by_contra H
  have hb : 0<L b := lt_of_le_of_ne (le_of_not_gt H) (Ne.symm hb0)
  obtain ⟨p,hp1,hp2,hpL⟩ := finiteMesh_edge_same_side_overlap u v a b h1 L hu hv ha hb
  have hp : p∈nonnegativeThreeCone u v 0 := by
    rw [←finiteMesh_edge_common_cone u v a b h1 hab hc]
    exact ⟨hp1,hp2⟩
  obtain ⟨A,B,C,hA,hB,hC,hp⟩ := hp
  have hz : L p=0 := by
    rw [hp,map_add,map_add,_root_.map_smul,_root_.map_smul,_root_.map_smul,hu,hv,map_zero]
    simp
  linarith only [hz,hpL]

/-- The supporting functional is genuinely derived from the first facet. -/
theorem finiteMesh_edge_opposite_support (u v a b : Pt)
    (h1 : LinearIndependent ℝ ![u,v,a]) (h2 : LinearIndependent ℝ ![u,v,b])
    (hab : a≠b) (hc : ConeTrianglesConforming u v a u v b) :
    ∃L : Pt →ₗ[ℝ] ℝ,L u=0 ∧ L v=0 ∧ L a=1 ∧ L b<0 := by
  obtain ⟨L,hL⟩ := faceSupport_coordinate ![u,v,a] h1 (2:Fin 3)
  have hu : L u=0 := by simpa using hL 0
  have hv : L v=0 := by simpa using hL 1
  have ha : L a=1 := by simpa using hL 2
  exact ⟨L,hu,hv,ha,finiteMesh_edge_other_negative u v a b h1 h2 hab hc L hu hv (by rw [ha];norm_num)⟩

#print axioms finiteMesh_edge_same_side_overlap
#print axioms finiteMesh_edge_other_negative
#print axioms finiteMesh_edge_opposite_support
end
end Erdos1084.PaperBCompletion
