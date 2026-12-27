import PaperBCompletion.FiniteProperMeshEdgeIncidenceSupport

/-! Actual points on both sides of an edge plane in every sufficiently small
closed cap, and clearance of every facet not containing both endpoints. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set Classical
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 400000

theorem finiteMesh_cap_positive_side (m : Pt) (hm : ‖m‖=1)
    (L : Pt →ₗ[ℝ] ℝ) (hL : L≠0) (hLm : L m=0)
    (c : ℝ) (hc0 : 0<c) (hc1 : c<1) :
    ∃p : UnitDirections, c≤⟪(p:Pt),m⟫ ∧ 0<L (p:Pt) := by
  let w : Pt := (InnerProductSpace.toDual ℝ Pt).symm (LinearMap.toContinuousLinearMap L)
  have hwL (p : Pt) : ⟪w,p⟫=L p := InnerProductSpace.toDual_symm_apply
  have hw0 : w≠0 := by
    intro he
    apply hL
    ext p
    have H := hwL p
    rw [he,inner_zero_left] at H
    exact H.symm
  have hwn : 0<‖w‖ := norm_pos_iff.mpr hw0
  let n : Pt := ‖w‖⁻¹ • w
  have hn : ‖n‖=1 := by
    simp only [n,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hwn,inv_mul_cancel₀ hwn.ne']
  have hnm : ⟪n,m⟫=0 := by
    rw [show n=‖w‖⁻¹ • w from rfl,real_inner_smul_left,hwL,hLm,mul_zero]
  have hmn : ⟪m,n⟫=0 := by simpa only [real_inner_comm] using hnm
  have hLn : 0<L n := by
    have hww : L w=‖w‖^2 := (hwL w).symm.trans (real_inner_self_eq_norm_sq w)
    rw [show n=‖w‖⁻¹ • w from rfl,_root_.map_smul,smul_eq_mul,hww]
    exact mul_pos (inv_pos.mpr hwn) (sq_pos_of_pos hwn)
  let s : ℝ := Real.sqrt (1-c^2)
  have hs2 : s^2=1-c^2 := Real.sq_sqrt (by nlinarith only [hc0,hc1])
  have hs : 0<s := Real.sqrt_pos.mpr (by nlinarith only [hc0,hc1])
  let q : Pt := c • m+s • n
  have hq2 : ‖q‖^2=1 := by
    rw [show q=c • m+s • n from rfl,norm_add_sq_real,norm_smul,norm_smul,
      hm,hn,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hc0,abs_of_pos hs,
      real_inner_smul_left,real_inner_smul_right,hmn]
    nlinarith only [hs2]
  have hq : ‖q‖=1 := by nlinarith only [hq2,norm_nonneg q]
  refine ⟨⟨q,by simpa only [Metric.mem_sphere,dist_zero_right] using hq⟩,?_,?_⟩
  · change c≤⟪q,m⟫
    simp only [q,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hm,hnm]
    norm_num
  · change 0<L q
    change 0<L (c • m+s • n)
    rw [map_add,_root_.map_smul,_root_.map_smul,hLm]
    simpa only [smul_eq_mul,mul_zero,zero_add] using mul_pos hs hLn

theorem finiteMesh_cap_both_sides (m : Pt) (hm : ‖m‖=1)
    (L : Pt →ₗ[ℝ] ℝ) (hL : L≠0) (hLm : L m=0)
    (c : ℝ) (hc0 : 0<c) (hc1 : c<1) :
    (∃p : UnitDirections,c≤⟪(p:Pt),m⟫ ∧ 0<L (p:Pt)) ∧
    (∃p : UnitDirections,c≤⟪(p:Pt),m⟫ ∧ L (p:Pt)<0) := by
  refine ⟨finiteMesh_cap_positive_side m hm L hL hLm c hc0 hc1,?_⟩
  obtain ⟨p,hp,hneg⟩ := finiteMesh_cap_positive_side m hm (-L) (neg_ne_zero.mpr hL)
    (by simpa using hLm) c hc0 hc1
  exact ⟨p,hp,by simpa only [LinearMap.neg_apply,neg_pos] using hneg⟩

theorem finiteMesh_edge_midpoint_uniform_clearance {ι : Type*} [Fintype ι]
    (T : ι → Pt×Pt×Pt)
    (hT : ∀i,ActualProperConeTriangle (T i).1 (T i).2.1 (T i).2.2)
    (hconf : ∀i j,ConeTrianglesConforming (T i).1 (T i).2.1 (T i).2.2
      (T j).1 (T j).2.1 (T j).2.2)
    (i : ι) (u v : Pt) (hu : u∈finiteMeshTripleVertices (T i))
    (hv : v∈finiteMeshTripleVertices (T i)) :
    ∃c0 : ℝ,0<c0 ∧ c0<1 ∧ ∀p:UnitDirections,c0≤⟪(p:Pt),rayPoint (u+v)⟫ →
      ∀j,p∈sphericalMinorTriangle (T j).1 (T j).2.1 (T j).2.2 →
        u∈finiteMeshTripleVertices (T j) ∧ v∈finiteMeshTripleVertices (T j) := by
  classical
  have hn := finiteMesh_edge_sum_norm_pos _ _ _ u v (hT i) hu hv
  have hm : ‖rayPoint (u+v)‖=1 := by
    rw [rayPoint,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hn,inv_mul_cancel₀ hn.ne']
  let M : UnitDirections := ⟨rayPoint (u+v),by simpa only [Metric.mem_sphere,dist_zero_right] using hm⟩
  have H (j : ι) : ∃c0 : ℝ,0<c0 ∧ c0<1 ∧ ∀p:UnitDirections,
      c0≤⟪(p:Pt),rayPoint (u+v)⟫ →
      p∈sphericalMinorTriangle (T j).1 (T j).2.1 (T j).2.2 →
      u∈finiteMeshTripleVertices (T j) ∧ v∈finiteMeshTripleVertices (T j) := by
    by_cases hj : u∈finiteMeshTripleVertices (T j) ∧ v∈finiteMeshTripleVertices (T j)
    · exact ⟨1/2,by norm_num,by norm_num,fun _ _ _=>hj⟩
    · have hnot : M∉sphericalMinorTriangle (T j).1 (T j).2.1 (T j).2.2 := by
        intro hp
        exact hj (finiteMesh_midpoint_shared_endpoints _ _ _ _ _ _ u v (hT i) (hconf i j) hu hv hp)
      obtain ⟨c0,hc0,hc1,H⟩ := finiteMesh_closed_cap_subset_open M _
        (actual_proper_triangle_isClosed (hT j)).isOpen_compl hnot
      exact ⟨c0,hc0,hc1,fun p hp hf=>False.elim (H p hp hf)⟩
  choose c hc0 hc1 hcap using H
  obtain ⟨C,hC0,hC1,hC⟩ := finiteMesh_uniform_threshold (Finset.univ:Finset ι) c (fun j _=>hc1 j)
  exact ⟨C,hC0,hC1,fun p hp j hf=>hcap j p ((hC j (Finset.mem_univ j)).trans hp) hf⟩

#print axioms finiteMesh_cap_positive_side
#print axioms finiteMesh_cap_both_sides
#print axioms finiteMesh_edge_midpoint_uniform_clearance
end
end Erdos1084.PaperBCompletion
