import PaperBCompletion.IncidentArcs

/-! Symmetric actual cutting points shared by adjacent spherical triangles.
All points are constructed from the original linear functional and endpoints.
No supplied mesh vertex, nonzero cut, or uniqueness premise occurs. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 2048

def planeEdgeCutVector (L : Pt →ₗ[ℝ] ℝ) (u v : Pt) : Pt :=
  |L v| • u+|L u| • v

def planeEdgeCutPoint (L : Pt →ₗ[ℝ] ℝ) (u v : Pt) : Pt :=
  rayPoint (planeEdgeCutVector L u v)

theorem planeEdgeCutVector_symm (L : Pt →ₗ[ℝ] ℝ) (u v : Pt) :
    planeEdgeCutVector L u v=planeEdgeCutVector L v u := by
  simp only [planeEdgeCutVector,add_comm]

theorem planeEdgeCutPoint_symm (L : Pt →ₗ[ℝ] ℝ) (u v : Pt) :
    planeEdgeCutPoint L u v=planeEdgeCutPoint L v u := by
  simp only [planeEdgeCutPoint,planeEdgeCutVector_symm L u v]

theorem planeEdgeCutVector_pos_neg (L : Pt →ₗ[ℝ] ℝ) (u v : Pt)
    (hu : 0<L u) (hv : L v<0) :
    planeEdgeCutVector L u v=(-L v) • u+(L u) • v := by
  simp only [planeEdgeCutVector,abs_of_neg hv,abs_of_pos hu]

theorem plane_two_nonnegative_norm_pos (u v : Pt) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hc : 0≤⟪u,v⟫) (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hs : 0<a+b) :
    0<‖a • u+b • v‖ := by
  apply norm_pos_iff.mpr
  intro he
  have huu : ⟪u,u⟫=(1 : ℝ) := by rw [real_inner_self_eq_norm_sq,hu];norm_num
  have hvv : ⟪v,v⟫=(1 : ℝ) := by rw [real_inner_self_eq_norm_sq,hv];norm_num
  have H := congrArg (fun p : Pt => ⟪u,p⟫) he
  have K := congrArg (fun p : Pt => ⟪v,p⟫) he
  simp only [inner_add_right,real_inner_smul_right,huu,hvv,mul_one,inner_zero_right] at H K
  rw [real_inner_comm u v] at K
  have hbc := mul_nonneg hb hc
  have hac := mul_nonneg ha hc
  linarith only [H,K,hbc,hac,hs]

theorem planeEdgeCutVector_norm_pos (L : Pt →ₗ[ℝ] ℝ) (u v : Pt)
    (hu : ‖u‖=1) (hv : ‖v‖=1) (hc : 0≤⟪u,v⟫)
    (hLu : 0<L u) (hLv : L v<0) : 0<‖planeEdgeCutVector L u v‖ := by
  apply plane_two_nonnegative_norm_pos u v hu hv hc _ _ (abs_nonneg _) (abs_nonneg _)
  exact add_pos (abs_pos.mpr hLv.ne) (abs_pos.mpr hLu.ne')

theorem planeEdgeCutPoint_norm (L : Pt →ₗ[ℝ] ℝ) (u v : Pt)
    (hu : ‖u‖=1) (hv : ‖v‖=1) (hc : 0≤⟪u,v⟫)
    (hLu : 0<L u) (hLv : L v<0) : ‖planeEdgeCutPoint L u v‖=1 := by
  have hn := planeEdgeCutVector_norm_pos L u v hu hv hc hLu hLv
  simp only [planeEdgeCutPoint,rayPoint,norm_smul,Real.norm_eq_abs,abs_inv,
    abs_of_pos hn,inv_mul_cancel₀ hn.ne']

theorem planeEdgeCutVector_on_plane (L : Pt →ₗ[ℝ] ℝ) (u v : Pt)
    (hu : 0<L u) (hv : L v<0) : L (planeEdgeCutVector L u v)=0 := by
  rw [planeEdgeCutVector_pos_neg L u v hu hv,map_add,map_smul,map_smul]
  simp only [smul_eq_mul]
  ring

theorem planeEdgeCutPoint_on_plane (L : Pt →ₗ[ℝ] ℝ) (u v : Pt)
    (hu : 0<L u) (hv : L v<0) : L (planeEdgeCutPoint L u v)=0 := by
  change L (‖planeEdgeCutVector L u v‖⁻¹ • planeEdgeCutVector L u v)=0
  rw [map_smul,planeEdgeCutVector_on_plane L u v hu hv]
  simp

theorem planeEdgeCutPoint_mem_minorArc (L : Pt →ₗ[ℝ] ℝ) (u v : Pt)
    (hu : 0<L u) (hv : L v<0) : planeEdgeCutPoint L u v∈minorArc u v := by
  exact ⟨|L v|,|L u|,abs_nonneg _,abs_nonneg _,
    add_pos (abs_pos.mpr hv.ne) (abs_pos.mpr hu.ne'),rfl⟩

theorem planeEdgeCutPoint_left_zero (L : Pt →ₗ[ℝ] ℝ) (u v : Pt)
    (hu : ‖u‖=1) (hLu : L u=0) (hLv : L v≠0) : planeEdgeCutPoint L u v=u := by
  simp only [planeEdgeCutPoint,planeEdgeCutVector,hLu,abs_zero,zero_smul,add_zero]
  rw [rayPoint_pos_smul _ (abs_pos.mpr hLv) _]
  simp only [rayPoint,hu,inv_one,one_smul]

theorem planeEdgeCutPoint_right_zero (L : Pt →ₗ[ℝ] ℝ) (u v : Pt)
    (hv : ‖v‖=1) (hLv : L v=0) (hLu : L u≠0) : planeEdgeCutPoint L u v=v := by
  rw [planeEdgeCutPoint_symm L u v]
  exact planeEdgeCutPoint_left_zero L v u hv hLv hLu

theorem planeEdgeCutPoint_unique (L : Pt →ₗ[ℝ] ℝ) (u v : Pt)
    (hu : ‖u‖=1) (hv : ‖v‖=1) (hc : 0≤⟪u,v⟫)
    (hLu : 0<L u) (hLv : L v<0) (p : Pt)
    (hp : p∈minorArc u v) (hLp : L p=0) : p=planeEdgeCutPoint L u v := by
  obtain ⟨a,b,ha,hb,hs,hp⟩ := hp
  let w : Pt := a • u+b • v
  have hn : 0<‖w‖ := plane_two_nonnegative_norm_pos u v hu hv hc a b ha hb hs
  rw [hp] at hLp
  change L (‖w‖⁻¹ • w)=0 at hLp
  rw [map_smul,smul_eq_mul] at hLp
  have hLw : L w=0 := (mul_eq_zero.mp hLp).resolve_left (inv_ne_zero hn.ne')
  have hcoef : a*L u+b*L v=0 := by
    simpa only [w,map_add,map_smul,smul_eq_mul] using hLw
  have hbpos : 0<b := by
    by_contra h
    have hb0 : b=0 := le_antisymm (le_of_not_gt h) hb
    rw [hb0,zero_mul,add_zero] at hcoef
    have ha0 := (mul_eq_zero.mp hcoef).resolve_right hLu.ne'
    rw [ha0,hb0] at hs
    norm_num at hs
  have haRel : a=(b*(-L v))/L u :=
    (eq_div_iff hLu.ne').mpr (by nlinarith only [hcoef])
  have hfa : (b/L u)*(-L v)=a := by
    rw [haRel]
    ring
  have he : w=(b/L u) • planeEdgeCutVector L u v := by
    change a • u+b • v=_
    rw [planeEdgeCutVector_pos_neg L u v hLu hLv,smul_add,smul_smul,smul_smul,
      hfa,div_mul_cancel₀ b hLu.ne']
  calc
    p=rayPoint w := hp
    _=rayPoint ((b/L u) • planeEdgeCutVector L u v) := congrArg rayPoint he
    _=rayPoint (planeEdgeCutVector L u v) := rayPoint_pos_smul _ (div_pos hbpos hLu) _

#print axioms planeEdgeCutPoint_norm
#print axioms planeEdgeCutPoint_on_plane
#print axioms planeEdgeCutPoint_mem_minorArc
#print axioms planeEdgeCutPoint_left_zero
#print axioms planeEdgeCutPoint_unique
end
end Erdos1084.PaperBCompletion
