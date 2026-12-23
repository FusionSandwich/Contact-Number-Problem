import PaperBCompletion.ActualDartRightTransportWide

/-! Literal Euclidean cross product and the actual perturbed short-edge
midpoint, with exact orthogonality and norm identities. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section

def rightTransportCross (u v : Pt) : Pt :=
  quadCoord (u 1*v 2-u 2*v 1) (u 2*v 0-u 0*v 2) (u 0*v 1-u 1*v 0)

theorem rightTransport_inner_coords (u v : Pt) :
    ⟪u,v⟫=u 0*v 0+u 1*v 1+u 2*v 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct,Fin.sum_univ_succ]
  ring

private theorem rightTransport_coord (x y z : ℝ) :
    quadCoord x y z 0=x ∧ quadCoord x y z 1=y ∧ quadCoord x y z 2=z := by
  simp [quadCoord,PiLp.single_apply]

theorem rightTransportCross_orthogonal_left (u v : Pt) : ⟪u,rightTransportCross u v⟫=0 := by
  rw [rightTransport_inner_coords]
  simp only [rightTransportCross,(rightTransport_coord _ _ _).1,
    (rightTransport_coord _ _ _).2.1,(rightTransport_coord _ _ _).2.2]
  ring

theorem rightTransportCross_orthogonal_right (u v : Pt) : ⟪v,rightTransportCross u v⟫=0 := by
  rw [rightTransport_inner_coords]
  simp only [rightTransportCross,(rightTransport_coord _ _ _).1,
    (rightTransport_coord _ _ _).2.1,(rightTransport_coord _ _ _).2.2]
  ring

theorem rightTransportCross_norm_sq (u v : Pt) :
    ‖rightTransportCross u v‖^2=‖u‖^2*‖v‖^2-⟪u,v⟫^2 := by
  rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq u,←real_inner_self_eq_norm_sq v]
  simp only [rightTransport_inner_coords,rightTransportCross,(rightTransport_coord _ _ _).1,
    (rightTransport_coord _ _ _).2.1,(rightTransport_coord _ _ _).2.2]
  ring

def rightTransportMidpointVector (u v : Pt) (ε : ℝ) : Pt :=
  u+v-ε • rightTransportCross u v

theorem rightTransportMidpoint_inner_left (u v : Pt) (hu : ‖u‖=1) (ε : ℝ) :
    ⟪u,rightTransportMidpointVector u v ε⟫=1+⟪u,v⟫ := by
  rw [rightTransportMidpointVector,inner_sub_right,inner_add_right,real_inner_smul_right,
    rightTransportCross_orthogonal_left,real_inner_self_eq_norm_sq,hu]
  ring

theorem rightTransportMidpoint_inner_right (u v : Pt) (hv : ‖v‖=1) (ε : ℝ) :
    ⟪v,rightTransportMidpointVector u v ε⟫=1+⟪u,v⟫ := by
  rw [rightTransportMidpointVector,inner_sub_right,inner_add_right,real_inner_smul_right,
    rightTransportCross_orthogonal_right,real_inner_self_eq_norm_sq,hv,real_inner_comm v u]
  ring

theorem rightTransportMidpoint_norm_sq (u v : Pt) (hu : ‖u‖=1) (hv : ‖v‖=1) (ε : ℝ) :
    ‖rightTransportMidpointVector u v ε‖^2=2+2*⟪u,v⟫+ε^2*(1-⟪u,v⟫^2) := by
  rw [rightTransportMidpointVector,norm_sub_sq_real,norm_add_sq_real,norm_smul,
    Real.norm_eq_abs,real_inner_smul_right,inner_add_left,rightTransportCross_orthogonal_left,
    rightTransportCross_orthogonal_right]
  rw [mul_pow,rightTransportCross_norm_sq,hu,hv,sq_abs]
  ring

#print axioms rightTransportCross_norm_sq
#print axioms rightTransportMidpoint_norm_sq
end
end Erdos1084.PaperBCompletion
