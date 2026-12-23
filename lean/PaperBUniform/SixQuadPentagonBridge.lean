import PaperBUniform.ShortTriangleTurns
import PaperBUniform.SixQuadPentagonWalks
import PaperBUniform.SixQuadPentagonBridgeAngles

/-! Use the actual quad turn at the hub to orient the three rim
corners, then bound both bridge-to-interior-rim dots. -/
namespace Erdos1084.PaperBUniform

open Set Chain3D Chain3D.PaperB PaperBCompletion SixQuadPentagonCensusGrid
open scoped RealInnerProductSpace

noncomputable section

private theorem nonpolar_bearing_cos (u v w : Pt)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hV : -1 < ⟪u,v⟫ ∧ ⟪u,v⟫ < 1) (hW : -1 < ⟪u,w⟫ ∧ ⟪u,w⟫ < 1) :
    Real.cos (actualOrientedTangentAngle u w-actualOrientedTangentAngle u v) =
      triangleAngleCos ⟪v,w⟫ ⟪u,v⟫ ⟪u,w⟫ := by
  let t (x : Pt) := rayPoint (shortTangent u x)
  let z (x : Pt) := orientedTangentComplex u (t x)
  have hAbs (x : Pt) (hx : ‖x‖ = 1) (hPolar : -1 < ⟪u,x⟫ ∧ ⟪u,x⟫ < 1) :
      norm (z x) = 1 := by
    have hSq : 0 < 1-⟪u,x⟫^2 := by
      have H := mul_pos (sub_pos.mpr hPolar.2) (show 0 < 1+⟪u,x⟫ by linarith only [hPolar.1])
      nlinarith only [H]
    have hNorm : 0 < ‖shortTangent u x‖ := by
      rw [shortTangent_norm_root u x hu hx]
      exact Real.sqrt_pos.mpr hSq
    exact orientedTangentComplex_abs_one _ _ hu (shortTangent_ray_orthogonal u x hu)
      (PaperB.rayPoint_norm_one _ hNorm)
  have hvA := hAbs v hv hV
  have hwA := hAbs w hw hW
  have hvN : z v ≠ 0 := by intro H; simpa [H] using hvA
  have hwN : z w ≠ 0 := by intro H; simpa [H] using hwA
  change Real.cos (Complex.arg (z w)-Complex.arg (z v)) = _
  rw [Real.cos_sub,Complex.cos_arg hwN,Complex.cos_arg hvN,Complex.sin_arg,Complex.sin_arg,hwA,hvA]
  simp only [div_one]
  rw [mul_comm (z w).re,mul_comm (z w).im]
  exact (orientedTangentComplex_inner u (t v) (t w) hu
    (shortTangent_ray_orthogonal u v hu) (shortTangent_ray_orthogonal u w hu)).trans
      (normalized_shortTangent_inner _ _ _ hu hv hw)

def quadPentagonBearing {X : Finset Pt} {o : Pt}
    (v : Fin 6 ≃ ContactStarVertex X o) (i j : Fin 6) : ℝ :=
  actualTriangleAngle (contactStarRay (v 5)) (contactStarRay (v i)) (contactStarRay (v j))

theorem actual_quad_pentagon_bridge_geometry {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (v : Fin 6 ≃ ContactStarVertex X o)
    (hEdge : QuadPentagonLabelling v) (hTurn : QuadPentagonHubTurn hX v hEdge) :
    (quadPentagonBearing v 2 3+quadPentagonBearing v 3 4+quadPentagonBearing v 4 0+
      quadPentagonBearing v 2 1+quadPentagonBearing v 0 1 = 2*Real.pi) ∧
    (-1 < ⟪contactStarRay (v 5),contactStarRay (v 1)⟫ ∧
      ⟪contactStarRay (v 5),contactStarRay (v 1)⟫ ≤ 1/3) ∧
    (⟪contactStarRay (v 1),contactStarRay (v 3)⟫ ≤ -(0.15:ℝ) ∧
      ⟪contactStarRay (v 1),contactStarRay (v 4)⟫ ≤ -(0.15:ℝ)) := by
  let V (i : Fin 6) := contactStarRay (v i)
  let U := V 5
  let Z := ⟪U,V 1⟫
  let t (i : Fin 6) := actualOrientedTangentAngle U (V i)
  let w₀ := quadHubShortNeighbor v hEdge 0 (by decide)
  let w₂ := quadHubShortNeighbor v hEdge 2 (by decide)
  let w₃ := quadHubShortNeighbor v hEdge 3 (by decide)
  let w₄ := quadHubShortNeighbor v hEdge 4 (by decide)
  let r := actualNeighborRotation hX (v 5)
  have hAdj (i j : Fin 6) (h : quadPentagonEdge i j = true) :
      (contactShortGraph X o).Adj (v i) (v j) := (hEdge i j).mp h
  have h23 := hAdj 2 3 (by decide)
  have h34 := hAdj 3 4 (by decide)
  have h40 := hAdj 4 0 (by decide)
  let a := shortCorner w₂ w₃
  let b := shortCorner w₃ w₄
  let c := shortCorner w₄ w₀
  have hr₀ : r w₀ = w₂ := hTurn
  have hne₃₀ : w₃ ≠ w₀ := fun h => (by decide : (3:Fin 6) ≠ 0)
    (v.injective (congrArg Subtype.val h))
  have hne₄₂ : w₄ ≠ w₂ := fun h => (by decide : (4:Fin 6) ≠ 2)
    (v.injective (congrArg Subtype.val h))
  obtain ⟨hr₂,k₁,h₁⟩ := (short_triangle_bearing_turn hX (v 5) w₂ w₃ h23).resolve_right
    (fun h => hne₃₀ (r.injective (h.1.trans hr₀.symm)))
  obtain ⟨hr₃,k₂,h₂⟩ := (short_triangle_bearing_turn hX (v 5) w₃ w₄ h34).resolve_right
    (fun h => hne₄₂ (r.injective (h.1.trans hr₂.symm)))
  obtain ⟨_,k₃,h₃⟩ := (short_triangle_bearing_turn hX (v 5) w₄ w₀ h40).resolve_right
    (fun h => hne₃₀ (r.injective (hr₃.trans h.1.symm)))
  change a = t 3-t 2+(k₁:ℝ)*(2*Real.pi) at h₁
  change b = t 4-t 3+(k₂:ℝ)*(2*Real.pi) at h₂
  change c = t 0-t 4+(k₃:ℝ)*(2*Real.pi) at h₃
  have hA := short_corner_bounds hX w₂ w₃ h23
  have hB := short_corner_bounds hX w₃ w₄ h34
  have hC := short_corner_bounds hX w₄ w₀ h40
  have hY {i : Fin 6} (hi : quadPentagonEdge 5 i = true) :
      ⟪U,V i⟫ ∈ Icc (1/3:ℝ) (1/2) := by
    have H := hAdj 5 i hi
    exact ⟨H.2.le,contactStarRay_inner_le_half hX _ _ H.ne⟩
  have hZhi : Z ≤ 1/3 := by
    by_contra! h
    have H : (contactShortGraph X o).Adj (v 5) (v 1) :=
      ⟨fun he => (by decide : (5:Fin 6) ≠ 1) (v.injective he),h⟩
    exact (by decide : quadPentagonEdge 5 1 ≠ true) ((hEdge 5 1).mpr H)
  have hZlo : -1 < Z := by
    have hPos : 0 < ‖U+V 1‖ := by
      apply norm_pos_iff.mpr
      intro h
      have H := congrArg (fun w : Pt => ⟪V 2,w⟫) h
      rw [inner_add_right,inner_zero_right,real_inner_comm (U) (V 2),
        real_inner_comm (V 1) (V 2)] at H
      have hU := (hAdj 5 2 (by decide)).2
      have hV := (hAdj 1 2 (by decide)).2
      change (1/3:ℝ) < ⟪U,V 2⟫ at hU
      change (1/3:ℝ) < ⟪V 1,V 2⟫ at hV
      linarith only [H,hU,hV]
    have H := norm_add_sq_real U (V 1)
    have hU : ‖U‖ = 1 := contactStarRay_norm (v 5)
    have hV : ‖V 1‖ = 1 := contactStarRay_norm (v 1)
    rw [hU,hV] at H
    nlinarith only [H,sq_pos_of_pos hPos]
  have hCos {i : Fin 6} (hi : quadPentagonEdge 5 i = true) :
      Real.cos (t 1-t i) = triangleAngleCos ⟪V i,V 1⟫ ⟪U,V i⟫ Z :=
    nonpolar_bearing_cos U (V i) (V 1) (contactStarRay_norm _) (contactStarRay_norm _)
      (contactStarRay_norm _) ⟨by linarith only [(hY hi).1],by linarith only [(hY hi).2]⟩
      ⟨hZlo,by linarith only [hZhi]⟩
  have hEndpoint {i : Fin 6} (hi : quadPentagonEdge 5 i = true)
      (hj : quadPentagonEdge i 1 = true) : (0.176:ℝ) ≤ Real.cos (t 1-t i) := by
    rw [hCos hi]
    exact short_bridge_bearing_cos_lower (hAdj i 1 hj).2.le (hY hi) ⟨hZlo,hZhi⟩
  have hArg (i : Fin 6) : -Real.pi ≤ t i ∧ t i ≤ Real.pi :=
    ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩
  let d := t 1-t 2
  have hd : -2*Real.pi ≤ d ∧ d ≤ 2*Real.pi := by
    unfold d
    constructor <;> linarith only [(hArg 1).1,(hArg 1).2,(hArg 2).1,(hArg 2).2]
  have hShift (x s : ℝ) (k : ℤ) (hs : s = x-t 2+(k:ℝ)*(2*Real.pi)) :
      Real.cos (d-s) = Real.cos (t 1-x) := by
    rw [show d-s = (t 1-x)+((-k:ℤ):ℝ)*(2*Real.pi) by
      unfold d; rw [hs,Int.cast_neg]; ring,Real.cos_add_int_mul_two_pi]
  have hs₂ : a+b = t 4-t 2+((k₁+k₂:ℤ):ℝ)*(2*Real.pi) := by
    push_cast
    linarith only [h₁,h₂]
  have hs₃ : a+b+c = t 0-t 2+((k₁+k₂+k₃:ℤ):ℝ)*(2*Real.pi) := by
    push_cast
    linarith only [h₁,h₂,h₃]
  have hLast : (0.176:ℝ) ≤ Real.cos (d-(a+b+c)) := by
    rw [hShift _ _ _ hs₃]
    exact hEndpoint (i:=0) (by decide) (by decide)
  have H := quad_pentagon_bridge_complementary_angles
    ⟨hA.1,hA.2.trans short_corner_arccos_upper⟩
    ⟨hB.1,hB.2.trans short_corner_arccos_upper⟩
    ⟨hC.1,hC.2.trans short_corner_arccos_upper⟩ hd
    (hEndpoint (i:=2) (by decide) (by decide)) hLast
  dsimp only at H
  have h₃c := H.2.2.2.2.1
  have h₄c := H.2.2.2.2.2
  rw [hShift _ _ _ h₁] at h₃c
  rw [hShift _ _ _ hs₂] at h₄c
  have h₃p := bridge_rim_dot_upper (hY (i:=3) (by decide)) ⟨hZlo,hZhi⟩ h₃c
    (hCos (i:=3) (by decide)).symm
  have h₄p := bridge_rim_dot_upper (hY (i:=4) (by decide)) ⟨hZlo,hZhi⟩ h₄c
    (hCos (i:=4) (by decide)).symm
  have hAngle {i : Fin 6} (hi : quadPentagonEdge 5 i = true) {x : ℝ}
      (hx₀ : 0 ≤ x) (hx₁ : x ≤ Real.pi) (hxC : Real.cos x = Real.cos (t 1-t i)) :
      quadPentagonBearing v i 1 = x := by
    have Hangle := actualTriangleAngle_cos U (V i) (V 1)
      (contactStarRay_norm _) (contactStarRay_norm _) (contactStarRay_norm _)
    have H := congrArg Real.arccos (Hangle.trans ((hCos hi).symm.trans hxC.symm))
    rw [Real.arccos_cos hx₀ hx₁] at H
    exact (Real.arccos_cos (InnerProductGeometry.angle_nonneg _ _)
      (InnerProductGeometry.angle_le_pi _ _)).symm.trans H
  let δ := minorBearingTurn d
  let x := 2*Real.pi-(a+b+c)+δ
  have hx₂ : quadPentagonBearing v 2 1 = -δ := by
    apply hAngle (by decide) H.1.le (by linarith only [H.2.1,Real.pi_gt_three])
    rw [Real.cos_neg]
    simpa only [δ,d,sub_zero] using minorBearingTurn_cos_sub d 0
  have hx₀ : quadPentagonBearing v 0 1 = x := by
    apply hAngle (by decide) H.2.2.1.le (by linarith only [H.2.2.2.1,Real.pi_gt_three])
    try unfold x
    rw [show 2*Real.pi-(a+b+c)+δ = (δ-(a+b+c))+2*Real.pi by ring,
      Real.cos_add_two_pi,minorBearingTurn_cos_sub,hShift _ _ _ hs₃]
  refine ⟨?_,⟨hZlo,hZhi⟩,?_,?_⟩
  · change a+b+c+quadPentagonBearing v 2 1+quadPentagonBearing v 0 1 = 2*Real.pi
    rw [hx₂,hx₀]
    unfold x
    ring
  · rw [real_inner_comm]
    exact h₃p
  · rw [real_inner_comm]
    exact h₄p

theorem actual_quad_pentagon_bridge_dots {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (v : Fin 6 ≃ ContactStarVertex X o)
    (hEdge : QuadPentagonLabelling v) (hTurn : QuadPentagonHubTurn hX v hEdge) :
    ⟪contactStarRay (v 1),contactStarRay (v 3)⟫ ≤ -(0.15:ℝ) ∧
    ⟪contactStarRay (v 1),contactStarRay (v 4)⟫ ≤ -(0.15:ℝ) :=
  (actual_quad_pentagon_bridge_geometry hX v hEdge hTurn).2.2

#print axioms actual_quad_pentagon_bridge_dots

end
end Erdos1084.PaperBUniform
