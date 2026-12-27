import PaperBUniform.SixHexagonPhysicalCorner
import PaperBUniform.CapBonferroni
import PaperBCompletion.ActualThreeDartTriangleMeasure
import PaperBCompletion.ActualShortTriangleRegionsTrace

/-! Each short triangle supplies a lower bound on its physical triple
cap overlap. Restrict inclusion-exclusion to the closed triangle:
the caps cover it, each single cap costs at most its vertex sector,
and each pair brings in at least one half of its lens. -/
namespace Erdos1084.PaperBUniform

open Set MeasureTheory Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace

noncomputable section

private theorem short_triangle_closed_rotate {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) :
    actualShortTriangleClosed hX t.rotate = actualShortTriangleClosed hX t := by
  rw [actualShortTriangleClosed_eq,actualShortTriangleClosed_eq]
  ext p
  constructor
  · rintro ⟨A,B,C,hA,hB,hC,H⟩
    refine ⟨C,A,B,hC,hA,hB,?_⟩
    rw [H]
    change A • contactStarRay t.b+B • contactStarRay t.c+C • contactStarRay t.a = _
    module
  · rintro ⟨A,B,C,hA,hB,hC,H⟩
    refine ⟨B,C,A,hB,hC,hA,?_⟩
    rw [H]
    change A • contactStarRay t.a+B • contactStarRay t.b+C • contactStarRay t.c =
      B • contactStarRay t.b+C • contactStarRay t.c+A • contactStarRay t.a
    module

private theorem short_triangle_physical_cap_cover {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) :
    let d : ℝ := 100000/158731
    actualShortTriangleClosed hX t ⊆
      (unitCap (contactStarRay t.a) d ∪ unitCap (contactStarRay t.b) d) ∪
        unitCap (contactStarRay t.c) d := by
  dsimp only
  intro p hp
  let A := shortTriangleCoord hX t (p:Pt) 0
  let B := shortTriangleCoord hX t (p:Pt) 1
  let C := shortTriangleCoord hX t (p:Pt) 2
  have hRep : (p:Pt) = A • contactStarRay t.a+B • contactStarRay t.b+C • contactStarRay t.c :=
    shortTriangleCoord_reconstruct_three hX t (p:Pt)
  have hPoint : rayPoint (A • contactStarRay t.a+B • contactStarRay t.b+C • contactStarRay t.c) = (p:Pt) := by
    have hpn : ‖(p:Pt)‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using p.property
    rw [←hRep]
    simp only [rayPoint,hpn,inv_one,one_smul]
  have H := actual_short_triangle_physical_coverage t.a t.b t.c t.ab t.ac t.bc
    A B C (hp 0) (hp 1) (hp 2) (shortTriangleClosed_coeff_sum_pos hX t p hp)
  dsimp only at H
  rw [hPoint] at H
  rcases H with hA | hB | hC
  · exact Or.inl (Or.inl (by
      change (100000/158731:ℝ) ≤ ⟪(p:Pt),contactStarRay t.a⟫
      rw [real_inner_comm]
      linarith only [hA]))
  · exact Or.inl (Or.inr (by
      change (100000/158731:ℝ) ≤ ⟪(p:Pt),contactStarRay t.b⟫
      rw [real_inner_comm]
      linarith only [hB]))
  · exact Or.inr (by
      change (100000/158731:ℝ) ≤ ⟪(p:Pt),contactStarRay t.c⟫
      rw [real_inner_comm]
      linarith only [hC])

private theorem measureReal_union_three {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (P Q R : Set α)
    (hQ : MeasurableSet Q) (hR : MeasurableSet R) :
    μ.real ((P ∪ Q) ∪ R)+μ.real (P ∩ Q)+μ.real (P ∩ R)+μ.real (Q ∩ R) =
      μ.real P+μ.real Q+μ.real R+μ.real ((P ∩ Q) ∩ R) := by
  have H₁ := finite_measure_union_real μ P Q hQ
  have H₂ := finite_measure_union_real μ (P ∪ Q) R hR
  have H₃ := finite_measure_union_real μ (P ∩ R) (Q ∩ R) (hQ.inter hR)
  have hDist : (P ∪ Q) ∩ R = (P ∩ R) ∪ (Q ∩ R) := by
    ext r
    simp only [Set.mem_union,Set.mem_inter_iff]
    tauto
  have hInter : (P ∩ R) ∩ (Q ∩ R) = (P ∩ Q) ∩ R := by
    ext r
    simp only [Set.mem_inter_iff]
    tauto
  rw [hDist] at H₂
  rw [hInter] at H₃
  simp only [Measure.real]
  linarith only [H₁,H₂,H₃]

/-- Physical triple intersection above its sector expression. Exactly
one half of each side lens is enough for this lower bound. -/
theorem short_triangle_physical_triple_overlap_lower {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) :
    let a := contactStarRay t.a
    let b := contactStarRay t.b
    let c := contactStarRay t.c
    let d : ℝ := 100000/158731
    d*solidAngle.real (actualShortTriangleFace hX t).val - Real.pi*(1-d)+
      (solidAngle.real (unitLens a b d)+solidAngle.real (unitLens b c d)+
        solidAngle.real (unitLens c a d))/2 ≤
      solidAngle.real ((unitCap a d ∩ unitCap b d) ∩ unitCap c d) := by
  dsimp only
  let a := contactStarRay t.a
  let b := contactStarRay t.b
  let c := contactStarRay t.c
  let d : ℝ := 100000/158731
  let D := actualShortTriangleClosed hX t
  let P := D ∩ unitCap a d
  let Q := D ∩ unitCap b d
  let R := D ∩ unitCap c d
  let θa := actualTriangleAngle a b c
  let θb := actualTriangleAngle b c a
  let θc := actualTriangleAngle c a b
  have hD := actualShortTriangleClosed_isClosed hX t
  have hmQ : MeasurableSet Q := (hD.inter (unitCap_isClosed b d)).measurableSet
  have hmR : MeasurableSet R := (hD.inter (unitCap_isClosed c d)).measurableSet
  have hClosedArea : solidAngle.real D = solidAngle.real (actualShortTriangleFace hX t).val := by
    change (solidAngle D).toReal = _
    unfold D
    rw [actualShortTriangleClosed_eq,←threeDart_triangle_face_measure_eq_closed hX t]
    rfl
  have hAngleSwap (a b c : Pt) : actualTriangleAngle a b c = actualTriangleAngle a c b := by
    unfold actualTriangleAngle
    exact InnerProductGeometry.angle_comm _ _
  have hAngle : solidAngle.real D = θa+θb+θc-Real.pi := by
    rw [hClosedArea,threeDart_triangle_face_girard hX t]
    change θa+actualTriangleAngle b a c+θc-Real.pi = _
    rw [hAngleSwap b a c]
  have hCov : (P ∪ Q) ∪ R = D := by
    apply Subset.antisymm
    · intro p h
      rcases h with (h | h) | h
      · exact h.1
      · exact h.1
      · exact h.1
    · intro p hp
      rcases short_triangle_physical_cap_cover hX t hp with (ha | hb) | hc
      · exact Or.inl (Or.inl ⟨hp,ha⟩)
      · exact Or.inl (Or.inr ⟨hp,hb⟩)
      · exact Or.inr ⟨hp,hc⟩
  have hPQ : P ∩ Q = D ∩ unitLens a b d := by
    unfold P Q unitLens
    ext p
    simp only [Set.mem_inter_iff]
    tauto
  have hQR : Q ∩ R = D ∩ unitLens b c d := by
    unfold Q R unitLens
    ext p
    simp only [Set.mem_inter_iff]
    tauto
  have hPR : P ∩ R = D ∩ unitLens c a d := by
    unfold P R unitLens
    ext p
    simp only [Set.mem_inter_iff]
    tauto
  have h₀ := short_triangle_physical_corner_and_side hX t
  have h₁ := short_triangle_physical_corner_and_side hX t.rotate
  have h₂ := short_triangle_physical_corner_and_side hX t.rotate.rotate
  dsimp only at h₀ h₁ h₂
  rw [short_triangle_closed_rotate hX t] at h₁
  rw [short_triangle_closed_rotate hX t.rotate,short_triangle_closed_rotate hX t] at h₂
  have hCapA : solidAngle.real P ≤ (1-d)*θa := h₀.1
  have hCapB : solidAngle.real Q ≤ (1-d)*θb := h₁.1
  have hCapC : solidAngle.real R ≤ (1-d)*θc := h₂.1
  have hLensAB : solidAngle.real (unitLens a b d)/2 ≤ solidAngle.real (D ∩ unitLens a b d) := h₀.2
  have hLensBC : solidAngle.real (unitLens b c d)/2 ≤ solidAngle.real (D ∩ unitLens b c d) := h₁.2
  have hLensCA : solidAngle.real (unitLens c a d)/2 ≤ solidAngle.real (D ∩ unitLens c a d) := h₂.2
  have hUnion := measureReal_union_three solidAngle P Q R hmQ hmR
  rw [hCov,hPQ,hQR,hPR] at hUnion
  have hInc : solidAngle.real D+
      solidAngle.real (D ∩ unitLens a b d)+solidAngle.real (D ∩ unitLens c a d)+
      solidAngle.real (D ∩ unitLens b c d) = solidAngle.real P+solidAngle.real Q+solidAngle.real R+
        solidAngle.real ((P ∩ Q) ∩ R) := by
    rw [hPQ]
    exact hUnion
  have hTriple : solidAngle.real ((P ∩ Q) ∩ R) ≤
      solidAngle.real ((unitCap a d ∩ unitCap b d) ∩ unitCap c d) :=
    measureReal_mono (fun _ hp => ⟨⟨hp.1.1.2,hp.1.2.2⟩,hp.2.2⟩)
  have hScaled := congrArg (fun r : ℝ => (1-d)*r) hAngle
  change (1-d)*solidAngle.real D = (1-d)*(θa+θb+θc-Real.pi) at hScaled
  change d*solidAngle.real (actualShortTriangleFace hX t).val-Real.pi*(1-d)+
    (solidAngle.real (unitLens a b d)+solidAngle.real (unitLens b c d)+
      solidAngle.real (unitLens c a d))/2 ≤
    solidAngle.real ((unitCap a d ∩ unitCap b d) ∩ unitCap c d)
  rw [←hClosedArea]
  clear_value P Q R θa θb θc d
  linarith only [hInc,hTriple,hCapA,hCapB,hCapC,hLensAB,hLensBC,hLensCA,hScaled]

#print axioms short_triangle_physical_triple_overlap_lower

end
end Erdos1084.PaperBUniform
