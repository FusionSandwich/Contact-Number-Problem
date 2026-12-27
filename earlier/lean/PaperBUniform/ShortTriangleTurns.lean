import PaperBCompletion.ActualThreeDartTriangleRotation
import PaperBCompletion.ActualDartRightTransportIndices
import PaperBCompletion.ActualFiveFanClosure
import PaperBUniform.SixHexagonSkipDot
import PaperBUniform.SixHexagonTriangleArea

/-! Compose the true corner angles of successive short triangles around
one pivot. The original neighbour permutation supplies the common
orientation and the sorted angle indices account for wrap at the cut. -/
namespace Erdos1084.PaperBUniform

open Set Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace

noncomputable section

def shortCorner {X : Finset Pt} {o : Pt} {u : ContactStarVertex X o}
    (a b : ActualShortNeighbor u) : ℝ :=
  actualTriangleAngle (contactStarRay u) (contactStarRay a.val) (contactStarRay b.val)

theorem short_triangle_bearing_turn {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (a b : ActualShortNeighbor u)
    (hab : (contactShortGraph X o).Adj a.val b.val) :
    let r := actualNeighborRotation hX u
    let angle := orientedIncidentAngle u
    (r a = b ∧ ∃ k : ℤ, shortCorner a b = angle b-angle a+(k:ℝ)*(2*Real.pi)) ∨
    (r b = a ∧ ∃ k : ℤ, shortCorner a b = angle a-angle b+(k:ℝ)*(2*Real.pi)) := by
  let t : ActualShortTriangle X o := ⟨u,a.val,b.val,a.property,b.property,hab⟩
  let e := actualNeighborIndexEquiv hX u
  have hLift (v w : ActualShortNeighbor u)
      (hr : actualNeighborRotation hX u v = w)
      (hAngle : dartCyclicSectorEnd u (e v)-dartAngleIndexValue u (e v) = shortCorner a b) :
      ∃ k : ℤ, shortCorner a b = orientedIncidentAngle u w - orientedIncidentAngle u v +
        (k:ℝ)*(2*Real.pi) := by
    have hidx : dartNextAngleIndex (e v) = e w := by
      have H := actualNeighborRotation_index hX u v
      rw [hr,←dartNextAngleIndex_eq_finRotate] at H
      exact H.symm
    rw [dartCyclicSectorEnd,hidx,rightTransport_angle_index hX u w,
      rightTransport_angle_index hX u v] at hAngle
    split_ifs at hAngle with h
    · use 0
      push_cast
      linarith only [hAngle]
    · use 1
      push_cast
      linarith only [hAngle]
  rcases threeDart_bounded_corner_transition hX t with ⟨hr,hR⟩ | ⟨hr,hR⟩
  · exact Or.inl ⟨hr,hLift a b hr (actualShortTriangle_cyclic_gap_angle hX t (e a) hR)⟩
  · exact Or.inr ⟨hr,hLift b a hr (actualShortTriangle_cyclic_gap_angle hX t (e b) hR)⟩

/-- Three true triangular corners along a chain of four original short
neighbours give the bearing cosine of the two outer rays. -/
theorem actual_three_short_turns_cos {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (a b c f : ActualShortNeighbor u)
    (hab : (contactShortGraph X o).Adj a.val b.val)
    (hbc : (contactShortGraph X o).Adj b.val c.val)
    (hcf : (contactShortGraph X o).Adj c.val f.val)
    (hac : a ≠ c) (hbf : b ≠ f) :
    triangleAngleCos ⟪contactStarRay a.val,contactStarRay f.val⟫
      ⟪contactStarRay u,contactStarRay a.val⟫ ⟪contactStarRay u,contactStarRay f.val⟫ =
    Real.cos (actualTriangleAngle (contactStarRay u) (contactStarRay a.val) (contactStarRay b.val) +
      actualTriangleAngle (contactStarRay u) (contactStarRay b.val) (contactStarRay c.val) +
      actualTriangleAngle (contactStarRay u) (contactStarRay c.val) (contactStarRay f.val)) := by
  let r := actualNeighborRotation hX u
  let ang := orientedIncidentAngle u
  change _ = Real.cos (shortCorner a b+shortCorner b c+shortCorner c f)
  rw [←actualTriangleAngle_cos _ _ _ (contactStarRay_norm u)
    (contactStarRay_norm a.val) (contactStarRay_norm f.val),
    actualNeighbor_principal_argument_angle hX u a f,
    Real.cos_arccos (Real.neg_one_le_cos _) (Real.cos_le_one _)]
  change Real.cos (ang f-ang a) = _
  have H₀ := short_triangle_bearing_turn hX u a b hab
  have H₁ := short_triangle_bearing_turn hX u b c hbc
  have H₂ := short_triangle_bearing_turn hX u c f hcf
  have hForward (i j k : ℤ)
      (h₀ : shortCorner a b = ang b-ang a+(i:ℝ)*(2*Real.pi))
      (h₁ : shortCorner b c = ang c-ang b+(j:ℝ)*(2*Real.pi))
      (h₂ : shortCorner c f = ang f-ang c+(k:ℝ)*(2*Real.pi)) :
      Real.cos (ang f-ang a) = Real.cos (shortCorner a b+shortCorner b c+shortCorner c f) := by
    rw [show shortCorner a b+shortCorner b c+shortCorner c f =
      ang f-ang a+((i+j+k:ℤ):ℝ)*(2*Real.pi) by push_cast; linarith only [h₀,h₁,h₂],
      Real.cos_add_int_mul_two_pi]
  have hBackward (i j k : ℤ)
      (h₀ : shortCorner a b = ang a-ang b+(i:ℝ)*(2*Real.pi))
      (h₁ : shortCorner b c = ang b-ang c+(j:ℝ)*(2*Real.pi))
      (h₂ : shortCorner c f = ang c-ang f+(k:ℝ)*(2*Real.pi)) :
      Real.cos (ang f-ang a) = Real.cos (shortCorner a b+shortCorner b c+shortCorner c f) := by
    rw [show shortCorner a b+shortCorner b c+shortCorner c f =
      -(ang f-ang a)+((i+j+k:ℤ):ℝ)*(2*Real.pi) by push_cast; linarith only [h₀,h₁,h₂],
      Real.cos_add_int_mul_two_pi,Real.cos_neg]
  rcases H₀ with ⟨hr₀,i,hi⟩ | ⟨hr₀,i,hi⟩
  · obtain ⟨hr₁,j,hj⟩ := H₁.resolve_right (fun h =>
      hac (r.injective (hr₀.trans h.1.symm)))
    obtain ⟨_,k,hk⟩ := H₂.resolve_right (fun h =>
      hbf (r.injective (hr₁.trans h.1.symm)))
    exact hForward i j k hi hj hk
  · obtain ⟨hr₁,j,hj⟩ := H₁.resolve_left (fun h => hac (hr₀.symm.trans h.1))
    obtain ⟨_,k,hk⟩ := H₂.resolve_left (fun h => hbf (hr₁.symm.trans h.1))
    exact hBackward i j k hi hj hk

theorem short_corner_bounds {X : Finset Pt} {o : Pt} {u : ContactStarVertex X o}
    (hX : UnitSeparated X) (a b : ActualShortNeighbor u)
    (hab : (contactShortGraph X o).Adj a.val b.val) :
    shortCorner a b ∈ Ioc (Real.pi/3) (Real.arccos (1/9:ℝ)) := by
  have H := actualTriangleAngle_cos_bounds _ _ _ (contactStarRay_norm u)
    (contactStarRay_norm a.val) (contactStarRay_norm b.val)
    a.property.2.le (contactStarRay_inner_le_half hX _ _ a.property.1)
    b.property.2.le (contactStarRay_inner_le_half hX _ _ b.property.1)
    hab.2.le (contactStarRay_inner_le_half hX _ _ hab.1)
  change (1/9:ℝ) ≤ Real.cos (shortCorner a b) ∧ Real.cos (shortCorner a b) ≤ 7/16 at H
  have hAngle : Real.arccos (Real.cos (shortCorner a b)) = shortCorner a b :=
    Real.arccos_cos (InnerProductGeometry.angle_nonneg _ _) (InnerProductGeometry.angle_le_pi _ _)
  refine ⟨?_,?_⟩
  · have J := Real.arccos_lt_arccos (Real.neg_one_le_cos (shortCorner a b))
      (H.2.trans_lt (by norm_num : (7/16:ℝ) < 1/2)) (by norm_num)
    rw [←Real.cos_pi_div_three,Real.arccos_cos (by positivity) (by linarith [Real.pi_pos]),hAngle] at J
    exact J
  · simpa only [hAngle] using Real.arccos_le_arccos H.1

private theorem short_corner_range {X : Finset Pt} {o : Pt} {u : ContactStarVertex X o}
    (hX : UnitSeparated X) (a b : ActualShortNeighbor u)
    (hab : (contactShortGraph X o).Adj a.val b.val) :
    shortCorner a b ∈ Icc (Real.pi/3) (Real.arccos (1/9:ℝ)) :=
  ⟨(short_corner_bounds hX a b hab).1.le,(short_corner_bounds hX a b hab).2⟩

theorem actual_three_short_turns_skip_dot_le {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (a b c f : ActualShortNeighbor u)
    (hab : (contactShortGraph X o).Adj a.val b.val)
    (hbc : (contactShortGraph X o).Adj b.val c.val)
    (hcf : (contactShortGraph X o).Adj c.val f.val)
    (hac : a ≠ c) (hbf : b ≠ f) :
    ⟪contactStarRay a.val,contactStarRay f.val⟫ ≤ (1/243:ℝ) :=
  hexagon_skip_dot_le
    ⟨a.property.2.le,contactStarRay_inner_le_half hX _ _ a.property.1⟩
    ⟨f.property.2.le,contactStarRay_inner_le_half hX _ _ f.property.1⟩
    (short_corner_range hX a b hab) (short_corner_range hX b c hbc)
    (short_corner_range hX c f hcf) (actual_three_short_turns_cos hX u a b c f hab hbc hcf hac hbf)

private theorem exact_short_corner_angle {X : Finset Pt} {o : Pt}
    (t : ActualShortTriangle X o) (h : ExactShortTriangle t) :
    actualTriangleAngle (contactStarRay t.a) (contactStarRay t.b) (contactStarRay t.c) =
      Real.arccos (1/3:ℝ) := by
  have hc := actualTriangleAngle_cos _ _ _ (contactStarRay_norm t.a)
    (contactStarRay_norm t.b) (contactStarRay_norm t.c)
  rw [h.1,h.2.1,h.2.2] at hc
  have hConst : triangleAngleCos (1/2:ℝ) (1/2) (1/2) = 1/3 := by
    norm_num [triangleAngleCos,triangleAngleDen]
    have h3 := Real.mul_self_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    rw [show Real.sqrt 3/2*(Real.sqrt 3/2) = 3/4 by nlinarith only [h3]]
    norm_num
  rw [hConst] at hc
  rw [←hc]
  exact (Real.arccos_cos (InnerProductGeometry.angle_nonneg _ _) (InnerProductGeometry.angle_le_pi _ _)).symm

/-- With at most one distorted short edge, the first and last triangles
of this chain cannot both have a distorted side. -/
theorem actual_three_short_turns_one_distortion_dot_le {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (a b c f : ActualShortNeighbor u)
    (hab : (contactShortGraph X o).Adj a.val b.val)
    (hbc : (contactShortGraph X o).Adj b.val c.val)
    (hcf : (contactShortGraph X o).Adj c.val f.val)
    (hac : a ≠ c) (hbf : b ≠ f)
    (hMeet : ∀ z : ContactStarVertex X o,
      (z = u ∨ z = a.val ∨ z = b.val) →
      (z = u ∨ z = c.val ∨ z = f.val) → z = u)
    (hFew : (starDistortedShortPairs X o).card ≤ 1) :
    ⟪contactStarRay a.val,contactStarRay f.val⟫ ≤ -(0.149:ℝ) := by
  let t : ActualShortTriangle X o := ⟨u,a.val,b.val,a.property,b.property,hab⟩
  let r : ActualShortTriangle X o := ⟨u,c.val,f.val,c.property,f.property,hcf⟩
  have hx : ⟪contactStarRay u,contactStarRay a.val⟫ ∈ Icc (1/3:ℝ) (1/2) :=
    ⟨a.property.2.le,contactStarRay_inner_le_half hX _ _ a.property.1⟩
  have hy : ⟪contactStarRay u,contactStarRay f.val⟫ ∈ Icc (1/3:ℝ) (1/2) :=
    ⟨f.property.2.le,contactStarRay_inner_le_half hX _ _ f.property.1⟩
  have H := actual_three_short_turns_cos hX u a b c f hab hbc hcf hac hbf
  change _ = Real.cos (shortCorner a b+shortCorner b c+shortCorner c f) at H
  have hMeet' (z : ContactStarVertex X o) (ht : z ∈ triangleVertices t)
      (hr : z ∈ triangleVertices r) : z = u :=
    hMeet z (by simpa only [t,triangleVertices,Finset.mem_insert,Finset.mem_singleton] using ht)
      (by simpa only [r,triangleVertices,Finset.mem_insert,Finset.mem_singleton] using hr)
  rcases one_distortion_exact_triangle hX t r u hMeet' hFew with ht | hr
  · have hAngle : shortCorner a b = Real.arccos (1/3:ℝ) := exact_short_corner_angle t ht
    rw [hAngle,show Real.arccos (1/3:ℝ)+shortCorner b c+shortCorner c f =
      shortCorner b c+shortCorner c f+Real.arccos (1/3:ℝ) by ring] at H
    exact hexagon_skip_dot_one_exact_corner_le hx hy
      (short_corner_range hX b c hbc) (short_corner_range hX c f hcf) H
  · have hAngle : shortCorner c f = Real.arccos (1/3:ℝ) := exact_short_corner_angle r hr
    rw [hAngle] at H
    exact hexagon_skip_dot_one_exact_corner_le hx hy
      (short_corner_range hX a b hab) (short_corner_range hX b c hbc) H

#print axioms actual_three_short_turns_cos
#print axioms actual_three_short_turns_skip_dot_le
#print axioms actual_three_short_turns_one_distortion_dot_le

end
end Erdos1084.PaperBUniform
