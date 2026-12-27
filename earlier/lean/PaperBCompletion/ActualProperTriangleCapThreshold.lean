import PaperBCompletion.ActualProperTriangleMeasureAngles

/-! A closed spherical cap genuinely contained in an actual strict supporting
hemisphere. The threshold is derived from continuity and unit geometry. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set
open scoped RealInnerProductSpace
noncomputable section

theorem actual_closed_cap_in_positive_halfspace (a n : Pt) (ha : ‖a‖=1)
    (hna : 0<⟪n,a⟫) :
    ∃c0 : ℝ,0<c0 ∧ c0<1 ∧ ∀p:UnitDirections,
      c0≤⟪(p:Pt),a⟫ → 0<⟪n,(p:Pt)⟫ := by
  have ho : IsOpen {q:Pt|0<⟪n,q⟫} :=
    isOpen_lt continuous_const (continuous_const.inner continuous_id)
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp ho a hna
  let m : ℝ := min (δ^2/4) (1/2)
  have hm : 0<m := lt_min (div_pos (sq_pos_of_pos hδ) (by norm_num)) (by norm_num)
  have hmhalf : m≤(1/2:ℝ) := min_le_right _ _
  have hmdelta : m≤δ^2/4 := min_le_left _ _
  refine ⟨1-m,by linarith only [hmhalf],by linarith only [hm],?_⟩
  intro p hp
  have hn : ‖(p:Pt)‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using p.property
  have H := norm_sub_sq_real (p:Pt) a
  rw [hn,ha] at H
  have hsq : ‖(p:Pt)-a‖^2<δ^2 := by
    nlinarith only [H,hp,hmdelta,sq_pos_of_pos hδ]
  have hd : ‖(p:Pt)-a‖<δ := by nlinarith only [hsq,hδ,norm_nonneg ((p:Pt)-a)]
  exact hball (by simpa only [Metric.mem_ball,dist_eq_norm] using hd)

theorem canonical_triangle_corner_positive_cap (x y z : ℝ)
    (hz0 : -1<z) (hz1 : z<1) (hG : 0<quadGram x y z) :
    ∃c0 : ℝ,0<c0 ∧ c0<1 ∧ ∀p:UnitDirections,
      c0≤(p:Pt) 0 → 0<⟪triangleConeNormal1 x y z,(p:Pt)⟫ := by
  have hN := (triangleConeNormal1_basis x y z hz0 hz1).1
  have hd := quadDen_pos z hz0 hz1
  have hg := Real.sqrt_pos.mpr hG
  have hpos : 0<⟪triangleConeNormal1 x y z,(EuclideanSpace.single 0 1:Pt)⟫ := by
    have hE : (EuclideanSpace.single 0 1:Pt)=quadCoord 1 0 0 := by simp [quadCoord]
    rw [hE,hN]
    exact mul_pos hd hg
  obtain ⟨c0,hc0,hc1,H⟩ := actual_closed_cap_in_positive_halfspace
    (EuclideanSpace.single 0 1) (triangleConeNormal1 x y z) (by simp) hpos
  refine ⟨c0,hc0,hc1,?_⟩
  intro p hp
  apply H p
  simpa [EuclideanSpace.inner_single_right] using hp

#print axioms actual_closed_cap_in_positive_halfspace
#print axioms canonical_triangle_corner_positive_cap
end
end Erdos1084.PaperBCompletion
