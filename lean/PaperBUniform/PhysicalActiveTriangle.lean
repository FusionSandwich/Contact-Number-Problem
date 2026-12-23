import PaperBUniform.PhysicalActiveDiagonal
import PaperBCompletion.SphericalTriangleMeasureIsometry

/-! A triangle with two short spokes and an active base contains no
extra original contact ray and meets no edge disjoint from its three
vertices. The norm bound uses the lower dot on the actual base. -/
namespace Erdos1084.PaperBUniform

open Set Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace

noncomputable section

local notation "c₀" => (100000/158731:ℝ)

private theorem active_spoke_cone_norm_lower (u v w : Pt)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huv : 2*c₀^2-1 ≤ ⟪u,v⟫) (huw : (1/3:ℝ) ≤ ⟪u,w⟫) (hvw : (1/3:ℝ) ≤ ⟪v,w⟫)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (31/50:ℝ)*(a+b+c) ≤ ‖a • u+b • v+c • w‖ := by
  have H : ‖a • u+b • v+c • w‖^2 =
      a^2+b^2+c^2+2*a*b*⟪u,v⟫+2*a*c*⟪u,w⟫+2*b*c*⟪v,w⟫ := by
    rw [norm_add_sq_real,norm_add_sq_real]
    simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb,abs_of_nonneg hc,
      hu,hv,hw,mul_one,inner_add_left,real_inner_smul_left,real_inner_smul_right]
    ring
  have huv' : -(11/50:ℝ) ≤ ⟪u,v⟫ := (by norm_num : -(11/50:ℝ) ≤ 2*c₀^2-1).trans huv
  have huvP := mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr huv')
  have huwP := mul_nonneg (mul_nonneg ha hc) (sub_nonneg.mpr huw)
  have hvwP := mul_nonneg (mul_nonneg hb hc) (sub_nonneg.mpr hvw)
  have hQuad : (39/100:ℝ)*(a+b)^2+(2/3)*(a+b)*c+c^2 ≤ ‖a • u+b • v+c • w‖^2 := by
    nlinarith only [H,huvP,huwP,hvwP,sq_nonneg (a-b)]
  have hPoly : ((31/50:ℝ)*(a+b+c))^2 ≤ (39/100)*(a+b)^2+(2/3)*(a+b)*c+c^2 := by
    nlinarith only [sq_nonneg (a+b-10*c),sq_nonneg c,mul_nonneg (add_nonneg ha hb) hc]
  have H' := Real.le_sqrt_of_sq_le (hPoly.trans hQuad)
  rwa [Real.sqrt_sq (norm_nonneg _)] at H'

private theorem active_spoke_triangle_has_close_corner (u v w : Pt)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huv : 2*c₀^2-1 ≤ ⟪u,v⟫) (huw : (1/3:ℝ) ≤ ⟪u,w⟫) (hvw : (1/3:ℝ) ≤ ⟪v,w⟫)
    (p : UnitDirections) (hp : p ∈ sphericalMinorTriangle u v w) :
    (31/50:ℝ) ≤ ⟪u,(p:Pt)⟫ ∨ (31/50:ℝ) ≤ ⟪v,(p:Pt)⟫ ∨ (31/50:ℝ) ≤ ⟪w,(p:Pt)⟫ := by
  obtain ⟨a,b,c,ha,hb,hc,he⟩ := hp
  have hNorm := active_spoke_cone_norm_lower u v w hu hv hw huv huw hvw ha hb hc
  have hpn : ‖(p:Pt)‖ = 1 := by
    simpa only [Metric.mem_sphere,dist_zero_right] using p.property
  rw [←he,hpn] at hNorm
  have hSum : 0 < a+b+c := by
    by_contra! h
    have ha0 : a = 0 := by linarith only [ha,hb,hc,h]
    have hb0 : b = 0 := by linarith only [ha,hb,hc,h]
    have hc0 : c = 0 := by linarith only [ha,hb,hc,h]
    rw [ha0,hb0,hc0,zero_smul,zero_smul,zero_smul,add_zero,add_zero] at he
    have H := hpn
    rw [he,norm_zero] at H
    norm_num at H
  have H := congrArg (fun x : Pt => ⟪x,(p:Pt)⟫) he
  rw [real_inner_self_eq_norm_sq,hpn,inner_add_left,inner_add_left,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_left] at H
  by_contra! h
  rcases ha.eq_or_lt with ha0 | ha0
  · rcases hb.eq_or_lt with hb0 | hb0
    · have hc0 : 0 < c := by linarith only [hSum,ha0,hb0]
      subst ha0 hb0
      nlinarith only [H,hNorm,mul_lt_mul_of_pos_left h.2.2 hc0]
    · subst ha0
      nlinarith only [H,hNorm,mul_lt_mul_of_pos_left h.2.1 hb0,
        mul_le_mul_of_nonneg_left h.2.2.le hc]
  · nlinarith only [H,hNorm,mul_lt_mul_of_pos_left h.1 ha0,
      mul_le_mul_of_nonneg_left h.2.1.le hb,mul_le_mul_of_nonneg_left h.2.2.le hc]

private theorem short_arc_nonincident_dot_lt (x u v : Pt)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : (1/3:ℝ) ≤ ⟪u,v⟫)
    (hxu : ⟪x,u⟫ ≤ 1/2) (hxv : ⟪x,v⟫ ≤ 1/2) {p : Pt} (hp : p ∈ minorArc u v) :
    ⟪x,p⟫ < (31/50:ℝ) := by
  obtain ⟨a,b,ha,hb,hPos,rfl⟩ := hp
  let W := a • u+b • v
  have hNorm := short_arc_norm_sq_lower u v hu hv huv a b ha hb
  have hNorm' : (102/125:ℝ)*(a+b) ≤ ‖W‖ := by
    have H : ((102/125:ℝ)*(a+b))^2 ≤ ‖W‖^2 := by
      unfold W
      nlinarith only [hNorm,sq_nonneg (a+b)]
    have H' := Real.le_sqrt_of_sq_le H
    rwa [Real.sqrt_sq (norm_nonneg _)] at H'
  have hW : 0 < ‖W‖ := (mul_pos (by norm_num) hPos).trans_le hNorm'
  change ⟪x,rayPoint W⟫ < _
  rw [rayPoint_inner]
  apply (div_lt_iff₀ hW).mpr
  unfold W
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  have H := mul_le_mul_of_nonneg_left hNorm' (show (0:ℝ) ≤ 31/50 by norm_num)
  linarith only [H,hPos,mul_le_mul_of_nonneg_left hxu ha,mul_le_mul_of_nonneg_left hxv hb]

theorem physical_active_spoke_triangle_excludes_other_vertex {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (a b c x : ContactStarVertex X o)
    (hAB : 2*c₀^2-1 ≤ ⟪contactStarRay a,contactStarRay b⟫)
    (hAC : (contactShortGraph X o).Adj a c) (hBC : (contactShortGraph X o).Adj b c)
    (hx : x ≠ a ∧ x ≠ b ∧ x ≠ c) :
    complementaryVertexDirection x ∉
      sphericalMinorTriangle (contactStarRay a) (contactStarRay b) (contactStarRay c) := by
  intro hp
  have H := active_spoke_triangle_has_close_corner _ _ _
    (contactStarRay_norm a) (contactStarRay_norm b) (contactStarRay_norm c)
    hAB hAC.2.le hBC.2.le _ hp
  rcases H with H | H | H
  · exact (not_le_of_gt (by norm_num : (1/2:ℝ) < 31/50))
      (H.trans (contactStarRay_inner_le_half hX a x hx.1.symm))
  · exact (not_le_of_gt (by norm_num : (1/2:ℝ) < 31/50))
      (H.trans (contactStarRay_inner_le_half hX b x hx.2.1.symm))
  · exact (not_le_of_gt (by norm_num : (1/2:ℝ) < 31/50))
      (H.trans (contactStarRay_inner_le_half hX c x hx.2.2.symm))

theorem physical_active_spoke_triangle_excludes_nonincident_edge {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (a b c : ContactStarVertex X o) (d : ActualStarDart X o)
    (hAB : 2*c₀^2-1 ≤ ⟪contactStarRay a,contactStarRay b⟫)
    (hAC : (contactShortGraph X o).Adj a c) (hBC : (contactShortGraph X o).Adj b c)
    (ha : a ≠ d.fst ∧ a ≠ d.snd) (hb : b ≠ d.fst ∧ b ≠ d.snd) (hc : c ≠ d.fst ∧ c ≠ d.snd) :
    Disjoint (sphericalMinorTriangle (contactStarRay a) (contactStarRay b) (contactStarRay c))
      (sphericalMinorArc (contactStarRay d.fst) (contactStarRay d.snd)) := by
  apply Set.disjoint_left.mpr
  intro p hp hTrace
  have H := active_spoke_triangle_has_close_corner _ _ _
    (contactStarRay_norm a) (contactStarRay_norm b) (contactStarRay_norm c)
    hAB hAC.2.le hBC.2.le _ hp
  have hClear (x : ContactStarVertex X o) (hx : x ≠ d.fst ∧ x ≠ d.snd) :
      ⟪contactStarRay x,(p:Pt)⟫ < (31/50:ℝ) :=
    short_arc_nonincident_dot_lt _ _ _ (contactStarRay_norm d.fst) (contactStarRay_norm d.snd)
      d.adj.2.le (contactStarRay_inner_le_half hX x d.fst hx.1)
      (contactStarRay_inner_le_half hX x d.snd hx.2) hTrace
  rcases H with H | H | H
  · exact (not_le_of_gt (hClear a ha)) H
  · exact (not_le_of_gt (hClear b hb)) H
  · exact (not_le_of_gt (hClear c hc)) H

#print axioms physical_active_spoke_triangle_excludes_other_vertex
#print axioms physical_active_spoke_triangle_excludes_nonincident_edge

end
end Erdos1084.PaperBUniform
