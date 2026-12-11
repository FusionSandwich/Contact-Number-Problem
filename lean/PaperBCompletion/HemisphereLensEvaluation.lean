import PaperBCompletion.HemisphereLensCylindrical

/-!
# Actual hemisphere-lune area from exact Euclidean integration

The angle interval is proved independently; its width evaluates the actual
cylindrical integral. An orthogonal pair-axis map transports the conclusion
to arbitrary unit normals. No spherical lune-area formula is assumed.
-/
namespace Erdos1084.PaperBCompletion

open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set MeasureTheory Classical
open scoped ENNReal RealInnerProductSpace

def hemisphereCoordinateBody (b d : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | q.1^2+q.2.1^2+q.2.2^2 ≤ 1 ∧ 0 ≤ q.1 ∧ 0 ≤ b*q.1+d*q.2.1}

theorem hemisphere_cartesian_volume_equiv (b d : ℝ) :
    volume (hemisphereCartesianBody b d) = volume (hemisphereCoordinateBody b d) := by
  change volume (MeasurableEquiv.prodAssoc ⁻¹' hemisphereCoordinateBody b d) = _
  exact volume_preserving_prodAssoc.measure_preimage_equiv _

theorem hemisphere_cone_coordinates (b d : ℝ) :
    unitCone (EuclideanSpace.single 0 1) 0 ∩ unitCone (triplePoint (b,d,0)) 0 =
      triplePoint '' hemisphereCoordinateBody b d := by
  have hn (p : Pt) : ‖p‖^2 = (p 0)^2+(p 1)^2+(p 2)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_succ]
    ring
  have hi0 (p : Pt) : ⟪p,EuclideanSpace.single 0 1⟫ = p 0 := by
    simp [EuclideanSpace.inner_single_right]
  have hi (p : Pt) : ⟪p,triplePoint (b,d,0)⟫ = b*p 0+d*p 1 := by
    simp [triplePoint,PiLp.inner_apply,Fin.sum_univ_succ,mul_comm]
  ext p
  simp only [Set.mem_inter_iff,unitCone,Set.mem_setOf_eq,zero_mul,hi0,hi]
  constructor
  · rintro ⟨⟨hp,hx⟩,⟨_,hy⟩⟩
    have he : triplePoint (p 0,p 1,p 2) = p := coordinateEquiv.symm_apply_apply p
    refine ⟨(p 0,p 1,p 2),?_,he⟩
    change (p 0)^2+(p 1)^2+(p 2)^2 ≤ 1 ∧ 0 ≤ p 0 ∧ 0 ≤ b*p 0+d*p 1
    exact ⟨by nlinarith [hn p,norm_nonneg p],hx,hy⟩
  · rintro ⟨q,hq,rfl⟩
    rcases q with ⟨a,c,e⟩
    change a^2+c^2+e^2 ≤ 1 ∧ 0 ≤ a ∧ 0 ≤ b*a+d*c at hq
    have hnorm := hn (triplePoint (a,c,e))
    change ‖triplePoint (a,c,e)‖^2 = a^2+c^2+e^2 at hnorm
    have hle : ‖triplePoint (a,c,e)‖ ≤ 1 := by
      nlinarith [hq.1,norm_nonneg (triplePoint (a,c,e))]
    exact ⟨⟨hle,hq.2.1⟩,⟨hle,hq.2.2⟩⟩

theorem hemisphereCartesianBody_volume_angle (beta : ℝ)
    (hb0 : Real.pi/2 < beta) (hb1 : beta < Real.pi) :
    volume (hemisphereCartesianBody (Real.cos beta) (Real.sin beta)) =
      ENNReal.ofReal ((2/3 : ℝ)*(Real.pi-beta)) := by
  rw [hemisphereCartesianBody_polar_volume]
  have he : (∫⁻ θ in Ioo (-Real.pi) Real.pi,
      if hemisphereAzimuth (Real.cos beta) (Real.sin beta) θ then
        ENNReal.ofReal (2/3 : ℝ) else 0) =
      ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        (Icc (beta-Real.pi/2) (Real.pi/2)).indicator
          (fun _ : ℝ => ENNReal.ofReal (2/3 : ℝ)) θ := by
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro θ hθ
    beta_reduce
    have hiff : hemisphereAzimuth (Real.cos beta) (Real.sin beta) θ ↔
        θ ∈ Icc (beta-Real.pi/2) (Real.pi/2) :=
      hemisphere_lens_azimuth_iff beta θ hb0 hb1 hθ.1 hθ.2
    by_cases H : hemisphereAzimuth (Real.cos beta) (Real.sin beta) θ
    · rw [if_pos H,Set.indicator_of_mem (hiff.mp H)]
    · rw [if_neg H,Set.indicator_of_notMem (fun h => H (hiff.mpr h))]
  rw [he,setLIntegral_indicator measurableSet_Icc]
  have hs : Icc (beta-Real.pi/2) (Real.pi/2) ⊆ Ioo (-Real.pi) Real.pi := by
    intro θ hθ
    constructor <;> linarith [hθ.1,hθ.2,Real.pi_pos]
  rw [Set.inter_eq_left.mpr hs,lintegral_const,Measure.restrict_apply MeasurableSet.univ]
  simp only [Set.univ_inter,Real.volume_Icc]
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2/3)]
  congr 1
  ring

theorem hemisphere_cone_volume_angle (beta : ℝ)
    (hb0 : Real.pi/2 < beta) (hb1 : beta < Real.pi) :
    volume (unitCone (EuclideanSpace.single 0 1) 0 ∩
      unitCone (triplePoint (Real.cos beta,Real.sin beta,0)) 0) =
      ENNReal.ofReal ((2/3 : ℝ)*(Real.pi-beta)) := by
  rw [hemisphere_cone_coordinates,triplePoint_volume_image,
    ← hemisphere_cartesian_volume_equiv,hemisphereCartesianBody_volume_angle beta hb0 hb1]

theorem hemisphere_axis_lens_area (beta : ℝ)
    (hb0 : Real.pi/2 < beta) (hb1 : beta < Real.pi) :
    solidAngle (unitLens (EuclideanSpace.single 0 1)
      (triplePoint (Real.cos beta,Real.sin beta,0)) 0) =
      ENNReal.ofReal (2*(Real.pi-beta)) := by
  rw [unitLens_solidAngle_eq_cone_volume,hemisphere_cone_volume_angle beta hb0 hb1,
    show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
  congr 1
  ring

/-- The actual lune formula, derived from Euclidean volume rather than supplied. -/
theorem actual_hemisphere_lens_real_area (u v : Pt) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (beta : ℝ) (hb0 : Real.pi/2 < beta) (hb1 : beta < Real.pi)
    (hi : ⟪u,v⟫ = Real.cos beta) :
    solidAngle.real (unitLens u v 0) = 2*(Real.pi-beta) := by
  obtain ⟨e,he0,hev⟩ := exists_pair_axis_isometry u v hu hv (Real.cos beta)
    (Real.neg_one_le_cos beta) (Real.cos_le_one beta) hi
  have hsin : 0 ≤ Real.sin beta := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith [Real.pi_pos]) hb1.le
  have hs : Real.sqrt (1-(Real.cos beta)^2) = Real.sin beta := by
    rw [show 1-(Real.cos beta)^2 = (Real.sin beta)^2 by
      linarith [Real.sin_sq_add_cos_sq beta],Real.sqrt_sq hsin]
  have hev' : e (triplePoint (Real.cos beta,Real.sin beta,0)) = v := by
    simpa only [triplePoint,hs] using hev
  have H := unitLens_solidAngle_isometry e (EuclideanSpace.single 0 1)
    (triplePoint (Real.cos beta,Real.sin beta,0)) 0
  rw [he0,hev'] at H
  rw [Measure.real,H,hemisphere_axis_lens_area beta hb0 hb1,
    ENNReal.toReal_ofReal (by linarith)]

#print axioms hemisphere_cone_volume_angle
#print axioms hemisphere_axis_lens_area
#print axioms actual_hemisphere_lens_real_area

end Erdos1084.PaperBCompletion
