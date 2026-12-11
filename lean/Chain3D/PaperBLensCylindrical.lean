import Chain3D.PaperBLensCalculus
import Chain3D.PaperBCylindricalKernel
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Actual lens integration in cylindrical coordinates

The radial integral below is evaluated continuously, including the endpoint
where its square-root derivative is singular. The application to the actual
cone uses the same Lebesgue measure as the preceding lens construction.
-/
namespace Erdos1084.Chain3D.PaperB

open Set MeasureTheory Classical
open scoped ENNReal Interval RealInnerProductSpace
local notation "!₂[" a "," b "," c "]" =>
  (Equiv.symm (WithLp.equiv 2 (Fin 3 → ℝ)) ![a,b,c])

/-- Exact integration of the cylindrical radial profile, not a sample test. -/
theorem cylindrical_profile_integral (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) :
    (∫ x in (0 : ℝ)..(1 : ℝ), 2*x*Real.sqrt (coneSection c x)) =
      (2/3 : ℝ)*Real.sqrt (1-c^2) := by
  let k := (1-c^2)/c^2
  have hk0 : 0 ≤ k := div_nonneg (by nlinarith) (sq_nonneg c)
  have hk : k*c^2 = 1-c^2 := by dsimp [k]; field_simp
  have hcont : Continuous (fun x : ℝ => 2*x*Real.sqrt (coneSection c x)) := by
    unfold coneSection
    fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 c) (hcont.intervalIntegrable c 1)]
  have hlo : (∫ x in (0 : ℝ)..c, 2*x*Real.sqrt (coneSection c x)) =
      ∫ x in (0 : ℝ)..c, (2*Real.sqrt k)*x^2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hc.le] at hx
    have hx2 : x^2 ≤ c^2 := by nlinarith [hx.1,hx.2]
    have hm := mul_le_mul_of_nonneg_left hx2 (by linarith : 0 ≤ k+1)
    change 2*x*Real.sqrt (min (k*x^2) (1-x^2)) = _
    rw [min_eq_left (by nlinarith [hm]),Real.sqrt_mul hk0,Real.sqrt_sq hx.1]
    ring
  have hhi : (∫ x in c..(1 : ℝ), 2*x*Real.sqrt (coneSection c x)) =
      ∫ x in c..(1 : ℝ), 2*x*Real.sqrt (1-x^2) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hc1] at hx
    have hx2 : c^2 ≤ x^2 := by nlinarith [hx.1]
    have hm := mul_le_mul_of_nonneg_left hx2 (by linarith : 0 ≤ k+1)
    change 2*x*Real.sqrt (min (k*x^2) (1-x^2)) = _
    rw [min_eq_right (by nlinarith [hm])]
  rw [hlo,hhi,cylinder_outer_integral c hc.le hc1,
    intervalIntegral.integral_const_mul,integral_pow]
  have he : Real.sqrt k*c = Real.sqrt (1-c^2) := by
    have hsq : (Real.sqrt k*c)^2 = (Real.sqrt (1-c^2))^2 := by
      rw [mul_pow,Real.sq_sqrt hk0,Real.sq_sqrt (by nlinarith)]
      exact hk
    have hn : 0 ≤ Real.sqrt k*c := mul_nonneg (Real.sqrt_nonneg _) hc.le
    nlinarith [Real.sqrt_nonneg (1-c^2)]
  nlinarith

noncomputable def lensAzimuthFloor (b d θ : ℝ) : ℝ :=
  min (Real.cos θ) (b*Real.cos θ+d*Real.sin θ)

def cartesianLensBody (b d : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  MeasurableEquiv.prodAssoc ⁻¹' lensCoordinateBody b d

theorem cartesianLensBody_isClosed (b d : ℝ) : IsClosed (cartesianLensBody b d) := by
  exact (lensCoordinateBody_isClosed b d).preimage (by
    change Continuous (fun q : (ℝ × ℝ) × ℝ => (q.1.1,q.1.2,q.2))
    fun_prop)

theorem cartesianLensBody_volume (b d : ℝ) :
    volume (cartesianLensBody b d) = volume (lensCoordinateBody b d) := by
  exact volume_preserving_prodAssoc.measure_preimage_equiv _

theorem mem_cartesianLensBody (b d z y x : ℝ) :
    ((z,y),x) ∈ cartesianLensBody b d ↔
      ‖triplePoint (z,y,x)‖ ≤ 1 ∧
      Real.sqrt (2/3)*‖triplePoint (z,y,x)‖ ≤ z ∧
      Real.sqrt (2/3)*‖triplePoint (z,y,x)‖ ≤ b*z+d*y := by
  have he : triplePoint ⁻¹'
      (unitCone (EuclideanSpace.single 0 1) (Real.sqrt (2/3)) ∩
        unitCone (!₂[b,d,0]) (Real.sqrt (2/3))) = lensCoordinateBody b d := by
    rw [paper_lens_body_coordinates]
    exact Set.preimage_image_eq _ coordinateEquiv.symm.injective
  have hmem := Set.ext_iff.mp he (z,y,x)
  change (z,y,x) ∈ lensCoordinateBody b d ↔ _
  simpa [unitCone,EuclideanSpace.inner_single_right,triplePoint,
    PiLp.inner_apply,Fin.sum_univ_succ,and_assoc,and_left_comm,and_comm,mul_comm] using hmem.symm

theorem axial_slice_iff (c ρ x : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) :
    (‖triplePoint (ρ,0,x)‖ ≤ 1 ∧ c*‖triplePoint (ρ,0,x)‖ ≤ ρ) ↔
      ρ ∈ Icc 0 1 ∧ x^2 ≤ coneSection c ρ := by
  have he : triplePoint ⁻¹' axialCapBody c = circularSolid 0 1 (coneSection c) := by
    rw [axialCapBody_coordinates c hc hc1]
    exact Set.preimage_image_eq _ coordinateEquiv.symm.injective
  have hmem := Set.ext_iff.mp he (ρ,0,x)
  simpa [axialCapBody,circularSolid,triplePoint] using hmem

theorem cylindrical_point_norm (ρ θ x : ℝ) :
    ‖triplePoint (ρ*Real.cos θ,ρ*Real.sin θ,x)‖ = ‖triplePoint (ρ,0,x)‖ := by
  have hn (p : Pt) : ‖p‖^2 = (p 0)^2+(p 1)^2+(p 2)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_succ]
    ring
  have he : ‖triplePoint (ρ*Real.cos θ,ρ*Real.sin θ,x)‖^2 =
      ‖triplePoint (ρ,0,x)‖^2 := by
    rw [hn,hn]
    change (ρ*Real.cos θ)^2+(ρ*Real.sin θ)^2+x^2 = ρ^2+0^2+x^2
    calc
      _ = ρ^2*((Real.cos θ)^2+(Real.sin θ)^2)+x^2 := by ring
      _ = _ := by rw [Real.cos_sq_add_sin_sq]; ring
  nlinarith [norm_nonneg (triplePoint (ρ*Real.cos θ,ρ*Real.sin θ,x)),
    norm_nonneg (triplePoint (ρ,0,x))]

theorem cylindrical_section_set (b d ρ θ : ℝ) (hρ : 0 < ρ) :
    Prod.mk (polarCoord.symm (ρ,θ)) ⁻¹' cartesianLensBody b d =
      if Real.sqrt (2/3) ≤ lensAzimuthFloor b d θ then
        {x : ℝ | ρ ∈ Icc 0 1 ∧
          x^2 ≤ coneSection (Real.sqrt (2/3)/lensAzimuthFloor b d θ) ρ}
      else ∅ := by
  let m := lensAzimuthFloor b d θ
  let g := Real.sqrt (2/3 : ℝ)
  have hg : 0 < g := Real.sqrt_pos.mpr (by norm_num)
  have hmin (x : ℝ) :
      (g*‖triplePoint (ρ,0,x)‖ ≤ ρ*Real.cos θ ∧
      g*‖triplePoint (ρ,0,x)‖ ≤ b*(ρ*Real.cos θ)+d*(ρ*Real.sin θ)) ↔
      g*‖triplePoint (ρ,0,x)‖ ≤ ρ*m := by
    have he : b*(ρ*Real.cos θ)+d*(ρ*Real.sin θ) = ρ*(b*Real.cos θ+d*Real.sin θ) := by ring
    rw [he]
    dsimp [m,lensAzimuthFloor]
    rw [mul_min_of_nonneg _ _ hρ.le,le_min_iff]
  have hnecess (x : ℝ) (h : g*‖triplePoint (ρ,0,x)‖ ≤ ρ*m) : g ≤ m := by
    have hn := EuclideanSpace.real_norm_sq_eq (triplePoint (ρ,0,x))
    have hn' : ‖triplePoint (ρ,0,x)‖^2 = ρ^2+x^2 := by
      simpa [triplePoint,Fin.sum_univ_succ] using hn
    have hN : ρ ≤ ‖triplePoint (ρ,0,x)‖ := by
      nlinarith [norm_nonneg (triplePoint (ρ,0,x)),sq_nonneg x]
    nlinarith
  ext x
  change ((polarCoord.symm (ρ,θ)),x) ∈ cartesianLensBody b d ↔ _
  rw [polarCoord_symm_apply,mem_cartesianLensBody,cylindrical_point_norm]
  rw [hmin]
  by_cases hm : g ≤ m
  · have hm0 : 0 < m := hg.trans_le hm
    have hc : 0 < g/m := div_pos hg hm0
    have hc1 : g/m ≤ 1 := (div_le_one hm0).mpr hm
    rw [if_pos hm]
    have hdiv : g*‖triplePoint (ρ,0,x)‖ ≤ ρ*m ↔
        (g/m)*‖triplePoint (ρ,0,x)‖ ≤ ρ := by
      rw [div_mul_eq_mul_div,div_le_iff₀ hm0]
    rw [hdiv]
    exact axial_slice_iff (g/m) ρ x hc hc1
  · rw [if_neg hm]
    simp only [Set.mem_empty_iff_false,iff_false,not_and]
    intro _ h
    exact hm (hnecess x h)

theorem cylindrical_section_volume (b d ρ θ : ℝ) (hρ : 0 < ρ) :
    volume (Prod.mk (polarCoord.symm (ρ,θ)) ⁻¹' cartesianLensBody b d) =
      if Real.sqrt (2/3) ≤ lensAzimuthFloor b d θ then
        (Icc (0 : ℝ) 1).indicator
          (fun t => ENNReal.ofReal (2*Real.sqrt
            (coneSection (Real.sqrt (2/3)/lensAzimuthFloor b d θ) t))) ρ
      else 0 := by
  rw [cylindrical_section_set b d ρ θ hρ]
  split_ifs with hm
  · by_cases hr : ρ ∈ Icc (0 : ℝ) 1
    · have he : {x : ℝ | ρ ∈ Icc 0 1 ∧ x^2 ≤
          coneSection (Real.sqrt (2/3)/lensAzimuthFloor b d θ) ρ} =
          {x : ℝ | x^2 ≤ coneSection (Real.sqrt (2/3)/lensAzimuthFloor b d θ) ρ} := by
        ext x
        simp only [Set.mem_setOf_eq,hr,true_and]
      rw [he,square_section_length,Set.indicator_of_mem hr]
    · have he : {x : ℝ | ρ ∈ Icc 0 1 ∧ x^2 ≤
          coneSection (Real.sqrt (2/3)/lensAzimuthFloor b d θ) ρ} = ∅ := by
        ext x
        simp only [Set.mem_setOf_eq,hr,false_and,Set.mem_empty_iff_false]
      rw [he,measure_empty,Set.indicator_of_notMem hr]
  · exact measure_empty

theorem cylindrical_profile_lintegral (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) :
    (∫⁻ ρ in Ioc (0 : ℝ) 1,
      ENNReal.ofReal ρ*ENNReal.ofReal (2*Real.sqrt (coneSection c ρ))) =
      ENNReal.ofReal ((2/3 : ℝ)*Real.sqrt (1-c^2)) := by
  have he : (∫⁻ ρ in Ioc (0 : ℝ) 1,
        ENNReal.ofReal ρ*ENNReal.ofReal (2*Real.sqrt (coneSection c ρ))) =
        ∫⁻ ρ in Ioc (0 : ℝ) 1,
          ENNReal.ofReal (2*ρ*Real.sqrt (coneSection c ρ)) := by
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro ρ hρ
    beta_reduce
    rw [← ENNReal.ofReal_mul hρ.1.le]
    congr 1
    ring
  rw [he]
  have hfi : IntegrableOn (fun ρ : ℝ => 2*ρ*Real.sqrt (coneSection c ρ)) (Ioc 0 1) := by
    exact ((by unfold coneSection; fun_prop :
      Continuous (fun ρ : ℝ => 2*ρ*Real.sqrt (coneSection c ρ))).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      (fun ρ : ℝ => 2*ρ*Real.sqrt (coneSection c ρ)) := by
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    exact Filter.Eventually.of_forall (fun ρ hρ => mul_nonneg (mul_nonneg (by norm_num) hρ.1.le) (Real.sqrt_nonneg _))
  rw [← ofReal_integral_eq_lintegral_ofReal hfi hnn,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    cylindrical_profile_integral c hc hc1]

theorem cylindrical_lens_radial_integral (b d θ : ℝ) :
    (∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ*
      volume (Prod.mk (polarCoord.symm (ρ,θ)) ⁻¹' cartesianLensBody b d)) =
      if Real.sqrt (2/3) ≤ lensAzimuthFloor b d θ then
        ENNReal.ofReal ((2/3 : ℝ)*Real.sqrt
          (1-(Real.sqrt (2/3)/lensAzimuthFloor b d θ)^2)) else 0 := by
  have he : (∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ*
      volume (Prod.mk (polarCoord.symm (ρ,θ)) ⁻¹' cartesianLensBody b d)) =
      ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ*
        (if Real.sqrt (2/3) ≤ lensAzimuthFloor b d θ then
          (Icc (0 : ℝ) 1).indicator
            (fun t => ENNReal.ofReal (2*Real.sqrt
              (coneSection (Real.sqrt (2/3)/lensAzimuthFloor b d θ) t))) ρ else 0) := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro ρ hρ
    beta_reduce
    rw [cylindrical_section_volume b d ρ θ hρ]
  rw [he]
  split_ifs with hm
  · let c := Real.sqrt (2/3)/lensAzimuthFloor b d θ
    have hm0 : 0 < lensAzimuthFloor b d θ :=
      (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2/3)).trans_le hm
    have hc : 0 < c := div_pos (Real.sqrt_pos.mpr (by norm_num)) hm0
    have hc1 : c ≤ 1 := (div_le_one hm0).mpr hm
    have hi : (fun ρ : ℝ => ENNReal.ofReal ρ*
        (Icc (0 : ℝ) 1).indicator (fun t => ENNReal.ofReal (2*Real.sqrt (coneSection c t))) ρ) =
        (Icc (0 : ℝ) 1).indicator
          (fun ρ => ENNReal.ofReal ρ*ENNReal.ofReal (2*Real.sqrt (coneSection c ρ))) := by
      funext ρ
      by_cases hρ : ρ ∈ Icc (0 : ℝ) 1 <;> simp [hρ]
    rw [hi,setLIntegral_indicator measurableSet_Icc]
    have hset : Icc (0 : ℝ) 1 ∩ Ioi 0 = Ioc 0 1 := by
      ext ρ
      simp only [mem_inter_iff,mem_Icc,mem_Ioi,mem_Ioc]
      constructor
      · rintro ⟨⟨_,hu⟩,hl⟩
        exact ⟨hl,hu⟩
      · rintro ⟨hl,hu⟩
        exact ⟨⟨hl.le,hu⟩,hl⟩
    rw [hset]
    exact cylindrical_profile_lintegral c hc hc1
  · simp

theorem cartesianLensBody_polar_volume (b d : ℝ) :
    volume (cartesianLensBody b d) =
      ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        if Real.sqrt (2/3) ≤ lensAzimuthFloor b d θ then
          ENNReal.ofReal ((2/3 : ℝ)*Real.sqrt
            (1-(Real.sqrt (2/3)/lensAzimuthFloor b d θ)^2)) else 0 := by
  let f : (ℝ × ℝ) → ℝ≥0∞ := fun p => volume (Prod.mk p ⁻¹' cartesianLensBody b d)
  have hf : Measurable f :=
    measurable_measure_prodMk_left (cartesianLensBody_isClosed b d).measurableSet
  have hv : volume (cartesianLensBody b d) = ∫⁻ p : ℝ × ℝ, f p := by
    rw [Measure.volume_eq_prod,Measure.prod_apply (cartesianLensBody_isClosed b d).measurableSet]
  rw [hv,← lintegral_comp_polarCoord_symm f]
  change (∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
    ENNReal.ofReal p.1*f (polarCoord.symm p)) = _
  have hpol : Continuous (polarCoord.symm : ℝ × ℝ → ℝ × ℝ) := by
    change Continuous (fun p : ℝ × ℝ => (p.1*Real.cos p.2,p.1*Real.sin p.2))
    fun_prop
  have hF : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1*f (polarCoord.symm p)) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul
      (hf.comp hpol.measurable)
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm
    (fun p : ℝ × ℝ => ENNReal.ofReal p.1*f (polarCoord.symm p)) hF.aemeasurable]
  apply lintegral_congr
  intro θ
  exact cylindrical_lens_radial_integral b d θ

/-- An actual one-dimensional lens integral, with the radial variable eliminated. -/
theorem paper_lens_azimuth_integral (b d : ℝ) :
    solidAngle (unitLens (EuclideanSpace.single 0 1) (!₂[b,d,0]) (Real.sqrt (2/3))) =
      ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        if Real.sqrt (2/3) ≤ lensAzimuthFloor b d θ then
          ENNReal.ofReal (2*Real.sqrt
            (1-(Real.sqrt (2/3)/lensAzimuthFloor b d θ)^2)) else 0 := by
  rw [unitLens_solidAngle_eq_cone_volume,paper_lens_body_coordinates,
    triplePoint_volume_image,← cartesianLensBody_volume,cartesianLensBody_polar_volume,
    ← lintegral_const_mul' (3 : ℝ≥0∞) _ (by norm_num)]
  apply lintegral_congr
  intro θ
  split_ifs
  · rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    ring
  · simp

theorem actual_pair_lens_azimuth_integral (u v : Pt) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hb : 1/3 ≤ ⟪u,v⟫) (hb1 : ⟪u,v⟫ ≤ 1/2) :
    solidAngle (unitLens u v (Real.sqrt (2/3))) =
      ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        if Real.sqrt (2/3) ≤ lensAzimuthFloor ⟪u,v⟫ (Real.sqrt (1-⟪u,v⟫^2)) θ then
          ENNReal.ofReal (2*Real.sqrt
            (1-(Real.sqrt (2/3)/lensAzimuthFloor ⟪u,v⟫ (Real.sqrt (1-⟪u,v⟫^2)) θ)^2))
        else 0 := by
  obtain ⟨e,he0,hev⟩ := exists_pair_axis_isometry u v hu hv ⟪u,v⟫
    (by linarith) (by linarith) rfl
  calc
    _ = solidAngle (unitLens (e (EuclideanSpace.single 0 1))
        (e (!₂[⟪u,v⟫,Real.sqrt (1-⟪u,v⟫^2),0])) (Real.sqrt (2/3))) := by rw [he0,hev]
    _ = _ := (unitLens_solidAngle_isometry e _ _ _).trans (paper_lens_azimuth_integral _ _)

#print axioms cylindrical_profile_integral
#print axioms cartesianLensBody_polar_volume
#print axioms actual_pair_lens_azimuth_integral
end Erdos1084.Chain3D.PaperB
