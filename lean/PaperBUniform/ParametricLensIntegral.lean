import Chain3D.PaperBLensCylindrical

/-!
The cylindrical lens computation in PaperBLensCylindrical extends to
a variable positive cap cosine. We use the same coordinate and measure
maps so the result describes the actual intersection of two caps.
-/
namespace Erdos1084.PaperBUniform

open Set MeasureTheory Classical Chain3D Chain3D.PaperB
open scoped ENNReal Interval RealInnerProductSpace Pointwise
local notation "!₂[" a "," b "," c "]" =>
  (Equiv.symm (WithLp.equiv 2 (Fin 3 → ℝ)) ![a,b,c])

noncomputable def paramLensBody (g b d : ℝ) : Set Pt :=
  unitCone (EuclideanSpace.single 0 1) g ∩ unitCone (!₂[b,d,0]) g

noncomputable def paramLensCoordinates (g b d : ℝ) : Set (ℝ × ℝ × ℝ) :=
  triplePoint ⁻¹' paramLensBody g b d

noncomputable def paramCartesianLens (g b d : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  MeasurableEquiv.prodAssoc ⁻¹' paramLensCoordinates g b d

theorem mem_paramCartesianLens (g b d z y x : ℝ) :
    ((z,y),x) ∈ paramCartesianLens g b d ↔
      ‖triplePoint (z,y,x)‖ ≤ 1 ∧ g * ‖triplePoint (z,y,x)‖ ≤ z ∧
      g * ‖triplePoint (z,y,x)‖ ≤ b*z+d*y := by
  change triplePoint (z,y,x) ∈ paramLensBody g b d ↔ _
  have hinner (p : Pt) : ⟪p, (!₂[b,d,0] : Pt)⟫ = b * p 0 + d * p 1 := by
    simp [PiLp.inner_apply, Fin.sum_univ_succ]
  simp only [paramLensBody, Set.mem_inter_iff, unitCone, Set.mem_setOf_eq,
    EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul, hinner]
  change (_ ∧ g * ‖triplePoint (z,y,x)‖ ≤ z) ∧
    (_ ∧ g * ‖triplePoint (z,y,x)‖ ≤ b * z + d * y) ↔ _
  constructor
  · rintro ⟨hx, _, hy⟩
    exact ⟨hx.1, hx.2, hy⟩
  · rintro ⟨h, hx, hy⟩
    exact ⟨⟨h, hx⟩, h, hy⟩

theorem paramCartesianLens_isClosed (g b d : ℝ) : IsClosed (paramCartesianLens g b d) := by
  let f : ((ℝ × ℝ) × ℝ) → Pt := fun q => triplePoint (q.1.1,q.1.2,q.2)
  have hf : Continuous (fun q => ‖f q‖) := by
    have hn (q : (ℝ × ℝ) × ℝ) : ‖f q‖ = Real.sqrt (q.1.1^2 + q.1.2^2 + q.2^2) := by
      rw [← Real.sqrt_sq (norm_nonneg (f q)), EuclideanSpace.real_norm_sq_eq]
      simp [f, triplePoint, Fin.sum_univ_succ, add_assoc]
    simp_rw [hn]
    fun_prop
  have he : paramCartesianLens g b d =
      {q | ‖f q‖ ≤ 1} ∩ ({q | g * ‖f q‖ ≤ q.1.1} ∩
        {q | g * ‖f q‖ ≤ b*q.1.1+d*q.1.2}) := by
    ext q
    exact mem_paramCartesianLens g b d q.1.1 q.1.2 q.2
  rw [he]
  exact (isClosed_le hf continuous_const).inter
    ((isClosed_le (continuous_const.mul hf) (by fun_prop)).inter
      (isClosed_le (continuous_const.mul hf) (by fun_prop)))

theorem paramCartesianLens_volume (g b d : ℝ) :
    volume (paramCartesianLens g b d) = volume (paramLensBody g b d) := by
  have h : triplePoint '' paramLensCoordinates g b d = paramLensBody g b d := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · intro hp
      refine ⟨coordinateEquiv p, ?_, coordinateEquiv.symm_apply_apply p⟩
      change coordinateEquiv.symm (coordinateEquiv p) ∈ paramLensBody g b d
      rwa [coordinateEquiv.symm_apply_apply]
  rw [← h, triplePoint_volume_image]
  exact volume_preserving_prodAssoc.measure_preimage_equiv _

theorem param_section_set (g : ℝ) (hg : 0 < g) (b d ρ θ : ℝ) (hρ : 0 < ρ) :
    Prod.mk (polarCoord.symm (ρ,θ)) ⁻¹' paramCartesianLens g b d =
      if g ≤ lensAzimuthFloor b d θ then
        {x : ℝ | ρ ∈ Icc 0 1 ∧
          x^2 ≤ coneSection (g/lensAzimuthFloor b d θ) ρ}
      else ∅ := by
  let m := lensAzimuthFloor b d θ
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
  change ((polarCoord.symm (ρ,θ)),x) ∈ paramCartesianLens g b d ↔ _
  rw [polarCoord_symm_apply,mem_paramCartesianLens g b d,cylindrical_point_norm]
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

theorem param_section_volume (g : ℝ) (hg : 0 < g) (b d ρ θ : ℝ) (hρ : 0 < ρ) :
    volume (Prod.mk (polarCoord.symm (ρ,θ)) ⁻¹' paramCartesianLens g b d) =
      if g ≤ lensAzimuthFloor b d θ then
        (Icc (0 : ℝ) 1).indicator
          (fun t => ENNReal.ofReal (2*Real.sqrt
            (coneSection (g/lensAzimuthFloor b d θ) t))) ρ
      else 0 := by
  rw [param_section_set g hg b d ρ θ hρ]
  split_ifs with hm
  · by_cases hr : ρ ∈ Icc (0 : ℝ) 1
    · have he : {x : ℝ | ρ ∈ Icc 0 1 ∧ x^2 ≤
          coneSection (g/lensAzimuthFloor b d θ) ρ} =
          {x : ℝ | x^2 ≤ coneSection (g/lensAzimuthFloor b d θ) ρ} := by
        ext x
        simp only [Set.mem_setOf_eq,hr,true_and]
      rw [he,square_section_length,Set.indicator_of_mem hr]
    · have he : {x : ℝ | ρ ∈ Icc 0 1 ∧ x^2 ≤
          coneSection (g/lensAzimuthFloor b d θ) ρ} = ∅ := by
        ext x
        simp only [Set.mem_setOf_eq,hr,false_and,Set.mem_empty_iff_false]
      rw [he,measure_empty,Set.indicator_of_notMem hr]
  · exact measure_empty

theorem param_radial_integral (g : ℝ) (hg : 0 < g) (b d θ : ℝ) :
    (∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ*
      volume (Prod.mk (polarCoord.symm (ρ,θ)) ⁻¹' paramCartesianLens g b d)) =
      if g ≤ lensAzimuthFloor b d θ then
        ENNReal.ofReal ((2/3 : ℝ)*Real.sqrt
          (1-(g/lensAzimuthFloor b d θ)^2)) else 0 := by
  have he : (∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ*
      volume (Prod.mk (polarCoord.symm (ρ,θ)) ⁻¹' paramCartesianLens g b d)) =
      ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ*
        (if g ≤ lensAzimuthFloor b d θ then
          (Icc (0 : ℝ) 1).indicator
            (fun t => ENNReal.ofReal (2*Real.sqrt
              (coneSection (g/lensAzimuthFloor b d θ) t))) ρ else 0) := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro ρ hρ
    beta_reduce
    rw [param_section_volume g hg b d ρ θ hρ]
  rw [he]
  split_ifs with hm
  · let c := g/lensAzimuthFloor b d θ
    have hm0 : 0 < lensAzimuthFloor b d θ :=
      hg.trans_le hm
    have hc : 0 < c := div_pos hg hm0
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

theorem param_polar_volume (g : ℝ) (hg : 0 < g) (b d : ℝ) :
    volume (paramCartesianLens g b d) =
      ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        if g ≤ lensAzimuthFloor b d θ then
          ENNReal.ofReal ((2/3 : ℝ)*Real.sqrt
            (1-(g/lensAzimuthFloor b d θ)^2)) else 0 := by
  let f : (ℝ × ℝ) → ℝ≥0∞ := fun p => volume (Prod.mk p ⁻¹' paramCartesianLens g b d)
  have hf : Measurable f :=
    measurable_measure_prodMk_left (paramCartesianLens_isClosed g b d).measurableSet
  have hv : volume (paramCartesianLens g b d) = ∫⁻ p : ℝ × ℝ, f p := by
    rw [Measure.volume_eq_prod,Measure.prod_apply (paramCartesianLens_isClosed g b d).measurableSet]
  rw [hv,← Erdos1084.Chain3D.PaperB.lintegral_comp_polarCoord_symm f]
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
  exact param_radial_integral g hg b d θ

/-- An actual one-dimensional lens integral, with the radial variable eliminated. -/
theorem param_lens_azimuth_integral (g : ℝ) (hg : 0 < g) (b d : ℝ) :
    solidAngle (unitLens (EuclideanSpace.single 0 1) (!₂[b,d,0]) g) =
      ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        if g ≤ lensAzimuthFloor b d θ then
          ENNReal.ofReal (2*Real.sqrt
            (1-(g/lensAzimuthFloor b d θ)^2)) else 0 := by
  rw [unitLens_solidAngle_eq_cone_volume]
  change (3 : ℝ≥0∞) * volume (paramLensBody g b d) = _
  rw [← paramCartesianLens_volume, param_polar_volume g hg,
    ← lintegral_const_mul' (3 : ℝ≥0∞) _ (by norm_num)]
  apply lintegral_congr
  intro θ
  split_ifs
  · rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    ring
  · simp

theorem actual_param_lens_azimuth_integral (g : ℝ) (hg : 0 < g) (u v : Pt) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hb : -1 < ⟪u,v⟫) (hb1 : ⟪u,v⟫ < 1) :
    solidAngle (unitLens u v g) =
      ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        if g ≤ lensAzimuthFloor ⟪u,v⟫ (Real.sqrt (1-⟪u,v⟫^2)) θ then
          ENNReal.ofReal (2*Real.sqrt
            (1-(g/lensAzimuthFloor ⟪u,v⟫ (Real.sqrt (1-⟪u,v⟫^2)) θ)^2))
        else 0 := by
  obtain ⟨e,he0,hev⟩ := exists_pair_axis_isometry u v hu hv ⟪u,v⟫
    (by linarith) (by linarith) rfl
  calc
    _ = solidAngle (unitLens (e (EuclideanSpace.single 0 1))
        (e (!₂[⟪u,v⟫,Real.sqrt (1-⟪u,v⟫^2),0])) g) := by rw [he0,hev]
    _ = _ := (unitLens_solidAngle_isometry e _ _ _).trans (param_lens_azimuth_integral g hg _ _)

#print axioms actual_param_lens_azimuth_integral
end Erdos1084.PaperBUniform
