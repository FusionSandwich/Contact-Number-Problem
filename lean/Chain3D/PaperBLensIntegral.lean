import Chain3D.PaperBCapIntegration
import Chain3D.PaperBGeometry
import PaperBCompletion.PairAxisIsometry

/-! Selected actual lens integral proof bodies from the earlier development.
Already qualified generic lens and pair-axis declarations are imported, not repeated. -/
local notation "!₂[" a "," b "," c "]" => (Equiv.symm (WithLp.equiv 2 (Fin 3 → ℝ)) ![a,b,c])
namespace Erdos1084.Chain3D.PaperB
open Set MeasureTheory Classical
open scoped ENNReal Pointwise RealInnerProductSpace
noncomputable def lensSectionSquare (b d z y : ℝ) : ℝ :=
  min (z^2/2-y^2) (min ((3/2 : ℝ)*(b*z+d*y)^2-z^2-y^2) (1-z^2-y^2))

def lensCoordinateBody (b d : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | q.1 ∈ Icc 0 1 ∧ 0 ≤ b*q.1+d*q.2.1 ∧ q.2.2^2 ≤ lensSectionSquare b d q.1 q.2.1}

theorem square_section_length (q : ℝ) :
    volume {x : ℝ | x^2 ≤ q} = ENNReal.ofReal (2*Real.sqrt q) := by
  by_cases hq : 0 ≤ q
  · have he : {x : ℝ | x^2 ≤ q} = Icc (-Real.sqrt q) (Real.sqrt q) := by
      ext x
      simp only [Set.mem_setOf_eq,mem_Icc]
      have hs := Real.sq_sqrt hq
      constructor
      · intro h
        constructor <;> nlinarith [Real.sqrt_nonneg q]
      · rintro ⟨hl,hu⟩
        nlinarith [Real.sqrt_nonneg q]
    rw [he,Real.volume_Icc]
    congr 1
    ring
  · have he : {x : ℝ | x^2 ≤ q} = ∅ := by
      ext x
      simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]
      intro h
      linarith [sq_nonneg x]
    rw [he,Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hq)]
    simp

theorem paper_lens_body_coordinates (b d : ℝ) :
    unitCone (EuclideanSpace.single 0 1) (Real.sqrt (2/3)) ∩
      unitCone (!₂[b,d,0]) (Real.sqrt (2/3)) = triplePoint '' lensCoordinateBody b d := by
  have hg : 0 < Real.sqrt (2/3) := Real.sqrt_pos.mpr (by norm_num)
  have hg2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2/3)
  have hn (p : Pt) : ‖p‖^2 = (p 0)^2+(p 1)^2+(p 2)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_succ]
    ring
  have hi (p : Pt) : ⟪p,(!₂[b,d,0] : Pt)⟫ = b*(p 0)+d*(p 1) := by
    simp [PiLp.inner_apply,Fin.sum_univ_succ]
  ext p
  simp only [Set.mem_inter_iff,unitCone,Set.mem_setOf_eq,
    EuclideanSpace.inner_single_right,RCLike.conj_to_real,one_mul,hi]
  constructor
  · rintro ⟨⟨hpn,hpu⟩,hpv⟩
    have hz : 0 ≤ p 0 := (mul_nonneg hg.le (norm_nonneg p)).trans hpu
    have hv : 0 ≤ b*(p 0)+d*(p 1) :=
      (mul_nonneg hg.le (norm_nonneg p)).trans hpv.2
    have hsu := pow_le_pow_left₀ (mul_nonneg hg.le (norm_nonneg p)) hpu 2
    have hsv := pow_le_pow_left₀ (mul_nonneg hg.le (norm_nonneg p)) hpv.2 2
    have he : triplePoint (p 0,p 1,p 2) = p := coordinateEquiv.symm_apply_apply p
    refine ⟨(p 0,p 1,p 2),?_,he⟩
    change p 0 ∈ Icc 0 1 ∧ 0 ≤ b*(p 0)+d*(p 1) ∧
      (p 2)^2 ≤ min _ (min _ _)
    refine ⟨⟨hz,by nlinarith [hn p,sq_nonneg (p 1),sq_nonneg (p 2),norm_nonneg p]⟩,hv,?_⟩
    rw [mul_pow,hg2] at hsu hsv
    exact le_min (by nlinarith [hn p]) (le_min (by nlinarith [hn p])
      (by nlinarith [hn p,norm_nonneg p]))
  · rintro ⟨⟨z,y,x⟩,⟨hz,hv,hs⟩,rfl⟩
    have hnorm := hn (triplePoint (z,y,x))
    change ‖triplePoint (z,y,x)‖^2 = z^2+y^2+x^2 at hnorm
    change x^2 ≤ min (z^2/2-y^2) (min ((3/2 : ℝ)*(b*z+d*y)^2-z^2-y^2)
      (1-z^2-y^2)) at hs
    obtain ⟨hsu,hsv,hsb⟩ := (by simpa only [le_min_iff] using hs :
      x^2 ≤ z^2/2-y^2 ∧ x^2 ≤ (3/2 : ℝ)*(b*z+d*y)^2-z^2-y^2 ∧ x^2 ≤ 1-z^2-y^2)
    have hball : ‖triplePoint (z,y,x)‖ ≤ 1 := by
      nlinarith [norm_nonneg (triplePoint (z,y,x))]
    have hcu : Real.sqrt (2/3)*‖triplePoint (z,y,x)‖ ≤ z := by
      nlinarith [hz.1,norm_nonneg (triplePoint (z,y,x))]
    have hcv : Real.sqrt (2/3)*‖triplePoint (z,y,x)‖ ≤ b*z+d*y := by
      nlinarith [norm_nonneg (triplePoint (z,y,x))]
    exact ⟨⟨hball,hcu⟩,hball,hcv⟩

theorem lensCoordinateBody_isClosed (b d : ℝ) : IsClosed (lensCoordinateBody b d) := by
  have h1 : IsClosed {q : ℝ × ℝ × ℝ | q.1 ∈ Icc (0 : ℝ) 1} :=
    isClosed_Icc.preimage continuous_fst
  have h2 : IsClosed {q : ℝ × ℝ × ℝ | 0 ≤ b*q.1+d*q.2.1} :=
    isClosed_le continuous_const (by fun_prop)
  have h3 : IsClosed {q : ℝ × ℝ × ℝ | q.2.2^2 ≤ lensSectionSquare b d q.1 q.2.1} :=
    isClosed_le (by fun_prop) (by unfold lensSectionSquare; fun_prop)
  exact h1.inter (h2.inter h3)

theorem lensCoordinateBody_volume (b d : ℝ) :
    volume (lensCoordinateBody b d) =
      ∫⁻ z in Icc (0 : ℝ) 1, ∫⁻ y : ℝ,
        if 0 ≤ b*z+d*y then ENNReal.ofReal (2*Real.sqrt (lensSectionSquare b d z y)) else 0 := by
  rw [Measure.volume_eq_prod,Measure.prod_apply (lensCoordinateBody_isClosed b d).measurableSet]
  have houter : (fun z : ℝ => volume (Prod.mk z ⁻¹' lensCoordinateBody b d)) =
      (Icc (0 : ℝ) 1).indicator (fun z => ∫⁻ y : ℝ,
        if 0 ≤ b*z+d*y then ENNReal.ofReal (2*Real.sqrt (lensSectionSquare b d z y)) else 0) := by
    funext z
    by_cases hz : z ∈ Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hz]
      have hsec : Prod.mk z ⁻¹' lensCoordinateBody b d =
          {q : ℝ × ℝ | 0 ≤ b*z+d*q.1 ∧ q.2^2 ≤ lensSectionSquare b d z q.1} := by
        ext q
        change (z ∈ Icc 0 1 ∧ _ ∧ _) ↔ (_ ∧ _)
        simp only [hz,true_and]
      have hmsec : MeasurableSet {q : ℝ × ℝ | 0 ≤ b*z+d*q.1 ∧
          q.2^2 ≤ lensSectionSquare b d z q.1} := by
        exact ((isClosed_le continuous_const (by fun_prop :
          Continuous (fun q : ℝ × ℝ => b*z+d*q.1))).inter
          (isClosed_le (by fun_prop : Continuous (fun q : ℝ × ℝ => q.2^2))
            (by unfold lensSectionSquare; fun_prop))).measurableSet
      rw [hsec,Measure.volume_eq_prod,Measure.prod_apply hmsec]
      apply lintegral_congr
      intro y
      by_cases hy : 0 ≤ b*z+d*y
      · have hx : (Prod.mk y ⁻¹' {q : ℝ × ℝ | 0 ≤ b*z+d*q.1 ∧
              q.2^2 ≤ lensSectionSquare b d z q.1}) = {x : ℝ | x^2 ≤ lensSectionSquare b d z y} := by
          ext x
          simp only [Set.mem_preimage,Set.mem_setOf_eq,hy,true_and]
        rw [hx,if_pos hy,square_section_length]
      · have hx : (Prod.mk y ⁻¹' {q : ℝ × ℝ | 0 ≤ b*z+d*q.1 ∧
              q.2^2 ≤ lensSectionSquare b d z q.1}) = ∅ := by
          ext x
          simp only [Set.mem_preimage,Set.mem_setOf_eq,hy,false_and,Set.mem_empty_iff_false]
        rw [hx,measure_empty,if_neg hy]
    · have hx : Prod.mk z ⁻¹' lensCoordinateBody b d = ∅ := by
        ext q
        change (z ∈ Icc 0 1 ∧ _ ∧ _) ↔ False
        simp only [hz,false_and]
      rw [hx,measure_empty,Set.indicator_of_notMem hz]
  rw [houter,lintegral_indicator measurableSet_Icc]

theorem paper_lens_solidAngle_integral (b d : ℝ) :
    solidAngle (unitLens (EuclideanSpace.single 0 1) (!₂[b,d,0]) (Real.sqrt (2/3))) =
      (3 : ℝ≥0∞)*∫⁻ z in Icc (0 : ℝ) 1, ∫⁻ y : ℝ,
        if 0 ≤ b*z+d*y then ENNReal.ofReal (2*Real.sqrt (lensSectionSquare b d z y)) else 0 := by
  rw [unitLens_solidAngle_eq_cone_volume,paper_lens_body_coordinates,
    triplePoint_volume_image,lensCoordinateBody_volume]

theorem physical_paper_lens_integral (b : ℝ) (hb : 1/3 ≤ b) (hb1 : b ≤ 1/2) :
    ‖(!₂[b,Real.sqrt (1-b^2),0] : Pt)‖ = 1 ∧
    solidAngle (unitLens (EuclideanSpace.single 0 1)
      (!₂[b,Real.sqrt (1-b^2),0]) (Real.sqrt (2/3))) =
      (3 : ℝ≥0∞)*∫⁻ z in Icc (0 : ℝ) 1, ∫⁻ y : ℝ,
        if 0 ≤ b*z+Real.sqrt (1-b^2)*y then
          ENNReal.ofReal (2*Real.sqrt (lensSectionSquare b (Real.sqrt (1-b^2)) z y)) else 0 := by
  exact ⟨paper_lens_axis_norm_one b (by linarith) (by linarith),
    paper_lens_solidAngle_integral b (Real.sqrt (1-b^2))⟩

/-- The integral concerns ANY actual pair of unit rays in the short range,
not merely an asserted rotationally representative coordinate fixture. -/
theorem actual_pair_lens_integral (u v : Pt) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hb : 1/3 ≤ ⟪u,v⟫) (hb1 : ⟪u,v⟫ ≤ 1/2) :
    solidAngle (unitLens u v (Real.sqrt (2/3))) =
      (3 : ℝ≥0∞)*∫⁻ z in Icc (0 : ℝ) 1, ∫⁻ y : ℝ,
        if 0 ≤ ⟪u,v⟫*z+Real.sqrt (1-⟪u,v⟫^2)*y then
          ENNReal.ofReal (2*Real.sqrt
            (lensSectionSquare ⟪u,v⟫ (Real.sqrt (1-⟪u,v⟫^2)) z y)) else 0 := by
  obtain ⟨e,he1,he2⟩ := exists_pair_axis_isometry u v hu hv ⟪u,v⟫
    (by linarith) (by linarith) rfl
  have h := unitLens_solidAngle_isometry e (EuclideanSpace.single 0 1)
    (!₂[⟪u,v⟫,Real.sqrt (1-⟪u,v⟫^2),0]) (Real.sqrt (2/3))
  rw [he1,he2,paper_lens_solidAngle_integral] at h
  exact h

theorem actual_tangent_lens_zero (u v : Pt) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hb : ⟪u,v⟫ = 1/3) : solidAngle (unitLens u v (Real.sqrt (2/3))) = 0 := by
  have hg : 0 < Real.sqrt (2/3) := Real.sqrt_pos.mpr (by norm_num)
  have hg2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2/3)
  have hn := norm_add_sq_real u v
  rw [hu,hv,hb] at hn
  have he : ‖u+v‖ = 2*Real.sqrt (2/3) := by nlinarith [norm_nonneg (u+v)]
  have hp : 0 < ‖u+v‖ := by rw [he]; positivity
  have hsub : unitLens u v (Real.sqrt (2/3)) ⊆ unitCap (rayPoint (u+v)) 1 := by
    intro w hw
    obtain ⟨hwu,hwv⟩ := hw
    change Real.sqrt (2/3) ≤ ⟪(w : Pt),u⟫ at hwu
    change Real.sqrt (2/3) ≤ ⟪(w : Pt),v⟫ at hwv
    change (1 : ℝ) ≤ ⟪(w : Pt),rayPoint (u+v)⟫
    rw [rayPoint_inner,le_div_iff₀ hp,inner_add_right,he]
    linarith
  have hm := measure_mono (μ := solidAngle) hsub
  have hray : ‖rayPoint (u+v)‖ = 1 := by
    rw [rayPoint,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hp,inv_mul_cancel₀ hp.ne']
  rw [unitCap_solidAngle _ hray 1 (by norm_num) (by norm_num)] at hm
  simpa using hm

#print axioms actual_pair_lens_integral
#print axioms actual_tangent_lens_zero
end Erdos1084.Chain3D.PaperB
