import Chain3D.PaperBSolidAngle

/-! Selected exact unit-cap/cone and generic lens/polar-measure proofs from the earlier development.
No physical disk, lens evaluation or contact debit is assumed by this core. -/
namespace Erdos1084.Chain3D.PaperB
open Set MeasureTheory Classical
open scoped ENNReal Pointwise RealInnerProductSpace

def unitCap (u : Pt) (c : ℝ) : Set UnitDirections := {w | c ≤ ⟪(w : Pt),u⟫}

theorem unitCap_isClosed (u : Pt) (c : ℝ) : IsClosed (unitCap u c) :=
  isClosed_le continuous_const (continuous_subtype_val.inner continuous_const)

def unitCone (u : Pt) (c : ℝ) : Set Pt := {p | ‖p‖ ≤ 1 ∧ c*‖p‖ ≤ ⟪p,u⟫}

theorem unitCap_cone (u : Pt) (c : ℝ) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' unitCap u c) =
      unitCone u c \ ({0} ∪ Metric.sphere (0 : Pt) 1) := by
  ext p
  constructor
  · rintro ⟨t,ht,v,⟨w,hw,rfl⟩,rfl⟩
    have hn : ‖(w : Pt)‖ = 1 := by
      simpa only [Metric.mem_sphere,dist_zero_right] using w.property
    have hnorm : ‖t • (w : Pt)‖ = t := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht.1,hn,mul_one]
    refine ⟨⟨by rw [hnorm]; exact ht.2.le,?_⟩,?_⟩
    · change c*‖t • (w : Pt)‖ ≤ ⟪t • (w : Pt),u⟫
      rw [hnorm,real_inner_smul_left]
      change c ≤ ⟪(w : Pt),u⟫ at hw
      calc
        c*t = t*c := mul_comm _ _
        _ ≤ t*⟪(w : Pt),u⟫ := mul_le_mul_of_nonneg_left hw ht.1.le
    · intro hf
      rcases hf with hf|hf
      · have hz : t • (w : Pt) = 0 := Set.mem_singleton_iff.mp hf
        rw [hz,norm_zero] at hnorm
        linarith [ht.1]
      · have hs : ‖t • (w : Pt)‖ = 1 := by
          simpa only [Metric.mem_sphere,dist_zero_right] using hf
        linarith [ht.2]
  · rintro ⟨⟨hn,hi⟩,hp⟩
    have hp0 : p ≠ 0 := by intro h; exact hp (Or.inl (by simp [h]))
    have hpos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
    have hlt : ‖p‖ < 1 := lt_of_le_of_ne hn (by
      intro h
      apply hp
      right
      simpa only [Metric.mem_sphere,dist_zero_right] using h)
    let w : UnitDirections := ⟨‖p‖⁻¹ • p,by
      rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,
        abs_of_pos hpos,inv_mul_cancel₀ hpos.ne']⟩
    have hw : w ∈ unitCap u c := by
      change c ≤ ⟪‖p‖⁻¹ • p,u⟫
      rw [real_inner_smul_left]
      have he : c ≤ ⟪p,u⟫/‖p‖ := (le_div_iff₀ hpos).mpr hi
      simpa only [div_eq_mul_inv,mul_comm] using he
    refine ⟨‖p‖,⟨hpos,hlt⟩,(w : Pt),⟨w,hw,rfl⟩,?_⟩
    change ‖p‖ • (‖p‖⁻¹ • p) = p
    rw [smul_smul,mul_inv_cancel₀ hpos.ne',one_smul]

def unitLens (u v : Pt) (c : ℝ) : Set UnitDirections := unitCap u c ∩ unitCap v c

theorem unitLens_cone (u v : Pt) (c : ℝ) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' unitLens u v c) =
      (unitCone u c ∩ unitCone v c) \ ({0} ∪ Metric.sphere (0 : Pt) 1) := by
  ext p
  constructor
  · rintro ⟨t,ht,q,⟨w,⟨hwu,hwv⟩,rfl⟩,rfl⟩
    have hu : t • (w : Pt) ∈ Ioo (0 : ℝ) 1 • (Subtype.val '' unitCap u c) :=
      ⟨t,ht,w,⟨w,hwu,rfl⟩,rfl⟩
    have hv : t • (w : Pt) ∈ Ioo (0 : ℝ) 1 • (Subtype.val '' unitCap v c) :=
      ⟨t,ht,w,⟨w,hwv,rfl⟩,rfl⟩
    rw [unitCap_cone] at hu hv
    exact ⟨⟨hu.1,hv.1⟩,hu.2⟩
  · rintro ⟨⟨hu,hv⟩,hp⟩
    have hp0 : p ≠ 0 := by intro h; exact hp (Or.inl (by simp [h]))
    have hpos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
    have hlt : ‖p‖ < 1 := lt_of_le_of_ne hu.1 (by
      intro h
      apply hp
      right
      simpa only [Metric.mem_sphere,dist_zero_right] using h)
    let w : UnitDirections := ⟨‖p‖⁻¹ • p,by
      rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,
        abs_of_pos hpos,inv_mul_cancel₀ hpos.ne']⟩
    have hw (a : Pt) (ha : c*‖p‖ ≤ ⟪p,a⟫) : w ∈ unitCap a c := by
      change c ≤ ⟪‖p‖⁻¹ • p,a⟫
      rw [real_inner_smul_left]
      have H : c ≤ ⟪p,a⟫/‖p‖ := (le_div_iff₀ hpos).mpr ha
      simpa only [div_eq_mul_inv,mul_comm] using H
    refine ⟨‖p‖,⟨hpos,hlt⟩,(w : Pt),⟨w,⟨hw u hu.2,hw v hv.2⟩,rfl⟩,?_⟩
    change ‖p‖ • (‖p‖⁻¹ • p) = p
    rw [smul_smul,mul_inv_cancel₀ hpos.ne',one_smul]

theorem unitLens_solidAngle_eq_cone_volume (u v : Pt) (c : ℝ) :
    solidAngle (unitLens u v c) = (3 : ℝ≥0∞)*volume (unitCone u c ∩ unitCone v c) := by
  have hm : MeasurableSet (unitLens u v c) :=
    ((unitCap_isClosed u c).inter (unitCap_isClosed v c)).measurableSet
  rw [solidAngle,(volume : Measure Pt).toSphere_apply'
    hm,
    unitLens_cone,measure_diff_null (measure_union_null (measure_singleton 0)
      (Measure.addHaar_sphere volume (0 : Pt) 1))]
  have hd : Module.finrank ℝ Pt = 3 := by simp [Pt]
  rw [hd]
  norm_num

theorem unitLens_solidAngle_isometry (e : Pt ≃ₗᵢ[ℝ] Pt) (u v : Pt) (c : ℝ) :
    solidAngle (unitLens (e u) (e v) c) = solidAngle (unitLens u v c) := by
  have he : e ⁻¹' (unitCone (e u) c ∩ unitCone (e v) c) = unitCone u c ∩ unitCone v c := by
    ext p
    simp only [Set.mem_preimage,Set.mem_inter_iff,unitCone,Set.mem_setOf_eq,
      e.norm_map,e.inner_map_map]
  have hm := e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding
    (unitCone (e u) c ∩ unitCone (e v) c)
  rw [he] at hm
  rw [unitLens_solidAngle_eq_cone_volume,unitLens_solidAngle_eq_cone_volume,hm]


#print axioms unitCap_cone
#print axioms unitLens_cone
#print axioms unitLens_solidAngle_eq_cone_volume
#print axioms unitLens_solidAngle_isometry
end Erdos1084.Chain3D.PaperB
