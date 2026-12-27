import Chain3D.PaperBNativeVolume
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.Prod

theorem paperB_det_mulLeft_compat (a : ℝ) :
    LinearMap.det (LinearMap.mulLeft ℝ a) = a := by
  have he : LinearMap.mulLeft ℝ a = a • (1 : ℝ →ₗ[ℝ] ℝ) := by
    ext
    rfl
  rw [he,LinearMap.det_smul]
  simp

namespace Erdos1084.Chain3D.PaperB

open MeasureTheory Classical
local notation "!₂[" a "," b "," c "]" =>
  (Equiv.symm (WithLp.equiv 2 (Fin 3 → ℝ)) ![a,b,c])

local instance : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
  rw [Measure.volume_eq_prod]
  infer_instance

local instance : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ × ℝ)) := by
  rw [Measure.volume_eq_prod]
  infer_instance

noncomputable def triplePoint (q : ℝ × ℝ × ℝ) : Pt := !₂[q.1,q.2.1,q.2.2]

noncomputable def coordinateEquiv : Pt ≃ᵐ (ℝ × ℝ × ℝ) where
  toFun p := (p 0,p 1,p 2)
  invFun := triplePoint
  left_inv p := by ext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a,b,c⟩; rfl
  measurable_toFun := by change Measurable (fun p : Pt => (p 0,p 1,p 2)); fun_prop
  measurable_invFun := by
    change Measurable ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ∘
      (fun q : ℝ × ℝ × ℝ => ![q.1,q.2.1,q.2.2]))
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp
    apply measurable_pi_lambda
    intro i
    fin_cases i
    · change Measurable (fun q : ℝ × ℝ × ℝ => q.1)
      exact measurable_fst
    · change Measurable (fun q : ℝ × ℝ × ℝ => q.2.1)
      exact measurable_fst.comp measurable_snd
    · change Measurable (fun q : ℝ × ℝ × ℝ => q.2.2)
      exact measurable_snd.comp measurable_snd

theorem coordinateEquiv_volume_preserving : MeasurePreserving coordinateEquiv := by
  have hf := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have hg := (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)
  convert hg.comp (hf.comp (PiLp.volume_preserving_ofLp (Fin 3))) using 1
  funext p
  simp [coordinateEquiv]
  exact ⟨rfl, rfl⟩

theorem triplePoint_volume_image (s : Set (ℝ × ℝ × ℝ)) :
    volume (triplePoint '' s) = volume s := by
  have he : triplePoint '' s = coordinateEquiv ⁻¹' s := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      simpa only [Set.mem_preimage,show coordinateEquiv (triplePoint q) = q from
        coordinateEquiv.apply_symm_apply q] using hq
    · intro hp
      exact ⟨coordinateEquiv p,hp,coordinateEquiv.symm_apply_apply p⟩
  rw [he]
  exact coordinateEquiv_volume_preserving.measure_preimage_equiv s

noncomputable def coordinateScale (a b c : ℝ) :
    (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ) :=
  (LinearMap.mulLeft ℝ a).prodMap
    ((LinearMap.mulLeft ℝ b).prodMap (LinearMap.mulLeft ℝ c))

theorem coordinateScale_det (a b c : ℝ) :
    LinearMap.det (coordinateScale a b c) = a*(b*c) := by
  simp [coordinateScale,LinearMap.det_prodMap,paperB_det_mulLeft_compat]

theorem hcpPoint_volume_image (s : Set (ℝ × ℝ × ℝ)) :
    volume ((fun q : ℝ × ℝ × ℝ => hcpPoint q.1 q.2.1 q.2.2) '' s) =
      ENNReal.ofReal (3*Real.sqrt 2) * volume s := by
  have he : (fun q : ℝ × ℝ × ℝ => hcpPoint q.1 q.2.1 q.2.2) =
      triplePoint ∘ coordinateScale 1 (Real.sqrt 3) (Real.sqrt 6) := by
    funext q
    ext i
    fin_cases i <;> simp [hcpPoint,triplePoint,coordinateScale,mul_comm]
  rw [he,Set.image_comp,triplePoint_volume_image,
    Measure.addHaar_image_linearMap,coordinateScale_det]
  have h3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have h6 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hprod : Real.sqrt 3*Real.sqrt 6 = 3*Real.sqrt 2 := by
    have hp : (Real.sqrt 3*Real.sqrt 6)^2 = 18 := by rw [mul_pow,h3,h6]; norm_num
    have hn : 0 ≤ Real.sqrt 3*Real.sqrt 6 := by positivity
    nlinarith [Real.sqrt_nonneg 2]
  rw [one_mul,hprod,abs_of_nonneg (by positivity)]

theorem hcpShell_cell_volume :
    volume (shellCell hcpShell) = ENNReal.ofReal (4*Real.sqrt 2) := by
  have he : shellCell hcpShell =
      (fun q : ℝ × ℝ × ℝ => hcpPoint q.1 q.2.1 q.2.2) '' hcpCoordinateRegion := by
    ext p
    constructor
    · intro hp
      refine ⟨(p 0,p 1/Real.sqrt 3,p 2/Real.sqrt 6),?_,hcpPoint_coordinates p⟩
      apply (hcpShell_cell_iff _ _ _).mp
      simpa only [hcpPoint_coordinates] using hp
    · rintro ⟨⟨a,b,c⟩,hq,rfl⟩
      exact (hcpShell_cell_iff a b c).mpr hq
  rw [he,hcpPoint_volume_image,hcp_coordinate_volume,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem fccPoint_volume_image (s : Set (ℝ × ℝ × ℝ)) :
    volume ((fun q : ℝ × ℝ × ℝ => Real.sqrt 2 • triplePoint q) '' s) =
      ENNReal.ofReal (2*Real.sqrt 2) * volume s := by
  have he : (fun q : ℝ × ℝ × ℝ => Real.sqrt 2 • triplePoint q) =
      triplePoint ∘ coordinateScale (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) := by
    funext q; ext i; fin_cases i <;> rfl
  rw [he,Set.image_comp,triplePoint_volume_image,
    Measure.addHaar_image_linearMap,coordinateScale_det]
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hp : Real.sqrt 2*(Real.sqrt 2*Real.sqrt 2) = 2*Real.sqrt 2 := by rw [← pow_two,h2]; ring
  rw [hp,abs_of_nonneg (by positivity)]

theorem fccPoint_mem_cell_iff (q : ℝ × ℝ × ℝ) :
    Real.sqrt 2 • triplePoint q ∈ shellCell fccShell ↔ q ∈ fccCoordinateRegion := by
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [fccShell_cell_eq]
  have hpair (a b : ℝ) : |Real.sqrt 2*a|+|Real.sqrt 2*b| ≤ Real.sqrt 2 ↔ |a|+|b| ≤ 1 := by
    rw [abs_mul,abs_mul,abs_of_pos hpos,← mul_add]
    conv_lhs => rhs; rw [← mul_one (Real.sqrt 2)]
    exact mul_le_mul_iff_of_pos_left hpos
  change (|Real.sqrt 2*q.1|+|Real.sqrt 2*q.2.1| ≤ Real.sqrt 2 ∧
    |Real.sqrt 2*q.1|+|Real.sqrt 2*q.2.2| ≤ Real.sqrt 2 ∧
    |Real.sqrt 2*q.2.1|+|Real.sqrt 2*q.2.2| ≤ Real.sqrt 2) ↔ _
  simp only [hpair]
  rfl

theorem fccShell_cell_volume :
    volume (shellCell fccShell) = ENNReal.ofReal (4*Real.sqrt 2) := by
  have hpos : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have he : shellCell fccShell =
      (fun q : ℝ × ℝ × ℝ => Real.sqrt 2 • triplePoint q) '' fccCoordinateRegion := by
    ext p
    constructor
    · intro hp
      let q : ℝ × ℝ × ℝ := (p 0/Real.sqrt 2,p 1/Real.sqrt 2,p 2/Real.sqrt 2)
      have heq : Real.sqrt 2 • triplePoint q = p := by
        ext i
        fin_cases i <;> simp [q,triplePoint] <;> field_simp
      exact ⟨q,(fccPoint_mem_cell_iff q).mp (heq ▸ hp),heq⟩
    · rintro ⟨q,hq,rfl⟩
      exact (fccPoint_mem_cell_iff q).mpr hq
  rw [he,fccPoint_volume_image,fcc_coordinate_volume,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem shellCell_isometry_volume (S : Finset Pt) (e : Pt ≃ₗᵢ[ℝ] Pt) :
    volume (shellCell (S.image e)) = volume (shellCell S) := by
  have he : shellCell (S.image e) = e.symm ⁻¹' shellCell S := by
    ext p
    simpa only [Set.mem_preimage,e.apply_symm_apply] using
      (shellCell_isometry_iff S e (e.symm p))
  rw [he]
  exact e.symm.measurePreserving.measure_preimage_emb e.symm.toHomeomorph.measurableEmbedding _

theorem nativeShell_cell_volume (S : Finset Pt) (hS : NativeShell S) :
    volume (shellCell S) = ENNReal.ofReal (4*Real.sqrt 2) := by
  obtain ⟨e,he|he⟩ := hS <;> rw [he,shellCell_isometry_volume]
  · exact fccShell_cell_volume
  · exact hcpShell_cell_volume

#print axioms hcpShell_cell_volume
#print axioms fccShell_cell_volume
#print axioms nativeShell_cell_volume
end Erdos1084.Chain3D.PaperB
