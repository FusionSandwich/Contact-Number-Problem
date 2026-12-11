import PaperBUniform.IntermediateLensClosedForm
import PaperBCompletion.ActualFaceEnvelopeCosine
import PaperBCompletion.TriangleCalculus

/-! Upper enclosures at the physical radius, using the same Taylor bounds
and square comparisons as the intermediate-radius lens certificates. -/
namespace Erdos1084.PaperBUniform

open Chain3D Chain3D.PaperB PaperBCompletion MeasureTheory Set
open scoped RealInnerProductSpace

noncomputable section

local notation "d₀" => (100000/158731:ℝ)

theorem physical_lens_contact_upper : intermediateLensEndpoint d₀ (1/2) ≤ 0.7551379 := by
  have ha := faceEnvelope_cos_upper_sixteen 0.87129804 (by norm_num)
  have hb := sparse_cos_lower_fourteen 1.08336063 (by norm_num)
  apply intermediate_lens_upper_of_cos_brackets d₀ _ 0.87129804 1.08336063 0.643833876 0.4683617735
  all_goals first
    | norm_num; done
    | linarith only [Real.pi_gt_three]
    | exact ha.trans (by norm_num)
    | exact le_trans (by norm_num) hb

theorem physical_lens_skip_upper : intermediateLensEndpoint d₀ (1/243) ≤ 0.1349337 := by
  have ha := faceEnvelope_cos_upper_sixteen 0.43077315 (by norm_num)
  have hb := sparse_cos_lower_fourteen 0.63022513 (by norm_num)
  apply intermediate_lens_upper_of_cos_brackets d₀ _ 0.43077315 0.63022513 0.908643175 0.807894850
  all_goals first
    | norm_num; done
    | linarith only [Real.pi_gt_three]
    | exact ha.trans (by norm_num)
    | exact le_trans (by norm_num) hb

theorem physical_lens_zero_upper : intermediateLensEndpoint d₀ 0 ≤ 0.1311815 := by
  have ha := faceEnvelope_cos_upper_sixteen 0.42625972 (by norm_num)
  have hb := sparse_cos_lower_fourteen 0.6245499 (by norm_num)
  apply intermediate_lens_upper_of_cos_brackets d₀ _ 0.42625972 0.6245499 0.910518602 0.8112263885
  all_goals first
    | norm_num; done
    | linarith only [Real.pi_gt_three]
    | exact ha.trans (by norm_num)
    | exact le_trans (by norm_num) hb

theorem physical_lens_exact_skip_upper : intermediateLensEndpoint d₀ (-0.149) ≤ 0.0203571 := by
  have ha := faceEnvelope_cos_upper_sixteen 0.2195397 (by norm_num)
  have hb := sparse_cos_lower_fourteen 0.34039933 (by norm_num)
  apply intermediate_lens_upper_of_cos_brackets d₀ _ 0.2195397 0.34039933 0.97599779715 0.9426214178
  all_goals first
    | norm_num; done
    | linarith only [Real.pi_gt_three]
    | exact ha.trans (by norm_num)
    | exact le_trans (by norm_num) hb

theorem physical_lens_pentagon_skip_upper : intermediateLensEndpoint d₀ (-0.15) ≤ 0.0198348 := by
  have ha := faceEnvelope_cos_upper_sixteen 0.21758133 (by norm_num)
  have hb := sparse_cos_lower_fourteen 0.33749805 (by norm_num)
  apply intermediate_lens_upper_of_cos_brackets d₀ _ 0.21758133 0.33749805 0.9764224204 0.9435860818
  all_goals first
    | norm_num; done
    | linarith only [Real.pi_gt_three]
    | exact ha.trans (by norm_num)
    | exact le_trans (by norm_num) hb

private theorem physical_lens_slope_lower {p : ℝ} (hp : p ∈ Icc (1/3:ℝ) (1/2)) :
    1 ≤ 2*param_lensAngularKernel d₀ (Real.arccos p/2)/Real.sqrt (1-p^2) := by
  have hp0 : 0 < p := (by norm_num : (0:ℝ) < 1/3).trans_le hp.1
  have hrad : 0 < 1-p^2 := by
    have hprod := mul_pos (show 0 < 1-p by linarith only [hp.2])
      (show 0 < 1+p by linarith only [hp0])
    nlinarith only [hprod]
  let k := param_lensAngularKernel d₀ (Real.arccos p/2)
  have hk0 : 0 ≤ k := Real.sqrt_nonneg _
  have hk : (1/2:ℝ)^2 ≤ k^2 := by
    change (1/2:ℝ)^2 ≤ (param_lensAngularKernel d₀ (Real.arccos p/2))^2
    rw [lens_kernel_sq_at_half_arccos _ _ ((by norm_num : 2*d₀^2-1 ≤ 1/3).trans hp.1)
      hp.2 (by linarith only [hp0])]
    apply (le_div_iff₀ (show 0 < 1+p by linarith only [hp0])).mpr
    linarith only [hp.1]
  have hkHalf := Real.le_sqrt_of_sq_le hk
  rw [Real.sqrt_sq hk0] at hkHalf
  have hsqrt : Real.sqrt (1-p^2) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith only [sq_nonneg p]⟩
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hrad)).mpr
  change 1*Real.sqrt (1-p^2) ≤ 2*k
  linarith only [hkHalf,hsqrt]

/-- The physical half-lens loses at least half of the dot deficit on
the entire short-edge interval. -/
theorem actual_physical_short_half_lens_loss {u v : Pt}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hp : ⟪u,v⟫ ∈ Icc (1/3:ℝ) (1/2)) :
    solidAngle.real (unitLens u v d₀)/2 ≤
      intermediateLensEndpoint d₀ (1/2)/2 - (1/2-⟪u,v⟫)/2 := by
  have hactive : 2*d₀^2-1 ≤ 1/3 := by norm_num
  let L (p : ℝ) := intermediateLensEndpoint d₀ p - p
  have hC : ContinuousOn L (Icc (1/3:ℝ) (1/2)) :=
    (intermediate_lens_continuousOn d₀ (by norm_num) (by norm_num) hactive).sub continuous_id.continuousOn
  have hD (p : ℝ) (h : p ∈ Icc (1/3:ℝ) (1/2)) :
      HasDerivAt L (2*param_lensAngularKernel d₀ (Real.arccos p/2)/Real.sqrt (1-p^2)-1) p :=
    (intermediate_lens_hasDerivAt d₀ p (by norm_num) (by norm_num) (hactive.trans h.1) h.2).sub
      (hasDerivAt_id p)
  have hmono : MonotoneOn L (Icc (1/3:ℝ) (1/2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hC
    · intro p h
      exact (hD p (interior_subset h)).differentiableAt.differentiableWithinAt
    · intro p h
      have H := interior_subset h
      rw [(hD p H).deriv]
      exact sub_nonneg.mpr (physical_lens_slope_lower H)
  have H := hmono hp (show (1/2:ℝ) ∈ Icc (1/3:ℝ) (1/2) by constructor <;> norm_num) hp.2
  rw [actual_intermediate_lens_eq d₀ (by norm_num) (by norm_num) u v hu hv (hactive.trans hp.1) hp.2]
  dsimp only [L] at H
  linarith only [H]

theorem actual_physical_lens_upper {u v : Pt} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {p bound : ℝ} (hp : 2*d₀^2-1 ≤ p) (hp1 : p ≤ 1/2) (hdot : ⟪u,v⟫ ≤ p)
    (hbound : intermediateLensEndpoint d₀ p ≤ bound) :
    solidAngle.real (unitLens u v d₀) ≤ bound := by
  exact (actual_param_lens_upper d₀ p (by norm_num) (by norm_num) hp hp1 u v hu hv hdot).trans hbound

theorem actual_physical_lens_null_of_flip {u v : Pt} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hdot : ⟪u,v⟫ ≤ -(1/4:ℝ)) : solidAngle.real (unitLens u v d₀) = 0 := by
  rw [Measure.real,intermediate_lens_null_below_threshold u v hu hv d₀ (by norm_num)
    (hdot.trans (by norm_num)),ENNReal.toReal_zero]

private theorem hexagon_area_base_upper :
    (158731/100000:ℝ)^2*(d₀*(4*Real.pi-4*triangleBaseArea) -
      4*Real.pi*(1-d₀)+3*0.7551379) ≤ 10.439406 := by
  have ha := sparse_cos_lower_fourteen 1.23095941 (by norm_num)
  have hcos : (1/3:ℝ) ≤ Real.cos 1.23095941 := le_trans (by norm_num) ha
  have hθ := Real.arccos_le_arccos hcos
  rw [Real.arccos_cos (by norm_num) (by linarith only [Real.pi_gt_three])] at hθ
  unfold triangleBaseArea triangleThreshold
  linarith only [Real.pi_lt_d20,hθ]

theorem hexagon_exposure_room_many (W : ℝ) :
    (158731/100000:ℝ)^2*(d₀*(4*Real.pi-4*triangleBaseArea-W/3) -
        4*Real.pi*(1-d₀)+3*0.7551379+3*0.1349337) ≤
      6*1.91-(158731/300000:ℝ)*W := by
  linarith only [hexagon_area_base_upper]

theorem hexagon_exposure_room_few {W : ℝ} (hW : 0 ≤ W) :
    (158731/100000:ℝ)^2*(d₀*(4*Real.pi-4*triangleBaseArea-W/3) -
        4*Real.pi*(1-d₀)+3*0.7551379+(2*0.0203571+0.1311815)) ≤ 6*1.813 := by
  linarith only [hexagon_area_base_upper,hW]

#print axioms physical_lens_contact_upper
#print axioms physical_lens_skip_upper
#print axioms physical_lens_zero_upper
#print axioms physical_lens_exact_skip_upper
#print axioms physical_lens_pentagon_skip_upper
#print axioms actual_physical_short_half_lens_loss
#print axioms hexagon_exposure_room_many
#print axioms hexagon_exposure_room_few

end
end Erdos1084.PaperBUniform
