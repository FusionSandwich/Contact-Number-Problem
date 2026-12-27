import PaperBCompletion.ActualDartRightTransportMidpoint

/-! Exact small-angle phase algebra for the signed common midpoint. -/
namespace Erdos1084.PaperBCompletion
open Set Filter Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped Topology
noncomputable section

theorem rightPhase_cos_sub (θ ε : ℝ) :
    Real.sqrt (1+ε^2)*Real.cos (θ-Real.arctan ε)=Real.cos θ+ε*Real.sin θ := by
  have hs : Real.sqrt (1+ε^2)≠0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [Real.cos_sub,Real.cos_arctan,Real.sin_arctan]
  field_simp [hs]

theorem rightPhase_sin_sub (θ ε : ℝ) :
    Real.sqrt (1+ε^2)*Real.sin (θ-Real.arctan ε)=Real.sin θ-ε*Real.cos θ := by
  have hs : Real.sqrt (1+ε^2)≠0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [Real.sin_sub,Real.cos_arctan,Real.sin_arctan]
  field_simp [hs]

theorem rightPhase_cos_add (θ ε : ℝ) :
    Real.sqrt (1+ε^2)*Real.cos (θ+Real.arctan ε)=Real.cos θ-ε*Real.sin θ := by
  have hs : Real.sqrt (1+ε^2)≠0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [Real.cos_add,Real.cos_arctan,Real.sin_arctan]
  field_simp [hs]

theorem rightPhase_sin_add (θ ε : ℝ) :
    Real.sqrt (1+ε^2)*Real.sin (θ+Real.arctan ε)=Real.sin θ+ε*Real.cos θ := by
  have hs : Real.sqrt (1+ε^2)≠0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [Real.sin_add,Real.cos_arctan,Real.sin_arctan]
  field_simp [hs]

/-- Positive perturbations small enough for BOTH derived actual gap widths.
Uses continuity and monotonicity of the actual arctangent, no supplied phase. -/
theorem rightPhase_exists_small (A B : ℝ) (hA : 0<A) (hB : 0<B) :
    ∃ε : ℝ,0<ε ∧ ε≤(1/4:ℝ) ∧ 0<Real.arctan ε ∧ Real.arctan ε<A ∧ Real.arctan ε<B := by
  have hg : 0<min A B := lt_min hA hB
  have ht : Tendsto Real.arctan (𝓝 (0:ℝ)) (𝓝 (0:ℝ)) := by
    have H : ContinuousAt Real.arctan (0:ℝ) := Real.continuous_arctan.continuousAt
    simpa only [Real.arctan_zero] using H.tendsto
  have he : {x:ℝ|Real.arctan x<min A B}∈𝓝 (0:ℝ) :=
    ht.eventually (gt_mem_nhds hg)
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp he
  let ε : ℝ:=min δ (1/4)/2
  have hε : 0<ε := half_pos (lt_min hδ (by norm_num))
  have hεδ : ε<δ := by dsimp [ε];have H:=min_le_left δ (1/4:ℝ);linarith
  have hε4 : ε≤(1/4:ℝ) := by dsimp [ε];have H:=min_le_right δ (1/4:ℝ);linarith
  have hm : ε∈Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hε]
    exact hεδ
  have hh := hsub hm
  refine ⟨ε,hε,hε4,?_,lt_of_lt_of_le hh (min_le_left A B),lt_of_lt_of_le hh (min_le_right A B)⟩
  have H := Real.arctan_strictMono hε
  rwa [Real.arctan_zero] at H

#print axioms rightPhase_cos_sub
#print axioms rightPhase_sin_add
#print axioms rightPhase_exists_small
end
end Erdos1084.PaperBCompletion
