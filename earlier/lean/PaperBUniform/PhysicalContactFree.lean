import PaperBCompletion.ActualRCapAccounting
import Chain3D.PaperBAssemblyLedger
import Chain3D.PaperBMeasureRealCompat

/-! A cap-height seam has zero solid angle. This allows accounting with
closed caps on any measurable region of the direction sphere. -/
namespace Erdos1084.PaperBUniform

open Set MeasureTheory Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace

noncomputable section

private theorem cap_height_real_zero (u : Pt) (hu : ‖u‖ = 1)
    {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    solidAngle.real {w : UnitDirections | ⟪(w : Pt),u⟫ = c} = 0 := by
  let S : Set UnitDirections := {w | ⟪(w : Pt),u⟫ = c}
  let m := solidAngle.real S
  change m = 0
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  by_contra hn
  have hm' : 0 < m := lt_of_le_of_ne hm (Ne.symm hn)
  let ε := min (m/(4*Real.pi)) ((1-c)/2)
  have hπ : 0 < Real.pi := Real.pi_pos
  have hε : 0 < ε := lt_min (div_pos hm' (by positivity)) (by linarith)
  have hTop : c+ε ≤ 1 := by
    have H : ε ≤ (1-c)/2 := min_le_right _ _
    linarith
  have hSmall : (2*Real.pi)*ε ≤ m/2 := by
    have H : ε ≤ m/(4*Real.pi) := min_le_left _ _
    have H' := (le_div_iff₀ (show 0 < 4*Real.pi by positivity)).mp H
    linarith only [H']
  have hIn : unitCap u (c+ε) ⊆ unitCap u c := fun _ h => (by linarith : c ≤ c+ε).trans h
  have hAnn : S ⊆ unitCap u c \ unitCap u (c+ε) := by
    intro w hw
    change ⟪(w : Pt),u⟫ = c at hw
    refine ⟨hw.ge,?_⟩
    intro H
    change c+ε ≤ ⟪(w : Pt),u⟫ at H
    linarith only [H,hw,hε]
  have hM := measureReal_mono (μ := solidAngle) hAnn
  have H := measureReal_inter_add_sdiff (μ := solidAngle) (s := unitCap u c)
    (t := unitCap u (c+ε)) (unitCap_isClosed u (c+ε)).measurableSet (measure_ne_top _ _)
  rw [Set.inter_eq_right.mpr hIn,unitCap_real_area u hu (c+ε) (by positivity) hTop,
    unitCap_real_area u hu c hc hc1.le] at H
  change m ≤ solidAngle.real (unitCap u c \ unitCap u (c+ε)) at hM
  nlinarith only [hM,H,hSmall,hm']

theorem actual_region_contact_free_le_closed_cap_complement {X : Finset Pt} {o : Pt}
    {n : ℕ} (v : Fin n ≃ ContactStarVertex X o) (U : Set UnitDirections) :
    solidAngle.real (U ∩ contactFreeUnitDirections X o) ≤
      solidAngle.real (U ∩ (⋃ i, unitCap (contactStarRay (v i)) (100000/158731:ℝ))ᶜ) := by
  let d : ℝ := 100000/158731
  let F := (⋃ i, unitCap (contactStarRay (v i)) d)ᶜ
  let seams (i : Fin n) := {w : UnitDirections | ⟪(w : Pt),contactStarRay (v i)⟫ = d}
  have hM : MeasurableSet (⋃ i, seams i) :=
    MeasurableSet.iUnion (fun i =>
      (isClosed_eq (continuous_subtype_val.inner continuous_const)
        continuous_const).measurableSet)
  have hNull : solidAngle (⋃ i, seams i) = 0 := by
    apply measure_iUnion_null
    intro i
    have H := cap_height_real_zero (contactStarRay (v i)) (contactStarRay_norm (v i))
      (c:=d) (by norm_num [d]) (by norm_num [d])
    exact ((ENNReal.toReal_eq_zero_iff _).mp H).resolve_right (measure_ne_top _ _)
  have hSub : U ∩ contactFreeUnitDirections X o ⊆ (U ∩ F) ∪ ⋃ i, seams i := by
    rintro w ⟨hwU,hw⟩
    by_cases h : w ∈ F
    · exact Or.inl ⟨hwU,h⟩
    · have hCap : w ∈ ⋃ i, unitCap (contactStarRay (v i)) d := by simpa [F] using h
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hCap
      have hNeighbor : (v i).val ∈ contactNeighbors X o := by
        rw [←contactStarSites_eq_neighbors]; exact (v i).property
      have H := hw (v i).val hNeighbor
      change (158731/100000:ℝ)*⟪(w : Pt),contactStarRay (v i)⟫ ≤ 1 at H
      have hLower : d ≤ ⟪(w : Pt),contactStarRay (v i)⟫ := hi
      exact Or.inr (Set.mem_iUnion.mpr ⟨i,by
        change ⟪(w : Pt),contactStarRay (v i)⟫ = d
        dsimp only [d] at hLower ⊢
        linarith only [H,hLower]⟩)
  have hU := finite_measure_union_real solidAngle (U ∩ F) (⋃ i, seams i) hM
  have hZ : solidAngle.real (⋃ i, seams i) = 0 := by simp [Measure.real,hNull]
  have hI : 0 ≤ solidAngle.real ((U ∩ F) ∩ ⋃ i, seams i) := ENNReal.toReal_nonneg
  change solidAngle.real (U ∩ contactFreeUnitDirections X o) ≤ solidAngle.real (U ∩ F)
  have hMono := measureReal_mono (μ := solidAngle) hSub
  simp only [Measure.real] at hMono hZ hI ⊢
  linarith only [hMono,hU,hZ,hI]

#print axioms actual_region_contact_free_le_closed_cap_complement

end
end Erdos1084.PaperBUniform
