import PaperBUniform.PhysicalLensRegions
import PaperBCompletion.ActualSmallCapCornerBank

/-! Contract a physical cap point towards its own ray while preserving
the azimuth. The terminal point lies in the same measured sector at
radius R. If the path met an incident edge, the terminal point would
still lie on that edge, which the older sector placement excludes. -/
namespace Erdos1084.PaperBUniform

open Set MeasureTheory Classical Chain3D Chain3D.PaperB PaperBCompletion
open scoped BigOperators RealInnerProductSpace

noncomputable section

local notation "c₀" => (100000/158731:ℝ)

private theorem ray_add_endpoint_mem_short_arc {a b x u : Pt}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : (1/3:ℝ) ≤ ⟪a,b⟫)
    (hx : 0 < ‖x‖) (hs : rayPoint x ∈ minorArc a b)
    (hEnd : u = a ∨ u = b) {t : ℝ} (ht : 0 ≤ t) :
    rayPoint (x+t • u) ∈ minorArc a b := by
  obtain ⟨A,B,hA,hB,hAB,hArc⟩ := hs
  let Y := A • a+B • b
  have hY : 0 < ‖Y‖ := by
    have H := short_arc_norm_lower a b ha hb hab A B hA hB hAB
    unfold Y
    linarith only [H,hAB]
  let k := ‖x‖/‖Y‖
  have hk : 0 < k := div_pos hx hY
  have hX : x = k • Y := by
    have H := congrArg (fun p : Pt => ‖x‖ • p) hArc
    change ‖x‖ • rayPoint x = ‖x‖ • rayPoint Y at H
    rw [rayPoint_reconstruct x hx,rayPoint,smul_smul] at H
    simpa only [k,div_eq_mul_inv] using H
  have htAB := mul_pos hk hAB
  rcases hEnd with rfl | rfl
  · refine ⟨k*A+t,k*B,add_nonneg (mul_nonneg hk.le hA) ht,mul_nonneg hk.le hB,?_,?_⟩
    · nlinarith only [htAB,ht]
    · congr 1
      rw [hX]
      unfold Y
      module
  · refine ⟨k*A,k*B+t,mul_nonneg hk.le hA,add_nonneg (mul_nonneg hk.le hB) ht,?_,?_⟩
    · nlinarith only [htAB,ht]
    · congr 1
      rw [hX]
      unfold Y
      module

theorem actual_physical_cap_sector_subset_region_cap {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (i : DartAngleIndex u) :
    actualSmallCapSector u c₀ i ⊆
      (actualCyclicSectorRegion hX u i).val ∩ unitCap (contactStarRay u) c₀ := by
  intro p hp
  let U := contactStarRay u
  let F := actualCyclicSectorRegion hX u i
  have hu : ‖U‖ = 1 := contactStarRay_norm u
  have hP := (regionCapFramed_mem_iff U hu c₀ (regionCyclicAzimuth u i) p).mp hp.1
  let J := Icc (0:ℝ) 2
  let W (t : J) := (p:Pt)+(t:ℝ) • U
  have hInner (t : J) : ⟪W t,U⟫ = ⟪(p:Pt),U⟫+(t:ℝ) := by
    unfold W
    rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hu,one_pow,mul_one]
  have hN (t : J) : 0 < ‖W t‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have H := hInner t
    rw [hz,inner_zero_left] at H
    linarith only [H,hP.1,t.property.1]
  have hNorm (t : J) : ‖W t‖ ≤ 1+(t:ℝ) := by
    have H := norm_add_le (p:Pt) ((t:ℝ) • U)
    rw [direction_norm,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1,hu,mul_one] at H
    exact H
  let f (t : J) : UnitDirections :=
    ⟨rayPoint (W t),by
      simpa only [Metric.mem_sphere,dist_zero_right] using PaperBCompletion.rayPoint_norm_one _ (hN t)⟩
  have hCap (t : J) : c₀ ≤ ⟪(f t:Pt),U⟫ := by
    change c₀ ≤ ⟪rayPoint (W t),U⟫
    rw [real_inner_comm U (rayPoint (W t)),rayPoint_inner,real_inner_comm (W t) U]
    apply (le_div_iff₀ (hN t)).mpr
    have h := mul_le_mul_of_nonneg_left (hNorm t) (show (0:ℝ) ≤ c₀ by norm_num)
    linarith only [h,hInner t,hP.1,t.property.1]
  have hComplex (t : J) : orientedTangentComplex U (f t:Pt) =
      (((‖W t‖⁻¹:ℝ):ℂ))*orientedTangentComplex U (p:Pt) := by
    change orientedTangentComplex U (‖W t‖⁻¹ • ((p:Pt)+(t:ℝ) • U)) = _
    rw [rightTransportTangentComplex_smul,rightTransportTangentComplex_add,
      rightTransportTangentComplex_smul,rightTransportTangentComplex_axis U hu,mul_zero,add_zero]
  have hPC : orientedTangentComplex U (p:Pt) ≠ 0 := by
    intro h
    exact hp.2 ⟨congrArg Complex.re h,congrArg Complex.im h⟩
  have hNZ (t : J) : orientedTangentComplex U (f t:Pt) ≠ 0 := by
    rw [hComplex]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero (hN t).ne')) hPC
  let last : J := ⟨2,by norm_num [J]⟩
  have hLast : f last ∈ actualSmallCapSector u (Real.sqrt (2/3)) i := by
    have hHeight : (5/6:ℝ) ≤ ⟪(f last:Pt),U⟫ := by
      change (5/6:ℝ) ≤ ⟪rayPoint (W last),U⟫
      rw [real_inner_comm U (rayPoint (W last)),rayPoint_inner,real_inner_comm (W last) U]
      apply (le_div_iff₀ (hN last)).mpr
      have H := hNorm last
      have H' := hInner last
      change ‖W last‖ ≤ 1+2 at H
      change ⟪W last,U⟫ = ⟪(p:Pt),U⟫+2 at H'
      linarith only [H,H',hP.1]
    have hG : Real.sqrt (2/3:ℝ) ≤ 5/6 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    refine ⟨(regionCapFramed_mem_iff U hu _ _ (f last)).mpr ⟨hG.trans hHeight,?_⟩,?_⟩
    · rw [hComplex,Complex.arg_real_mul _ (inv_pos.mpr (hN last))]
      exact hP.2
    · rintro ⟨hRe,hIm⟩
      exact hNZ last (Complex.ext hRe hIm)
  have hLF := (actualSmallCapSector_subset_region_cap hX u _ le_rfl i hLast).1
  have hLastComp : f last ∈ actualComplement X o := by
    obtain ⟨q,_,hEq⟩ := F.property
    change f last ∈ F.val at hLF
    rw [hEq] at hLF
    exact actualComplementaryRegion_subset X o q hLF
  have hPath : Set.range f ⊆ actualComplement X o := by
    rintro z ⟨t,rfl⟩ ht
    rcases ht with hv | he
    · obtain ⟨w,hw⟩ := hv
      have hw' : contactStarRay w = (f t:Pt) := congrArg Subtype.val hw
      by_cases heq : w = u
      · exact hNZ t (by rw [←hw',heq]; exact rightTransportTangentComplex_axis U hu)
      · have H := hCap t
        rw [←hw'] at H
        linarith only [H,contactStarRay_inner_le_half hX w u heq]
    · obtain ⟨e,hArc⟩ := Set.mem_iUnion.mp he
      by_cases hEnds : u = e.fst ∨ u = e.snd
      · have H := ray_add_endpoint_mem_short_arc (contactStarRay_norm e.fst)
          (contactStarRay_norm e.snd) e.adj.2.le (hN t) hArc
          (hEnds.imp (congrArg (fun a : ContactStarVertex X o => contactStarRay a))
            (congrArg (fun a : ContactStarVertex X o => contactStarRay a)))
          (sub_nonneg.mpr t.property.2)
        have heq : W last = W t+(2-(t:ℝ)) • U := by
          change (p:Pt)+(2:ℝ) • U = (p:Pt)+(t:ℝ) • U+(2-(t:ℝ)) • U
          module
        exact hLastComp (Or.inr (Set.mem_iUnion.mpr ⟨e,by
          change rayPoint (W last) ∈ contactShortArc e.fst e.snd
          rwa [heq]⟩))
      · push_neg at hEnds
        exact physical_cap_excludes_nonincident_arc hX u e hEnds.1 hEnds.2 (f t) hArc (hCap t)
  have hContW : Continuous W := continuous_const.add (continuous_subtype_val.smul continuous_const)
  have hCont : Continuous f :=
    ((hContW.norm.inv₀ (fun t => (hN t).ne')).smul hContW).subtype_mk _
  letI : PreconnectedSpace J :=
    isPreconnected_iff_preconnectedSpace.mp (convex_Icc (0:ℝ) 2).isPreconnected
  have hFR : (f last) ∈ Set.range f := Set.mem_range_self last
  have hPR : p ∈ Set.range f := by
    refine ⟨⟨0,by norm_num [J]⟩,Subtype.ext ?_⟩
    change rayPoint ((p:Pt)+(0:ℝ) • U) = (p:Pt)
    simp only [zero_smul,add_zero,rayPoint,direction_norm,inv_one,one_smul]
  have hRegion := (isPreconnected_range hCont).subset_connectedComponentIn hFR hPath hPR
  change p ∈ F.val ∩ unitCap U c₀
  refine ⟨?_,hP.1⟩
  rw [actualComplementaryFace_eq_region F hLF]
  exact hRegion

/-- All actual cyclic corner sectors contribute their physical cap area
to the same region. Sector occurrences at a vertex are disjoint. -/
theorem actual_region_physical_cap_sector_lower {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (F : ActualComplementaryFace X o) :
    (1-c₀)*(∑ i : DartAngleIndex u,(dartCyclicSectorEnd u i-dartAngleIndexValue u i)*
      (if actualCyclicSectorRegion hX u i = F then (1:ℝ) else 0)) ≤
      solidAngle.real (F.val ∩ unitCap (contactStarRay u) c₀) := by
  classical
  let I : Finset (DartAngleIndex u) := Finset.univ.filter (fun i => actualCyclicSectorRegion hX u i = F)
  have hSub : (⋃ i ∈ I, actualSmallCapSector u c₀ i) ⊆ F.val ∩ unitCap (contactStarRay u) c₀ := by
    intro p hp
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
    obtain ⟨hi,hp⟩ := Set.mem_iUnion.mp hi
    have H := actual_physical_cap_sector_subset_region_cap hX u i hp
    rwa [(Finset.mem_filter.mp hi).2] at H
  have hDisj : Set.PairwiseDisjoint (↑I) (actualSmallCapSector u c₀) :=
    fun i _ j _ hij => actualSmallCapSector_pairwiseDisjoint u c₀ hij
  have H := measureReal_biUnion_finset (μ:=solidAngle) (f:=actualSmallCapSector u c₀)
    hDisj (fun i _ => actualSmallCapSector_measurable u c₀ i) (fun i _ => measure_ne_top _ _)
  have h : solidAngle.real (⋃ i ∈ I, actualSmallCapSector u c₀ i) ≤
      solidAngle.real (F.val ∩ unitCap (contactStarRay u) c₀) := measureReal_mono hSub
  rw [H] at h
  simp_rw [actualSmallCapSector_real_area u c₀ (by norm_num) (by norm_num)] at h
  rw [←Finset.mul_sum] at h
  have hBank : (∑ i ∈ I, (dartCyclicSectorEnd u i-dartAngleIndexValue u i)) =
      ∑ i : DartAngleIndex u, (dartCyclicSectorEnd u i-dartAngleIndexValue u i)*
        (if actualCyclicSectorRegion hX u i = F then (1:ℝ) else 0) := by
    unfold I
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : actualCyclicSectorRegion hX u i = F
    · simp only [if_pos hi,mul_one]
    · simp only [if_neg hi,mul_zero]
  rwa [hBank] at h

#print axioms actual_physical_cap_sector_subset_region_cap
#print axioms actual_region_physical_cap_sector_lower

end
end Erdos1084.PaperBUniform
