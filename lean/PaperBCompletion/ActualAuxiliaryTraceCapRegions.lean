import PaperBCompletion.ActualAuxiliaryTraceCapWitness
import PaperBCompletion.ActualAuxiliaryTraceCapMeasure

/-! The two genuine regions of a trace-cleared actual halfcap. Their labels
may coincide for a bridge; both contributions are retained. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 500000

theorem auxiliary_halfcaps_in_genuine_regions {X : Finset Pt} {o : Pt}
    (a : UnitDirections) (n : Pt) (hn : n≠0) (hna : ⟪n,(a:Pt)⟫=0)
    (c0 : ℝ) (hc0 : 0<c0) (hc1 : c0<1)
    (htrace : ∀q : UnitDirections,c0≤⟪(q:Pt),(a:Pt)⟫ →
      (q∈actualSphericalTrace X o ↔ ⟪(q:Pt),n⟫=0)) :
    ∃Fp Fn : ActualComplementaryFace X o,
      auxiliaryCapStrictPos a.val n c0⊆Fp.val ∧ auxiliaryCapStrictNeg a.val n c0⊆Fn.val := by
  have ha : ‖(a:Pt)‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using a.property
  have hfreeP : auxiliaryCapStrictPos a.val n c0⊆actualComplement X o := by
    intro q hq hqt
    have H := (htrace q hq.1).mp hqt
    exact hq.2.ne' H
  have hfreeN : auxiliaryCapStrictNeg a.val n c0⊆actualComplement X o := by
    intro q hq hqt
    have H := (htrace q hq.1).mp hqt
    exact hq.2.ne H
  obtain ⟨p,hp⟩ := auxiliaryCapStrictPos_nonempty a.val n ha hn hna c0 hc0 hc1
  obtain ⟨q,hq⟩ := auxiliaryCapStrictNeg_nonempty a.val n ha hn hna c0 hc0 hc1
  let Fp : ActualComplementaryFace X o := ⟨actualComplementaryRegion X o p,⟨p,hfreeP hp,rfl⟩⟩
  let Fn : ActualComplementaryFace X o := ⟨actualComplementaryRegion X o q,⟨q,hfreeN hq,rfl⟩⟩
  exact ⟨Fp,Fn,(auxiliaryCapStrictPos_preconnected a.val n c0 hc0.le).subset_connectedComponentIn hp hfreeP,
    (auxiliaryCapStrictNeg_preconnected a.val n c0 hc0.le).subset_connectedComponentIn hq hfreeN⟩

private theorem auxiliary_restrict_region {X : Finset Pt} {o : Pt}
    (F R : ActualComplementaryFace X o) (A S E : Set UnitDirections)
    (hcover : A⊆S∪E) (hplace : S⊆R.val) (hE : solidAngle E=0) :
    solidAngle.real (F.val∩A)=if F=R then solidAngle.real A else 0 := by
  by_cases hFR : F=R
  · rw [if_pos hFR]
    subst F
    have hd : solidAngle (A\R.val)=0 := by
      apply measure_mono_null _ hE
      rintro p ⟨hpA,hpR⟩
      rcases hcover hpA with hs|he
      · exact False.elim (hpR (hplace hs))
      · exact he
    have H := measure_inter_add_diff (μ:=solidAngle) A (actualComplementaryFace_isOpen R).measurableSet
    rw [hd,add_zero,Set.inter_comm A R.val] at H
    exact congrArg ENNReal.toReal H
  · rw [if_neg hFR]
    have hz : solidAngle (F.val∩A)=0 := by
      apply measure_mono_null _ hE
      intro p hp
      rcases hcover hp.2 with hs|he
      · exact False.elim (Set.disjoint_left.mp (actualComplementaryFace_pairwiseDisjoint X o hFR)
          hp.1 (hplace hs))
      · exact he
    rw [Measure.real,hz,ENNReal.toReal_zero]

theorem auxiliary_region_cap_account {X : Finset Pt} {o : Pt}
    (a : UnitDirections) (n : Pt) (hn : n≠0) (hna : ⟪n,(a:Pt)⟫=0)
    (c0 : ℝ) (hc0 : 0<c0) (Fp Fn : ActualComplementaryFace X o)
    (hpos : auxiliaryCapStrictPos a.val n c0⊆Fp.val)
    (hneg : auxiliaryCapStrictNeg a.val n c0⊆Fn.val)
    (c : ℝ) (hc : c0≤c) (hc1 : c≤1) (F : ActualComplementaryFace X o) :
    solidAngle.real (F.val∩unitCap a.val c)=(1-c)*Real.pi*
      ((if F=Fp then (1:ℝ) else 0)+(if F=Fn then (1:ℝ) else 0)) := by
  have ha : ‖(a:Pt)‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using a.property
  have hPc : auxiliaryCapStrictPos a.val n c⊆Fp.val := fun q hq=>hpos ⟨hc.trans hq.1,hq.2⟩
  have hNc : auxiliaryCapStrictNeg a.val n c⊆Fn.val := fun q hq=>hneg ⟨hc.trans hq.1,hq.2⟩
  have hCovP : auxiliaryCapHalfPos a.val n c⊆auxiliaryCapStrictPos a.val n c∪triangleEquator n := by
    intro q hq
    by_cases H : 0<⟪(q:Pt),n⟫
    · exact Or.inl ⟨hq.1,H⟩
    · exact Or.inr (le_antisymm (le_of_not_gt H) hq.2)
  have hCovN : auxiliaryCapHalfNeg a.val n c⊆auxiliaryCapStrictNeg a.val n c∪triangleEquator n := by
    intro q hq
    by_cases H : ⟪(q:Pt),n⟫<0
    · exact Or.inl ⟨hq.1,H⟩
    · exact Or.inr (le_antisymm hq.2 (le_of_not_gt H))
  have hP := auxiliary_restrict_region F Fp _ _ _ hCovP hPc (solidAngle_equator_zero n hn)
  have hN := auxiliary_restrict_region F Fn _ _ _ hCovN hNc (solidAngle_equator_zero n hn)
  have hAreas := auxiliaryCapHalf_real_area a.val n ha hn hna c (hc0.trans_le hc) hc1
  rw [hAreas.1] at hP
  rw [hAreas.2] at hN
  have H := measure_union_add_inter (μ:=solidAngle) (F.val∩auxiliaryCapHalfPos a.val n c)
    ((actualComplementaryFace_isOpen F).measurableSet.inter (auxiliaryCapHalfNeg_measurable a.val n c))
  have hU : (F.val∩auxiliaryCapHalfPos a.val n c)∪(F.val∩auxiliaryCapHalfNeg a.val n c)=
      F.val∩unitCap a.val c := by
    rw [←Set.inter_union_distrib_left,auxiliaryCapHalf_union]
  have hI : solidAngle ((F.val∩auxiliaryCapHalfPos a.val n c)∩(F.val∩auxiliaryCapHalfNeg a.val n c))=0 := by
    apply measure_mono_null _ (auxiliaryCapHalf_seam_null a.val n c hn)
    intro q hq;exact ⟨hq.1.2,hq.2.2⟩
  rw [hU,hI,add_zero] at H
  have HR := congrArg ENNReal.toReal H
  rw [ENNReal.toReal_add (measure_ne_top solidAngle _) (measure_ne_top solidAngle _)] at HR
  change solidAngle.real (F.val∩unitCap a.val c)=
    solidAngle.real (F.val∩auxiliaryCapHalfPos a.val n c)+solidAngle.real (F.val∩auxiliaryCapHalfNeg a.val n c) at HR
  rw [HR,hP,hN]
  by_cases hFP : F=Fp
  · by_cases hFN : F=Fn
    · simp only [if_pos hFP,if_pos hFN];ring
    · simp only [if_pos hFP,if_neg hFN];ring
  · by_cases hFN : F=Fn
    · simp only [if_neg hFP,if_pos hFN];ring
    · simp only [if_neg hFP,if_neg hFN];ring

#print axioms auxiliary_halfcaps_in_genuine_regions
#print axioms auxiliary_region_cap_account
end
end Erdos1084.PaperBCompletion
