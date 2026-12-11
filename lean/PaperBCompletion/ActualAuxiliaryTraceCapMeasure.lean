import PaperBCompletion.ActualAuxiliaryTraceCapCone
import Chain3D.PaperBCapIntegration

/-! Reflection bisects the TRUE cap measure, with its closed seam null. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped RealInnerProductSpace
noncomputable section

def auxiliaryCapHalfPos (a n : Pt) (c : ℝ) : Set UnitDirections := unitCap a c∩{p|0≤⟪(p:Pt),n⟫}
def auxiliaryCapHalfNeg (a n : Pt) (c : ℝ) : Set UnitDirections := unitCap a c∩{p|⟪(p:Pt),n⟫≤0}

theorem auxiliaryCapHalfPos_measurable (a n : Pt) (c : ℝ) : MeasurableSet (auxiliaryCapHalfPos a n c) :=
  (unitCap_isClosed a c).measurableSet.inter
    (isClosed_le continuous_const (continuous_subtype_val.inner continuous_const)).measurableSet
theorem auxiliaryCapHalfNeg_measurable (a n : Pt) (c : ℝ) : MeasurableSet (auxiliaryCapHalfNeg a n c) :=
  (unitCap_isClosed a c).measurableSet.inter
    (isClosed_le (continuous_subtype_val.inner continuous_const) continuous_const).measurableSet

theorem auxiliaryCapHalf_union (a n : Pt) (c : ℝ) :
    auxiliaryCapHalfPos a n c∪auxiliaryCapHalfNeg a n c=unitCap a c := by
  ext p
  constructor
  · exact fun H=>H.elim (fun H=>H.1) (fun H=>H.1)
  · intro hp
    rcases le_total 0 ⟪(p:Pt),n⟫ with H|H
    · exact Or.inl ⟨hp,H⟩
    · exact Or.inr ⟨hp,H⟩

theorem auxiliaryCapHalf_seam_null (a n : Pt) (c : ℝ) (hn : n≠0) :
    solidAngle (auxiliaryCapHalfPos a n c∩auxiliaryCapHalfNeg a n c)=0 := by
  apply measure_mono_null (t:=triangleEquator n) _ (solidAngle_equator_zero n hn)
  intro p hp
  change ⟪(p:Pt),n⟫=0
  exact le_antisymm hp.2.2 hp.1.2

theorem auxiliaryCapHalf_reflection (a n : Pt) (c : ℝ) (hna : ⟪n,a⟫=0) :
    triangleSphereMap (lensPlaneReflection n) ⁻¹' auxiliaryCapHalfNeg a n c=auxiliaryCapHalfPos a n c := by
  ext p
  change (c≤⟪lensPlaneReflection n (p:Pt),a⟫ ∧ ⟪lensPlaneReflection n (p:Pt),n⟫≤0) ↔
    (c≤⟪(p:Pt),a⟫ ∧ 0≤⟪(p:Pt),n⟫)
  rw [lensPlaneReflection_fixed_inner n a _ hna,lensPlaneReflection_normal_inner]
  simp only [neg_nonpos]

theorem auxiliaryCapHalf_real_area (a n : Pt) (ha : ‖a‖=1) (hn : n≠0)
    (hna : ⟪n,a⟫=0) (c : ℝ) (hc0 : 0<c) (hc1 : c≤1) :
    solidAngle.real (auxiliaryCapHalfPos a n c)=(1-c)*Real.pi ∧
      solidAngle.real (auxiliaryCapHalfNeg a n c)=(1-c)*Real.pi := by
  have heq := solidAngle_isometry_preimage (lensPlaneReflection n) (auxiliaryCapHalfNeg a n c)
    (auxiliaryCapHalfNeg_measurable a n c)
  rw [auxiliaryCapHalf_reflection a n c hna] at heq
  have heqR := congrArg ENNReal.toReal heq
  have H := measure_union_add_inter (μ:=solidAngle) (auxiliaryCapHalfPos a n c)
    (auxiliaryCapHalfNeg_measurable a n c)
  rw [auxiliaryCapHalf_union,auxiliaryCapHalf_seam_null a n c hn,add_zero] at H
  have HR := congrArg ENNReal.toReal H
  rw [ENNReal.toReal_add (measure_ne_top solidAngle _) (measure_ne_top solidAngle _)] at HR
  change solidAngle.real (unitCap a c)=solidAngle.real (auxiliaryCapHalfPos a n c)+
    solidAngle.real (auxiliaryCapHalfNeg a n c) at HR
  change solidAngle.real (auxiliaryCapHalfPos a n c)=solidAngle.real (auxiliaryCapHalfNeg a n c) at heqR
  rw [unitCap_real_area a ha c hc0 hc1] at HR
  constructor <;> linarith only [HR,heqR]

theorem auxiliaryCapStrictPos_diff (a n : Pt) (c : ℝ) :
    auxiliaryCapHalfPos a n c\triangleEquator n=auxiliaryCapStrictPos a n c := by
  ext p
  change ((c≤⟪(p:Pt),a⟫ ∧ 0≤⟪(p:Pt),n⟫) ∧ ¬⟪(p:Pt),n⟫=0) ↔
    (c≤⟪(p:Pt),a⟫ ∧ 0<⟪(p:Pt),n⟫)
  constructor
  · rintro ⟨⟨hc,hn⟩,hne⟩;exact ⟨hc,lt_of_le_of_ne hn (Ne.symm hne)⟩
  · rintro ⟨hc,hn⟩;exact ⟨⟨hc,hn.le⟩,hn.ne'⟩

theorem auxiliaryCapStrictNeg_diff (a n : Pt) (c : ℝ) :
    auxiliaryCapHalfNeg a n c\triangleEquator n=auxiliaryCapStrictNeg a n c := by
  ext p
  change ((c≤⟪(p:Pt),a⟫ ∧ ⟪(p:Pt),n⟫≤0) ∧ ¬⟪(p:Pt),n⟫=0) ↔
    (c≤⟪(p:Pt),a⟫ ∧ ⟪(p:Pt),n⟫<0)
  constructor
  · rintro ⟨⟨hc,hn⟩,hne⟩;exact ⟨hc,lt_of_le_of_ne hn hne⟩
  · rintro ⟨hc,hn⟩;exact ⟨⟨hc,hn.le⟩,hn.ne⟩

theorem auxiliaryCapStrict_real_area (a n : Pt) (ha : ‖a‖=1) (hn : n≠0)
    (hna : ⟪n,a⟫=0) (c : ℝ) (hc0 : 0<c) (hc1 : c≤1) :
    solidAngle.real (auxiliaryCapStrictPos a n c)=(1-c)*Real.pi ∧
      solidAngle.real (auxiliaryCapStrictNeg a n c)=(1-c)*Real.pi := by
  have H := auxiliaryCapHalf_real_area a n ha hn hna c hc0 hc1
  have hPos : solidAngle (auxiliaryCapStrictPos a n c)=solidAngle (auxiliaryCapHalfPos a n c) := by
    rw [←auxiliaryCapStrictPos_diff,measure_diff_null (solidAngle_equator_zero n hn)]
  have hNeg : solidAngle (auxiliaryCapStrictNeg a n c)=solidAngle (auxiliaryCapHalfNeg a n c) := by
    rw [←auxiliaryCapStrictNeg_diff,measure_diff_null (solidAngle_equator_zero n hn)]
  exact ⟨(congrArg ENNReal.toReal hPos).trans H.1,(congrArg ENNReal.toReal hNeg).trans H.2⟩

#print axioms auxiliaryCapHalf_union
#print axioms auxiliaryCapHalf_seam_null
#print axioms auxiliaryCapHalf_reflection
#print axioms auxiliaryCapHalf_real_area
#print axioms auxiliaryCapStrict_real_area
end
end Erdos1084.PaperBCompletion
