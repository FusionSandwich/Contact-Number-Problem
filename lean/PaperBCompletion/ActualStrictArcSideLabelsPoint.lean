import PaperBCompletion.ActualStrictArcSideLabelsShared

/-! Continuous actual strict-arc points and side packages DERIVED from the
qualified exact local cap theorem. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped RealInnerProductSpace
noncomputable section

abbrev StrictArcInterval := Ioo (0:ℝ) 1
def strictArcIcc (t : StrictArcInterval) : ComplementaryArcInterval :=
  ⟨t.val,t.property.1.le,t.property.2.le⟩
def strictArcUnitPoint {X : Finset Pt} {o : Pt} (d : ActualStarDart X o)
    (t : StrictArcInterval) : UnitDirections :=
  complementarySphereArcPoint (contactStarRay d.fst) (contactStarRay d.snd)
    (contactStarRay_norm d.fst) (contactStarRay_norm d.snd) d.adj.2.le (strictArcIcc t)

theorem strictArcUnitPoint_continuous {X : Finset Pt} {o : Pt} (d : ActualStarDart X o) :
    Continuous (strictArcUnitPoint d) := by
  have hI : Continuous strictArcIcc := continuous_subtype_val.subtype_mk _
  apply Continuous.subtype_mk
  exact (complementaryArcPoint_continuous _ _ (contactStarRay_norm _) (contactStarRay_norm _) d.adj.2.le).comp hI

theorem strictArcUnitPoint_mem {X : Finset Pt} {o : Pt} (d : ActualStarDart X o) (t : StrictArcInterval) :
    (strictArcUnitPoint d t:Pt)∈contactShortArc d.fst d.snd :=
  (complementaryArcPoint_range _ _).subset ⟨strictArcIcc t,rfl⟩

theorem strictArcUnitPoint_ne_endpoints {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) (t : StrictArcInterval) :
    (strictArcUnitPoint d t:Pt)≠contactStarRay d.fst ∧
      (strictArcUnitPoint d t:Pt)≠contactStarRay d.snd := by
  have hinj := complementaryArcPoint_injective (contactStarRay d.fst) (contactStarRay d.snd)
    (contactStarRay_norm _) (contactStarRay_norm _) d.adj.2.le (contactStarRay_inner_le_half hX _ _ d.adj.1)
  constructor
  · intro H
    have H' : complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd) (strictArcIcc t)=
        complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd) ⟨0,by norm_num⟩ := by
      rw [complementaryArcPoint_zero _ _ (contactStarRay_norm _)];exact H
    have H'' := congrArg (fun z : ComplementaryArcInterval=>(z:ℝ)) (hinj H')
    exact (ne_of_gt t.property.1) H''
  · intro H
    have H' : complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd) (strictArcIcc t)=
        complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd) ⟨1,by norm_num⟩ := by
      rw [complementaryArcPoint_one _ _ (contactStarRay_norm _)];exact H
    have H'' := congrArg (fun z : ComplementaryArcInterval=>(z:ℝ)) (hinj H')
    exact (ne_of_lt t.property.2) H''

theorem strictArcUnitPoint_normal_zero {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) (t : StrictArcInterval) :
    ⟪complementaryEdgeNormal hX d,(strictArcUnitPoint d t:Pt)⟫=0 :=
  (complementaryEdgeNormal_spec hX d).2 (strictArcUnitPoint_mem d t)

def strictArcHalf : StrictArcInterval := ⟨1/2,by constructor <;> norm_num⟩

theorem strictArcUnitPoint_half {X : Finset Pt} {o : Pt} (d : ActualStarDart X o) :
    (strictArcUnitPoint d strictArcHalf:Pt)=rayPoint (contactStarRay d.fst+contactStarRay d.snd) := by
  change rayPoint ((1-(1/2:ℝ)) • contactStarRay d.fst+(1/2:ℝ) • contactStarRay d.snd)=_
  have H : (1-(1/2:ℝ)) • contactStarRay d.fst+(1/2:ℝ) • contactStarRay d.snd=
      (1/2:ℝ) • (contactStarRay d.fst+contactStarRay d.snd) := by module
  rw [H,rayPoint_pos_smul _ (by norm_num : (0:ℝ)<1/2)]

structure StrictArcSidePackage {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) (t : StrictArcInterval) where
  threshold : ℝ
  positive : ActualComplementaryFace X o
  negative : ActualComplementaryFace X o
  threshold_pos : 0<threshold
  threshold_lt_one : threshold<1
  positive_subset : auxiliaryCapStrictPos (strictArcUnitPoint d t).val
    (complementaryEdgeNormal hX d) threshold⊆positive.val
  negative_subset : auxiliaryCapStrictNeg (strictArcUnitPoint d t).val
    (complementaryEdgeNormal hX d) threshold⊆negative.val

theorem strictArcSidePackage_nonempty {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) (t : StrictArcInterval) : Nonempty (StrictArcSidePackage hX d t) := by
  obtain ⟨hp0,hp1⟩ := strictArcUnitPoint_ne_endpoints hX d t
  obtain ⟨c,Fp,Fn,hc0,hc1,_,hplace,_⟩ := actual_auxiliary_trace_cap_account hX d
    (strictArcUnitPoint d t) (strictArcUnitPoint_mem d t) hp0 hp1
  exact ⟨⟨c,Fp,Fn,hc0,hc1,hplace.1,hplace.2⟩⟩

def actualStrictArcSidePackage {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) (t : StrictArcInterval) : StrictArcSidePackage hX d t :=
  Classical.choice (strictArcSidePackage_nonempty hX d t)

#print axioms strictArcUnitPoint_continuous
#print axioms strictArcUnitPoint_ne_endpoints
#print axioms strictArcUnitPoint_normal_zero
#print axioms strictArcUnitPoint_half
#print axioms strictArcSidePackage_nonempty
end
end Erdos1084.PaperBCompletion
