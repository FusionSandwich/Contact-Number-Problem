import PaperBCompletion.ActualDartRegionInjectiveFaceSupport
import PaperBCompletion.ActualDartRegionInjectiveInitialProper

/-! The eight actual initial octants meet in their literal common vertices,
edges, or zero cone. No common-face premise is supplied for the base mesh. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

theorem injectiveInitialVertex_eq_iff (τ υ : Fin 3→Bool) (i j : Fin 3) :
    injectiveInitialVertex τ i=injectiveInitialVertex υ j ↔ i=j ∧ τ i=υ j := by
  constructor
  · intro h
    have H := congrArg (fun p : Pt=>p i) h
    have hsign : injectiveInitialSign τ i≠0 := by
      cases hi : τ i <;> simp [injectiveInitialSign,hi]
    have hij : i=j := by
      by_contra hne
      have H0 : injectiveInitialSign τ i=0 := by
        simpa [injectiveInitialVertex,PiLp.single_apply,hne,Ne.symm hne] using H
      exact hsign H0
    subst j
    have Hsign : injectiveInitialSign τ i=injectiveInitialSign υ i := by
      simpa [injectiveInitialVertex,PiLp.single_apply] using H
    refine ⟨rfl,?_⟩
    cases ht : τ i <;> cases hu : υ i <;> simp_all [injectiveInitialSign] <;> norm_num at Hsign
  · rintro ⟨rfl,h⟩
    simp only [injectiveInitialVertex,injectiveInitialSign,h]

theorem injectiveInitialVertex_mem_iff (τ υ : Fin 3→Bool) (i : Fin 3) :
    injectiveInitialVertex τ i∈({injectiveInitialVertex υ 0,injectiveInitialVertex υ 1,
      injectiveInitialVertex υ 2}:Set Pt) ↔ τ i=υ i := by
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,injectiveInitialVertex_eq_iff]
  fin_cases i <;> simp

theorem injectiveInitial_opposite_coefficient (τ υ : Fin 3→Bool) (p : Pt) (i : Fin 3)
    (A : ℝ) (hA : 0≤A) (hp : p i=A*injectiveInitialSign τ i)
    (hy : 0≤ injectiveInitialSign υ i*p i) (hne : τ i≠υ i) : A=0 := by
  cases ht : τ i <;> cases hu : υ i <;>
    simp [injectiveInitialSign,ht,hu] at hp hy hne <;> linarith

theorem injectiveInitialOctants_conforming (τ υ : Fin 3→Bool) :
    ConeTrianglesConforming (injectiveInitialVertex τ 0) (injectiveInitialVertex τ 1)
      (injectiveInitialVertex τ 2) (injectiveInitialVertex υ 0) (injectiveInitialVertex υ 1)
      (injectiveInitialVertex υ 2) := by
  classical
  let a := injectiveInitialVertex τ 0
  let b := injectiveInitialVertex τ 1
  let c := injectiveInitialVertex τ 2
  let d := injectiveInitialVertex υ 0
  let e := injectiveInitialVertex υ 1
  let f := injectiveInitialVertex υ 2
  suffices hmain : nonnegativeThreeCone a b c ∩ nonnegativeThreeCone d e f=
      nonnegativeThreeCone (if a∈({d,e,f}:Set Pt) then a else 0)
        (if b∈({d,e,f}:Set Pt) then b else 0) (if c∈({d,e,f}:Set Pt) then c else 0) by
    unfold ConeTrianglesConforming coneCommonFace
    convert hmain
  ext p
  constructor
  · rintro ⟨⟨A,B,C,hA,hB,hC,hp⟩,hy⟩
    have hy' := (injectiveInitialCone_iff υ p).mp hy
    have h0 : p 0=A*injectiveInitialSign τ 0 := by
      rw [hp];simp [a,b,c,injectiveInitialVertex,PiLp.single_apply]
    have h1 : p 1=B*injectiveInitialSign τ 1 := by
      rw [hp];simp [a,b,c,injectiveInitialVertex,PiLp.single_apply]
    have h2 : p 2=C*injectiveInitialSign τ 2 := by
      rw [hp];simp [a,b,c,injectiveInitialVertex,PiLp.single_apply]
    have hAa : A • a=A • (if a∈({d,e,f}:Set Pt) then a else 0) := by
      split_ifs with hm
      · rfl
      · have hne : τ 0≠υ 0 := fun he=>hm ((injectiveInitialVertex_mem_iff τ υ 0).mpr he)
        have hzero := injectiveInitial_opposite_coefficient τ υ p 0 A hA h0 (hy' 0) hne
        simp [hzero]
    have hBb : B • b=B • (if b∈({d,e,f}:Set Pt) then b else 0) := by
      split_ifs with hm
      · rfl
      · have hne : τ 1≠υ 1 := fun he=>hm ((injectiveInitialVertex_mem_iff τ υ 1).mpr he)
        have hzero := injectiveInitial_opposite_coefficient τ υ p 1 B hB h1 (hy' 1) hne
        simp [hzero]
    have hCc : C • c=C • (if c∈({d,e,f}:Set Pt) then c else 0) := by
      split_ifs with hm
      · rfl
      · have hne : τ 2≠υ 2 := fun he=>hm ((injectiveInitialVertex_mem_iff τ υ 2).mpr he)
        have hzero := injectiveInitial_opposite_coefficient τ υ p 2 C hC h2 (hy' 2) hne
        simp [hzero]
    exact ⟨A,B,C,hA,hB,hC,by rw [←hAa,←hBb,←hCc];exact hp⟩
  · rintro ⟨A,B,C,hA,hB,hC,hp⟩
    have hmem (q : Pt) : (if q∈({d,e,f}:Set Pt) then q else 0)∈nonnegativeThreeCone d e f := by
      split_ifs with hm
      · exact faceSupport_generator_mem d e f q (Or.inr hm)
      · exact nonnegativeThreeCone_zero d e f
    have ha' : (if a∈({d,e,f}:Set Pt) then a else 0)∈nonnegativeThreeCone a b c := by
      split_ifs <;> apply faceSupport_generator_mem <;> simp
    have hb' : (if b∈({d,e,f}:Set Pt) then b else 0)∈nonnegativeThreeCone a b c := by
      split_ifs <;> apply faceSupport_generator_mem <;> simp
    have hc' : (if c∈({d,e,f}:Set Pt) then c else 0)∈nonnegativeThreeCone a b c := by
      split_ifs <;> apply faceSupport_generator_mem <;> simp
    rw [hp]
    exact ⟨faceSupport_cone_combination a b c _ _ _ ha' hb' hc' A B C hA hB hC,
      faceSupport_cone_combination d e f _ _ _ (hmem a) (hmem b) (hmem c) A B C hA hB hC⟩

#print axioms injectiveInitialVertex_eq_iff
#print axioms injectiveInitialOctants_conforming
end
end Erdos1084.PaperBCompletion
