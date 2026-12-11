import PaperBCompletion.ActualDartRegionInjectiveFaceSupport

/-! Literal faces of an independent three-ray cone are genuinely exposed.
The separating functional is constructed by the independent-ray dual maps;
it is not supplied as a favorable geometric hypothesis. -/
namespace Erdos1084.PaperBCompletion
open Set
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

theorem faceSupport_common_face_exposed (a b c d e f : V)
    (h : LinearIndependent ℝ ![a,b,c]) :
    ∃ M : V →ₗ[ℝ] ℝ,
      (∀p∈nonnegativeThreeCone a b c,0≤M p) ∧
      (∀u∈({a,b,c}:Set V), M u=0 ↔ u∈({d,e,f}:Set V)) ∧
      coneCommonFace a b c d e f=nonnegativeThreeCone a b c ∩ {p | M p=0} := by
  classical
  obtain ⟨A,hA⟩ := faceSupport_coordinate ![a,b,c] h 0
  obtain ⟨B,hB⟩ := faceSupport_coordinate ![a,b,c] h 1
  obtain ⟨C,hC⟩ := faceSupport_coordinate ![a,b,c] h 2
  have hAa : A a=1 := by simpa using hA 0
  have hAb : A b=0 := by simpa using hA 1
  have hAc : A c=0 := by simpa using hA 2
  have hBa : B a=0 := by simpa using hB 0
  have hBb : B b=1 := by simpa using hB 1
  have hBc : B c=0 := by simpa using hB 2
  have hCa : C a=0 := by simpa using hC 0
  have hCb : C b=0 := by simpa using hC 1
  have hCc : C c=1 := by simpa using hC 2
  let M : V →ₗ[ℝ] ℝ := (if a∈({d,e,f}:Set V) then 0 else A)+
    (if b∈({d,e,f}:Set V) then 0 else B)+(if c∈({d,e,f}:Set V) then 0 else C)
  have hMa : M a=if a∈({d,e,f}:Set V) then 0 else 1 := by
    dsimp only [M]
    split_ifs <;> simp_all
  have hMb : M b=if b∈({d,e,f}:Set V) then 0 else 1 := by
    dsimp only [M]
    split_ifs <;> simp_all
  have hMc : M c=if c∈({d,e,f}:Set V) then 0 else 1 := by
    dsimp only [M]
    split_ifs <;> simp_all
  have hMa0 : 0≤M a := by rw [hMa];split_ifs <;> norm_num
  have hMb0 : 0≤M b := by rw [hMb];split_ifs <;> norm_num
  have hMc0 : 0≤M c := by rw [hMc];split_ifs <;> norm_num
  have hnonneg : ∀p∈nonnegativeThreeCone a b c,0≤M p := by
    rintro p ⟨D,E,F,hD,hE,hF,rfl⟩
    simp only [map_add,map_smul,smul_eq_mul]
    exact add_nonneg (add_nonneg (mul_nonneg hD hMa0) (mul_nonneg hE hMb0))
      (mul_nonneg hF hMc0)
  refine ⟨M,hnonneg,?_,?_⟩
  · intro u hu
    rcases hu with hu|hu|hu
    · rw [hu,hMa];by_cases hm : a∈({d,e,f}:Set V) <;> simp [hm]
    · rw [hu,hMb];by_cases hm : b∈({d,e,f}:Set V) <;> simp [hm]
    · rw [hu,hMc];by_cases hm : c∈({d,e,f}:Set V) <;> simp [hm]
  · have hclip := nonnegativeThreeCone_clip_nonpos (-M) a b c
      (by simpa using neg_nonpos.mpr hMa0) (by simpa using neg_nonpos.mpr hMb0)
      (by simpa using neg_nonpos.mpr hMc0)
    have hza : coneClipZeroGenerator (-M) a=(if a∈({d,e,f}:Set V) then a else 0) := by
      by_cases hm : a∈({d,e,f}:Set V) <;> simp [coneClipZeroGenerator,hMa,hm]
    have hzb : coneClipZeroGenerator (-M) b=(if b∈({d,e,f}:Set V) then b else 0) := by
      by_cases hm : b∈({d,e,f}:Set V) <;> simp [coneClipZeroGenerator,hMb,hm]
    have hzc : coneClipZeroGenerator (-M) c=(if c∈({d,e,f}:Set V) then c else 0) := by
      by_cases hm : c∈({d,e,f}:Set V) <;> simp [coneClipZeroGenerator,hMc,hm]
    have hsets : nonnegativeThreeCone a b c ∩ {p | M p=0}=
        nonnegativeThreeCone a b c ∩ {p | 0≤(-M) p} := by
      ext p
      constructor
      · rintro ⟨hp,hz⟩
        change M p=0 at hz
        exact ⟨hp,by simp [hz]⟩
      · rintro ⟨hp,hle⟩
        have hnn := hnonneg p hp
        change 0≤-(M p) at hle
        refine ⟨hp,?_⟩
        change M p=0
        linarith
    rw [hsets,hclip,hza,hzb,hzc]
    rfl

theorem faceSupport_zero_face (M : V →ₗ[ℝ] ℝ) (a b c : V)
    (ha : 0≤M a) (hb : 0≤M b) (hc : 0≤M c) :
    nonnegativeThreeCone a b c ∩ {p | M p=0}=
      nonnegativeThreeCone (coneClipZeroGenerator M a) (coneClipZeroGenerator M b)
        (coneClipZeroGenerator M c) := by
  have hclip := nonnegativeThreeCone_clip_nonpos (-M) a b c
    (by simpa using neg_nonpos.mpr ha) (by simpa using neg_nonpos.mpr hb)
    (by simpa using neg_nonpos.mpr hc)
  have hn : ∀p∈nonnegativeThreeCone a b c,0≤M p := by
    rintro p ⟨A,B,C,hA,hB,hC,rfl⟩
    simp only [map_add,map_smul,smul_eq_mul]
    positivity
  have he : nonnegativeThreeCone a b c ∩ {p | M p=0}=
      nonnegativeThreeCone a b c ∩ {p | 0≤(-M) p} := by
    ext p
    constructor
    · rintro ⟨hp,hz⟩
      change M p=0 at hz
      exact ⟨hp,by simp [hz]⟩
    · rintro ⟨hp,hle⟩
      have hnn := hn p hp
      change 0≤-(M p) at hle
      refine ⟨hp,?_⟩
      change M p=0
      linarith
  rw [he,hclip]
  simp only [coneClipZeroGenerator,LinearMap.neg_apply,neg_eq_zero]

#print axioms faceSupport_common_face_exposed
#print axioms faceSupport_zero_face
end
end Erdos1084.PaperBCompletion
