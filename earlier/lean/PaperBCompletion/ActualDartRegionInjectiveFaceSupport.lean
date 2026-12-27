import PaperBCompletion.ActualProperConeSplitLinear
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! A common independent set of rays gives literal common-vertex cone faces.
This is the algebraic boundary criterion used after restricting two refinements
to their shared parent face. It does not assert that arbitrary children have
such a common independent container. -/
namespace Erdos1084.PaperBCompletion
open Set
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
noncomputable section

def coneCommonFace (a b c d e f : V) : Set V := by
  classical
  exact nonnegativeThreeCone (if a∈({d,e,f}:Set V) then a else 0)
    (if b∈({d,e,f}:Set V) then b else 0) (if c∈({d,e,f}:Set V) then c else 0)

def ConeTrianglesConforming (a b c d e f : V) : Prop :=
  nonnegativeThreeCone a b c ∩ nonnegativeThreeCone d e f=coneCommonFace a b c d e f

theorem faceSupport_coordinate {ι : Type*} [DecidableEq ι] (v : ι → V)
    (h : LinearIndependent ℝ v) (i : ι) :
    ∃ F : V →ₗ[ℝ] ℝ, ∀ j, F (v j)=if j=i then 1 else 0 := by
  classical
  obtain ⟨g,hg⟩ := (Finsupp.linearCombination ℝ v).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h)
  let F := (Finsupp.lapply i).comp g
  refine ⟨F,?_⟩
  intro j
  have H := LinearMap.congr_fun hg (Finsupp.single j 1)
  have Hj : g (v j)=Finsupp.single j 1 := by simpa using H
  change (g (v j)) i=_
  rw [Hj]
  simp only [Finsupp.single_apply]

theorem faceSupport_nonneg {ι : Type*} [DecidableEq ι] (v : ι → V) (i : ι)
    (F : V →ₗ[ℝ] ℝ) (hF : ∀ j, F (v j)=if j=i then 1 else 0)
    (q : V) (hq : q=0 ∨ q∈Set.range v) : 0≤F q := by
  rcases hq with rfl | ⟨j,rfl⟩
  · simp
  · rw [hF]
    split_ifs <;> norm_num

theorem faceSupport_zero_of_ne {ι : Type*} [DecidableEq ι] (v : ι → V) (i : ι)
    (F : V →ₗ[ℝ] ℝ) (hF : ∀ j, F (v j)=if j=i then 1 else 0)
    (q : V) (hq : q=0 ∨ q∈Set.range v) (hne : q≠v i) : F q=0 := by
  rcases hq with rfl | ⟨j,rfl⟩
  · exact map_zero F
  · rw [hF,if_neg (by intro hji; exact hne (congrArg v hji))]

theorem faceSupport_excluded_coefficient {ι : Type*} (v : ι → V)
    (h : LinearIndependent ℝ v) (a b c d e f : V)
    (ha : a=0 ∨ a∈Set.range v) (hb : b=0 ∨ b∈Set.range v)
    (hc : c=0 ∨ c∈Set.range v) (hd : d=0 ∨ d∈Set.range v)
    (he : e=0 ∨ e∈Set.range v) (hf : f=0 ∨ f∈Set.range v)
    (A B C D E F : ℝ) (hA : 0≤A) (hB : 0≤B) (hC : 0≤C)
    (hp : A • a+B • b+C • c=D • d+E • e+F • f)
    (ha0 : a≠0) (had : a≠d) (hae : a≠e) (haf : a≠f) : A=0 := by
  classical
  rcases ha with ha | ⟨i,hi⟩
  · exact (ha0 ha).elim
  obtain ⟨L,hL⟩ := faceSupport_coordinate v h i
  have hLa : L a=1 := by rw [←hi,hL,if_pos rfl]
  have hLd : L d=0 := faceSupport_zero_of_ne v i L hL d hd (by simpa [hi] using had.symm)
  have hLe : L e=0 := faceSupport_zero_of_ne v i L hL e he (by simpa [hi] using hae.symm)
  have hLf : L f=0 := faceSupport_zero_of_ne v i L hL f hf (by simpa [hi] using haf.symm)
  have hLb := faceSupport_nonneg v i L hL b hb
  have hLc := faceSupport_nonneg v i L hL c hc
  have H := congrArg L hp
  simp only [map_add,map_smul,smul_eq_mul,hLa,hLd,hLe,hLf,mul_one,mul_zero,
    zero_add,add_zero] at H
  have hBL := mul_nonneg hB hLb
  have hCL := mul_nonneg hC hLc
  linarith

theorem faceSupport_cone_combination (a b c u v w : V)
    (hu : u∈nonnegativeThreeCone a b c) (hv : v∈nonnegativeThreeCone a b c)
    (hw : w∈nonnegativeThreeCone a b c) (A B C : ℝ)
    (hA : 0≤A) (hB : 0≤B) (hC : 0≤C) :
    A • u+B • v+C • w∈nonnegativeThreeCone a b c := by
  obtain ⟨D,E,F,hD,hE,hF,hu⟩ := hu
  obtain ⟨G,H,I,hG,hH,hI,hv⟩ := hv
  obtain ⟨J,K,L,hJ,hK,hL,hw⟩ := hw
  refine ⟨A*D+B*G+C*J,A*E+B*H+C*K,A*F+B*I+C*L,
    by positivity,by positivity,by positivity,?_⟩
  rw [hu,hv,hw]
  module

theorem faceSupport_generator_mem (a b c q : V) (hq : q=0 ∨ q∈({a,b,c}:Set V)) :
    q∈nonnegativeThreeCone a b c := by
  rcases hq with rfl | hq
  · exact nonnegativeThreeCone_zero a b c
  · rcases hq with rfl | rfl | rfl
    · exact ⟨1,0,0,by norm_num,le_rfl,le_rfl,by simp⟩
    · exact ⟨0,1,0,le_rfl,by norm_num,le_rfl,by simp⟩
    · exact ⟨0,0,1,le_rfl,le_rfl,by norm_num,by simp⟩

theorem faceSupport_common_container {ι : Type*} (v : ι → V)
    (h : LinearIndependent ℝ v) (a b c d e f : V)
    (ha : a=0 ∨ a∈Set.range v) (hb : b=0 ∨ b∈Set.range v)
    (hc : c=0 ∨ c∈Set.range v) (hd : d=0 ∨ d∈Set.range v)
    (he : e=0 ∨ e∈Set.range v) (hf : f=0 ∨ f∈Set.range v) :
    ConeTrianglesConforming a b c d e f := by
  classical
  change _=nonnegativeThreeCone (if a∈({d,e,f}:Set V) then a else 0)
    (if b∈({d,e,f}:Set V) then b else 0) (if c∈({d,e,f}:Set V) then c else 0)
  ext p
  constructor
  · rintro ⟨⟨A,B,C,hA,hB,hC,hp⟩,⟨D,E,F,hD,hE,hF,hq⟩⟩
    have hpeq : A • a+B • b+C • c=D • d+E • e+F • f := hp.symm.trans hq
    have hAa : A • a=A • (if a∈({d,e,f}:Set V) then a else 0) := by
      split_ifs with hm
      · rfl
      · by_cases hz : a=0
        · simp [hz]
        · have hA0 := faceSupport_excluded_coefficient v h a b c d e f ha hb hc hd he hf
            A B C D E F hA hB hC hpeq hz
            (by intro H; exact hm (by simp [H]))
            (by intro H; exact hm (by simp [H]))
            (by intro H; exact hm (by simp [H]))
          simp [hA0]
    have hBb : B • b=B • (if b∈({d,e,f}:Set V) then b else 0) := by
      split_ifs with hm
      · rfl
      · by_cases hz : b=0
        · simp [hz]
        · have hpeq' : B • b+A • a+C • c=D • d+E • e+F • f := by
            simpa only [add_comm (A • a) (B • b)] using hpeq
          have hB0 := faceSupport_excluded_coefficient v h b a c d e f hb ha hc hd he hf
            B A C D E F hB hA hC hpeq' hz
            (by intro H; exact hm (by simp [H]))
            (by intro H; exact hm (by simp [H]))
            (by intro H; exact hm (by simp [H]))
          simp [hB0]
    have hCc : C • c=C • (if c∈({d,e,f}:Set V) then c else 0) := by
      split_ifs with hm
      · rfl
      · by_cases hz : c=0
        · simp [hz]
        · have hpeq' : C • c+A • a+B • b=D • d+E • e+F • f := by
            rw [←hpeq]; abel
          have hC0 := faceSupport_excluded_coefficient v h c a b d e f hc ha hb hd he hf
            C A B D E F hC hA hB hpeq' hz
            (by intro H; exact hm (by simp [H]))
            (by intro H; exact hm (by simp [H]))
            (by intro H; exact hm (by simp [H]))
          simp [hC0]
    exact ⟨A,B,C,hA,hB,hC,by rw [←hAa,←hBb,←hCc];exact hp⟩
  · rintro ⟨A,B,C,hA,hB,hC,hp⟩
    have hmem (q : V) : (if q∈({d,e,f}:Set V) then q else 0)∈nonnegativeThreeCone d e f := by
      split_ifs with hm
      · exact faceSupport_generator_mem d e f q (Or.inr hm)
      · exact nonnegativeThreeCone_zero d e f
    have ha' : (if a∈({d,e,f}:Set V) then a else 0)∈nonnegativeThreeCone a b c := by
      split_ifs <;> apply faceSupport_generator_mem <;> simp
    have hb' : (if b∈({d,e,f}:Set V) then b else 0)∈nonnegativeThreeCone a b c := by
      split_ifs <;> apply faceSupport_generator_mem <;> simp
    have hc' : (if c∈({d,e,f}:Set V) then c else 0)∈nonnegativeThreeCone a b c := by
      split_ifs <;> apply faceSupport_generator_mem <;> simp
    rw [hp]
    exact ⟨faceSupport_cone_combination a b c _ _ _ ha' hb' hc' A B C hA hB hC,
      faceSupport_cone_combination d e f _ _ _ (hmem a) (hmem b) (hmem c) A B C hA hB hC⟩

#print axioms faceSupport_coordinate
#print axioms faceSupport_common_container
end
end Erdos1084.PaperBCompletion
