import PaperBCompletion.ActualConeClippingZero
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! Invertible coefficient transforms for genuine three-ray children.
The proof is actual linear independence, not a supplied mesh property. -/
namespace Erdos1084.PaperBCompletion
open Set
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

theorem properSplit_coeff_zero (a b c : V) (h : LinearIndependent ℝ ![a,b,c])
    (A B C : ℝ) (hz : A • a+B • b+C • c=0) : A=0 ∧ B=0 ∧ C=0 := by
  have H := (Fintype.linearIndependent_iff.mp h) ![A,B,C]
    (by simpa [Fin.sum_univ_succ,add_assoc] using hz)
  exact ⟨H 0,H 1,H 2⟩

theorem properSplit_li_of_coeff (a b c : V)
    (h : ∀ A B C : ℝ,A • a+B • b+C • c=0 → A=0 ∧ B=0 ∧ C=0) :
    LinearIndependent ℝ ![a,b,c] := by
  apply Fintype.linearIndependent_iff.mpr
  intro f hf i
  have H := h (f 0) (f 1) (f 2) (by simpa [Fin.sum_univ_succ,add_assoc] using hf)
  fin_cases i
  · exact H.1
  · exact H.2.1
  · exact H.2.2

theorem properSplit_li_abx (a b c : V) (h : LinearIndependent ℝ ![a,b,c])
    (k s : ℝ) (hs : s≠0) : LinearIndependent ℝ ![a,b,k • a+s • c] := by
  apply properSplit_li_of_coeff
  intro A B C he
  have hz : (A+C*k) • a+B • b+(C*s) • c=0 := by
    calc
      _=A • a+B • b+C • (k • a+s • c) := by module
      _=0 := he
  obtain ⟨hA,hB,hC⟩ := properSplit_coeff_zero a b c h _ _ _ hz
  have hC0 : C=0 := (mul_eq_zero.mp hC).resolve_right hs
  exact ⟨by simpa only [hC0,zero_mul,add_zero] using hA,hB,hC0⟩

theorem properSplit_li_cbx (a b c : V) (h : LinearIndependent ℝ ![a,b,c])
    (k s : ℝ) (hk : k≠0) : LinearIndependent ℝ ![c,b,k • a+s • c] := by
  apply properSplit_li_of_coeff
  intro A B C he
  have hz : (C*k) • a+B • b+(A+C*s) • c=0 := by
    calc
      _=A • c+B • b+C • (k • a+s • c) := by module
      _=0 := he
  obtain ⟨hC,hB,hA⟩ := properSplit_coeff_zero a b c h _ _ _ hz
  have hC0 : C=0 := (mul_eq_zero.mp hC).resolve_right hk
  exact ⟨by simpa only [hC0,zero_mul,add_zero] using hA,hB,hC0⟩

theorem properSplit_li_bxy (a b c : V) (h : LinearIndependent ℝ ![a,b,c])
    (k s t : ℝ) (hk : k≠0) (ht : t≠0) :
    LinearIndependent ℝ ![b,k • a+s • c,k • b+t • c] := by
  apply properSplit_li_of_coeff
  intro A B C he
  have hz : (B*k) • a+(A+C*k) • b+(B*s+C*t) • c=0 := by
    calc
      _=A • b+B • (k • a+s • c)+C • (k • b+t • c) := by module
      _=0 := he
  obtain ⟨hB,hA,hC⟩ := properSplit_coeff_zero a b c h _ _ _ hz
  have hB0 : B=0 := (mul_eq_zero.mp hB).resolve_right hk
  have hCt : C*t=0 := by simpa only [hB0,zero_mul,zero_add] using hC
  have hC0 : C=0 := (mul_eq_zero.mp hCt).resolve_right ht
  exact ⟨by simpa only [hC0,zero_mul,add_zero] using hA,hB0,hC0⟩

theorem properSplit_li_cxy (a b c : V) (h : LinearIndependent ℝ ![a,b,c])
    (k s t : ℝ) (hk : k≠0) :
    LinearIndependent ℝ ![c,k • a+s • c,k • b+t • c] := by
  apply properSplit_li_of_coeff
  intro A B C he
  have hz : (B*k) • a+(C*k) • b+(A+B*s+C*t) • c=0 := by
    calc
      _=A • c+B • (k • a+s • c)+C • (k • b+t • c) := by module
      _=0 := he
  obtain ⟨hB,hC,hA⟩ := properSplit_coeff_zero a b c h _ _ _ hz
  have hB0 : B=0 := (mul_eq_zero.mp hB).resolve_right hk
  have hC0 : C=0 := (mul_eq_zero.mp hC).resolve_right hk
  exact ⟨by simpa only [hB0,hC0,zero_mul,add_zero] using hA,hB0,hC0⟩

theorem properSplit_li_smul (a b c : V) (h : LinearIndependent ℝ ![a,b,c])
    (r s t : ℝ) (hr : r≠0) (hs : s≠0) (ht : t≠0) :
    LinearIndependent ℝ ![r • a,s • b,t • c] := by
  apply properSplit_li_of_coeff
  intro A B C he
  have hz : (A*r) • a+(B*s) • b+(C*t) • c=0 := by simpa only [smul_smul] using he
  obtain ⟨hA,hB,hC⟩ := properSplit_coeff_zero a b c h _ _ _ hz
  exact ⟨(mul_eq_zero.mp hA).resolve_right hr,(mul_eq_zero.mp hB).resolve_right hs,
    (mul_eq_zero.mp hC).resolve_right ht⟩

theorem properSplit_li_swap_first (a b c : V) (h : LinearIndependent ℝ ![a,b,c]) :
    LinearIndependent ℝ ![b,a,c] := by
  apply properSplit_li_of_coeff
  intro A B C he
  have hz : B • a+A • b+C • c=0 := by rw [←he];module
  have H := properSplit_coeff_zero a b c h B A C hz
  exact ⟨H.2.1,H.1,H.2.2⟩

theorem properSplit_li_swap_last (a b c : V) (h : LinearIndependent ℝ ![a,b,c]) :
    LinearIndependent ℝ ![a,c,b] := by
  apply properSplit_li_of_coeff
  intro A B C he
  have hz : A • a+C • b+B • c=0 := by rw [←he];module
  have H := properSplit_coeff_zero a b c h A C B hz
  exact ⟨H.1,H.2.2,H.2.1⟩

theorem properSplit_coeff_unique (a b c : V) (h : LinearIndependent ℝ ![a,b,c])
    (A B C D E F : ℝ) (he : A • a+B • b+C • c=D • a+E • b+F • c) :
    A=D ∧ B=E ∧ C=F := by
  have hz : (A-D) • a+(B-E) • b+(C-F) • c=0 := by
    calc
      _=(A • a+B • b+C • c)-(D • a+E • b+F • c) := by module
      _=0 := sub_eq_zero.mpr he
  have H := properSplit_coeff_zero a b c h _ _ _ hz
  exact ⟨sub_eq_zero.mp H.1,sub_eq_zero.mp H.2.1,sub_eq_zero.mp H.2.2⟩

theorem properSplit_cone_smul (a b c : V) (r s t : ℝ) (hr : 0<r) (hs : 0<s) (ht : 0<t) :
    nonnegativeThreeCone (r • a) (s • b) (t • c)=nonnegativeThreeCone a b c := by
  ext p
  constructor
  · rintro ⟨A,B,C,hA,hB,hC,hp⟩
    exact ⟨A*r,B*s,C*t,mul_nonneg hA hr.le,mul_nonneg hB hs.le,mul_nonneg hC ht.le,
      by simpa only [smul_smul] using hp⟩
  · rintro ⟨A,B,C,hA,hB,hC,hp⟩
    refine ⟨A/r,B/s,C/t,div_nonneg hA hr.le,div_nonneg hB hs.le,div_nonneg hC ht.le,?_⟩
    rw [hp]
    match_scalars <;> field_simp [hr.ne',hs.ne',ht.ne']

#print axioms properSplit_li_abx
#print axioms properSplit_li_bxy
#print axioms properSplit_li_cxy
#print axioms properSplit_cone_smul
end Erdos1084.PaperBCompletion
