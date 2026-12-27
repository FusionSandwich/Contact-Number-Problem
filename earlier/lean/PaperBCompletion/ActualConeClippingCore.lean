import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Constructive clipping of three-generator NONNEGATIVE cones. Zero and
dependent generators are retained; no norm or independence premise occurs. -/
namespace Erdos1084.PaperBCompletion
open Set
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
set_option maxHeartbeats 300000
set_option maxRecDepth 4096

def nonnegativeThreeCone (a b c : V) : Set V :=
  {p | ∃ A B C : ℝ, 0≤A ∧ 0≤B ∧ 0≤C ∧ p=A • a+B • b+C • c}

def coneClipCrossing (L : V →ₗ[ℝ] ℝ) (a b : V) : V :=
  (-L b) • a+(L a) • b

theorem nonnegativeThreeCone_zero (a b c : V) : (0:V)∈nonnegativeThreeCone a b c := by
  exact ⟨0,0,0,le_rfl,le_rfl,le_rfl,by simp⟩

theorem coneClipCrossing_map (L : V →ₗ[ℝ] ℝ) (a b : V) :
    L (coneClipCrossing L a b)=0 := by
  simp only [coneClipCrossing,map_add,map_smul,smul_eq_mul]
  ring

theorem nonnegativeThreeCone_clip_two_pos (L : V →ₗ[ℝ] ℝ) (a b c : V)
    (ha : 0<L a) (hb : 0<L b) (hc : L c<0) :
    nonnegativeThreeCone a b c ∩ {p | 0≤L p} =
      nonnegativeThreeCone a b (coneClipCrossing L a c) ∪
        nonnegativeThreeCone b (coneClipCrossing L a c) (coneClipCrossing L b c) := by
  let k : ℝ := -L c
  have hk : 0<k := neg_pos.mpr hc
  ext p
  constructor
  · rintro ⟨⟨A,B,C,hA,hB,hC,hp⟩,hLp⟩
    have hlin : 0≤A*L a+B*L b-C*k := by
      change 0≤L p at hLp
      rw [hp] at hLp
      simp only [map_add,map_smul,smul_eq_mul] at hLp
      dsimp only [k]
      nlinarith only [hLp]
    by_cases hcase : C*k≤A*L a
    · left
      refine ⟨A-C*k/L a,B,C/L a,?_,hB,div_nonneg hC ha.le,?_⟩
      · exact sub_nonneg.mpr ((div_le_iff₀ ha).2 hcase)
      · rw [hp]
        change A • a+B • b+C • c=
          (A-C*k/L a) • a+B • b+(C/L a) • (k • a+(L a) • c)
        match_scalars <;> field_simp [ha.ne',hk.ne'] <;> ring
    · right
      have hdelta : 0≤C*k-A*L a := sub_nonneg.mpr (lt_of_not_ge hcase).le
      have hBbound : C*k-A*L a≤B*L b := by linarith only [hlin]
      refine ⟨B-(C*k-A*L a)/L b,A/k,(C*k-A*L a)/(k*L b),
        sub_nonneg.mpr ((div_le_iff₀ hb).2 hBbound),div_nonneg hA hk.le,
        div_nonneg hdelta (mul_pos hk hb).le,?_⟩
      rw [hp]
      change A • a+B • b+C • c=
        (B-(C*k-A*L a)/L b) • b+(A/k) • (k • a+(L a) • c)+
          ((C*k-A*L a)/(k*L b)) • (k • b+(L b) • c)
      match_scalars <;> field_simp [ha.ne',hb.ne',hk.ne'] <;> ring
  · rintro (⟨A,B,C,hA,hB,hC,hp⟩|⟨A,B,C,hA,hB,hC,hp⟩)
    · refine ⟨⟨A+C*k,B,C*L a,add_nonneg hA (mul_nonneg hC hk.le),hB,
        mul_nonneg hC ha.le,?_⟩,?_⟩
      · rw [hp]
        change A • a+B • b+C • (k • a+(L a) • c)=_
        module
      · change 0≤L p
        rw [hp]
        simp only [map_add,map_smul,smul_eq_mul,coneClipCrossing_map,mul_zero,add_zero]
        positivity
    · refine ⟨⟨B*k,A+C*k,B*L a+C*L b,mul_nonneg hB hk.le,
        add_nonneg hA (mul_nonneg hC hk.le),
        add_nonneg (mul_nonneg hB ha.le) (mul_nonneg hC hb.le),?_⟩,?_⟩
      · rw [hp]
        change A • b+B • (k • a+(L a) • c)+C • (k • b+(L b) • c)=_
        module
      · change 0≤L p
        rw [hp]
        simp only [map_add,map_smul,smul_eq_mul,coneClipCrossing_map,mul_zero,add_zero]
        positivity

theorem nonnegativeThreeCone_clip_one_pos (L : V →ₗ[ℝ] ℝ) (a b c : V)
    (ha : 0<L a) (hb : L b<0) (hc : L c<0) :
    nonnegativeThreeCone a b c ∩ {p | 0≤L p} =
      nonnegativeThreeCone a (coneClipCrossing L a b) (coneClipCrossing L a c) := by
  let k : ℝ := -L b
  let l : ℝ := -L c
  have hk : 0<k := neg_pos.mpr hb
  have hl : 0<l := neg_pos.mpr hc
  ext p
  constructor
  · rintro ⟨⟨A,B,C,hA,hB,hC,hp⟩,hLp⟩
    have hlin : B*k+C*l≤A*L a := by
      change 0≤L p at hLp
      rw [hp] at hLp
      simp only [map_add,map_smul,smul_eq_mul] at hLp
      dsimp only [k,l]
      nlinarith only [hLp]
    refine ⟨A-(B*k+C*l)/L a,B/L a,C/L a,
      sub_nonneg.mpr ((div_le_iff₀ ha).2 hlin),div_nonneg hB ha.le,
      div_nonneg hC ha.le,?_⟩
    rw [hp]
    change A • a+B • b+C • c=
      (A-(B*k+C*l)/L a) • a+(B/L a) • (k • a+(L a) • b)+
        (C/L a) • (l • a+(L a) • c)
    match_scalars <;> field_simp [ha.ne'] <;> ring
  · rintro ⟨A,B,C,hA,hB,hC,hp⟩
    refine ⟨⟨A+B*k+C*l,B*L a,C*L a,
      add_nonneg (add_nonneg hA (mul_nonneg hB hk.le)) (mul_nonneg hC hl.le),
      mul_nonneg hB ha.le,mul_nonneg hC ha.le,?_⟩,?_⟩
    · rw [hp]
      change A • a+B • (k • a+(L a) • b)+C • (l • a+(L a) • c)=_
      module
    · change 0≤L p
      rw [hp]
      simp only [map_add,map_smul,smul_eq_mul,coneClipCrossing_map,mul_zero,add_zero]
      positivity

#print axioms coneClipCrossing_map
#print axioms nonnegativeThreeCone_clip_two_pos
#print axioms nonnegativeThreeCone_clip_one_pos
end Erdos1084.PaperBCompletion
