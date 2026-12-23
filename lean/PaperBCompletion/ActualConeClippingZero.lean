import PaperBCompletion.ActualConeClippingCore

/-! Closed zero-sign cases and exact permutations, additive to the frozen
strict clipping proof. Zero coefficients and degenerate generators remain. -/
namespace Erdos1084.PaperBCompletion
open Set
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 4096

theorem nonnegativeThreeCone_swap_first (a b c : V) :
    nonnegativeThreeCone a b c=nonnegativeThreeCone b a c := by
  ext p
  constructor <;> rintro ⟨A,B,C,hA,hB,hC,hp⟩
  · exact ⟨B,A,C,hB,hA,hC,by rw [hp];module⟩
  · exact ⟨B,A,C,hB,hA,hC,by rw [hp];module⟩

theorem nonnegativeThreeCone_swap_last (a b c : V) :
    nonnegativeThreeCone a b c=nonnegativeThreeCone a c b := by
  ext p
  constructor <;> rintro ⟨A,B,C,hA,hB,hC,hp⟩
  · exact ⟨A,C,B,hA,hC,hB,by rw [hp];module⟩
  · exact ⟨A,C,B,hA,hC,hB,by rw [hp];module⟩

theorem nonnegativeThreeCone_swap_outer (a b c : V) :
    nonnegativeThreeCone a b c=nonnegativeThreeCone c b a := by
  ext p
  constructor <;> rintro ⟨A,B,C,hA,hB,hC,hp⟩
  · exact ⟨C,B,A,hC,hB,hA,by rw [hp];module⟩
  · exact ⟨C,B,A,hC,hB,hA,by rw [hp];module⟩

theorem nonnegativeThreeCone_rotate (a b c : V) :
    nonnegativeThreeCone a b c=nonnegativeThreeCone c a b := by
  rw [nonnegativeThreeCone_swap_outer a b c,nonnegativeThreeCone_swap_last c b a]

theorem nonnegativeThreeCone_clip_nonneg (L : V →ₗ[ℝ] ℝ) (a b c : V)
    (ha : 0≤L a) (hb : 0≤L b) (hc : 0≤L c) :
    nonnegativeThreeCone a b c ∩ {p | 0≤L p}=nonnegativeThreeCone a b c := by
  apply Set.inter_eq_left.mpr
  rintro p ⟨A,B,C,hA,hB,hC,hp⟩
  change 0≤L p
  rw [hp]
  simp only [map_add,map_smul,smul_eq_mul]
  positivity

theorem nonnegativeThreeCone_clip_pos_zero_neg (L : V →ₗ[ℝ] ℝ) (a b c : V)
    (ha : 0<L a) (hb : L b=0) (hc : L c<0) :
    nonnegativeThreeCone a b c ∩ {p | 0≤L p}=
      nonnegativeThreeCone a b (coneClipCrossing L a c) := by
  let k : ℝ := -L c
  have hk : 0<k := neg_pos.mpr hc
  ext p
  constructor
  · rintro ⟨⟨A,B,C,hA,hB,hC,hp⟩,hLp⟩
    have hbound : C*k≤A*L a := by
      change 0≤L p at hLp
      rw [hp] at hLp
      simp only [map_add,map_smul,smul_eq_mul,hb,mul_zero,add_zero] at hLp
      dsimp only [k]
      nlinarith only [hLp]
    refine ⟨A-C*k/L a,B,C/L a,sub_nonneg.mpr ((div_le_iff₀ ha).2 hbound),hB,
      div_nonneg hC ha.le,?_⟩
    rw [hp]
    change A • a+B • b+C • c=
      (A-C*k/L a) • a+B • b+(C/L a) • (k • a+(L a) • c)
    match_scalars <;> field_simp [ha.ne'] <;> ring
  · rintro ⟨A,B,C,hA,hB,hC,hp⟩
    refine ⟨⟨A+C*k,B,C*L a,add_nonneg hA (mul_nonneg hC hk.le),hB,
      mul_nonneg hC ha.le,?_⟩,?_⟩
    · rw [hp]
      change A • a+B • b+C • (k • a+(L a) • c)=_
      module
    · change 0≤L p
      rw [hp]
      simp only [map_add,map_smul,smul_eq_mul,coneClipCrossing_map,hb,mul_zero,add_zero]
      positivity

theorem coneClipCrossing_neg_reverse (L : V →ₗ[ℝ] ℝ) (a b : V) :
    coneClipCrossing (-L) b a=coneClipCrossing L a b := by
  simp only [coneClipCrossing,LinearMap.neg_apply,neg_neg]
  module

theorem nonnegativeThreeCone_clip_neg_zero_pos (L : V →ₗ[ℝ] ℝ) (a b c : V)
    (ha : 0<L a) (hb : L b=0) (hc : L c<0) :
    nonnegativeThreeCone a b c ∩ {p | L p≤0}=
      nonnegativeThreeCone c b (coneClipCrossing L a c) := by
  have H := nonnegativeThreeCone_clip_pos_zero_neg (-L) c b a
    (by simpa only [LinearMap.neg_apply] using neg_pos.mpr hc)
    (by simp only [LinearMap.neg_apply,hb,neg_zero])
    (by simpa only [LinearMap.neg_apply] using neg_neg_of_pos ha)
  rw [coneClipCrossing_neg_reverse] at H
  rw [nonnegativeThreeCone_swap_outer a b c]
  simpa only [LinearMap.neg_apply,neg_nonneg] using H

def coneClipZeroGenerator (L : V →ₗ[ℝ] ℝ) (a : V) : V :=
  if L a=0 then a else 0

theorem coneClipZeroGenerator_map (L : V →ₗ[ℝ] ℝ) (a : V) :
    L (coneClipZeroGenerator L a)=0 := by
  by_cases h : L a=0 <;> simp [coneClipZeroGenerator,h]

theorem coneClipZeroGenerator_smul (L : V →ₗ[ℝ] ℝ) (a : V) (A : ℝ) :
    A • coneClipZeroGenerator L a=(if L a=0 then A else 0) • a := by
  by_cases h : L a=0 <;> simp [coneClipZeroGenerator,h]

theorem coneClipZeroGenerator_smul_of_mul_eq_zero (L : V →ₗ[ℝ] ℝ) (a : V) (A : ℝ)
    (h : A*L a=0) : A • coneClipZeroGenerator L a=A • a := by
  by_cases ha : L a=0
  · simp [coneClipZeroGenerator,ha]
  · have hA : A=0 := (mul_eq_zero.mp h).resolve_right ha
    simp only [hA,zero_smul]

theorem nonnegativeThreeCone_clip_nonpos (L : V →ₗ[ℝ] ℝ) (a b c : V)
    (ha : L a≤0) (hb : L b≤0) (hc : L c≤0) :
    nonnegativeThreeCone a b c ∩ {p | 0≤L p}=
      nonnegativeThreeCone (coneClipZeroGenerator L a) (coneClipZeroGenerator L b)
        (coneClipZeroGenerator L c) := by
  ext p
  constructor
  · rintro ⟨⟨A,B,C,hA,hB,hC,hp⟩,hLp⟩
    change 0≤L p at hLp
    rw [hp] at hLp
    simp only [map_add,map_smul,smul_eq_mul] at hLp
    have hAa : A*L a≤0 := mul_nonpos_of_nonneg_of_nonpos hA ha
    have hBb : B*L b≤0 := mul_nonpos_of_nonneg_of_nonpos hB hb
    have hCc : C*L c≤0 := mul_nonpos_of_nonneg_of_nonpos hC hc
    have hAz : A*L a=0 := by linarith only [hLp,hAa,hBb,hCc]
    have hBz : B*L b=0 := by linarith only [hLp,hAa,hBb,hCc]
    have hCz : C*L c=0 := by linarith only [hLp,hAa,hBb,hCc]
    refine ⟨A,B,C,hA,hB,hC,?_⟩
    rw [coneClipZeroGenerator_smul_of_mul_eq_zero L a A hAz,
      coneClipZeroGenerator_smul_of_mul_eq_zero L b B hBz,
      coneClipZeroGenerator_smul_of_mul_eq_zero L c C hCz]
    exact hp
  · rintro ⟨A,B,C,hA,hB,hC,hp⟩
    refine ⟨⟨if L a=0 then A else 0,if L b=0 then B else 0,if L c=0 then C else 0,
      ?_,?_,?_,?_⟩,?_⟩
    · split_ifs <;> positivity
    · split_ifs <;> positivity
    · split_ifs <;> positivity
    · simpa only [coneClipZeroGenerator_smul] using hp
    · change 0≤L p
      rw [hp]
      simp only [map_add,map_smul,smul_eq_mul,coneClipZeroGenerator_map,mul_zero,add_zero,le_refl]

theorem nonnegativeThreeCone_all_zero : nonnegativeThreeCone (0:V) 0 0={0} := by
  ext p
  constructor
  · rintro ⟨A,B,C,hA,hB,hC,hp⟩
    simpa only [smul_zero,zero_add,Set.mem_singleton_iff] using hp
  · intro hp
    rw [Set.mem_singleton_iff] at hp
    rw [hp]
    exact nonnegativeThreeCone_zero 0 0 0

theorem nonnegativeThreeCone_clip_all_neg (L : V →ₗ[ℝ] ℝ) (a b c : V)
    (ha : L a<0) (hb : L b<0) (hc : L c<0) :
    nonnegativeThreeCone a b c ∩ {p | 0≤L p}={0} := by
  rw [nonnegativeThreeCone_clip_nonpos L a b c ha.le hb.le hc.le]
  simp only [coneClipZeroGenerator,if_neg (ne_of_lt ha),if_neg (ne_of_lt hb),if_neg (ne_of_lt hc)]
  exact nonnegativeThreeCone_all_zero

theorem nonnegativeThreeCone_clip_one_zero_two_neg (L : V →ₗ[ℝ] ℝ) (a b c : V)
    (ha : L a=0) (hb : L b<0) (hc : L c<0) :
    nonnegativeThreeCone a b c ∩ {p | 0≤L p}=nonnegativeThreeCone a 0 0 := by
  rw [nonnegativeThreeCone_clip_nonpos L a b c ha.le hb.le hc.le]
  simp only [coneClipZeroGenerator,if_pos ha,if_neg (ne_of_lt hb),if_neg (ne_of_lt hc)]

theorem nonnegativeThreeCone_clip_two_zero_one_neg (L : V →ₗ[ℝ] ℝ) (a b c : V)
    (ha : L a=0) (hb : L b=0) (hc : L c<0) :
    nonnegativeThreeCone a b c ∩ {p | 0≤L p}=nonnegativeThreeCone a b 0 := by
  rw [nonnegativeThreeCone_clip_nonpos L a b c ha.le hb.le hc.le]
  simp only [coneClipZeroGenerator,if_pos ha,if_pos hb,if_neg (ne_of_lt hc)]

#print axioms nonnegativeThreeCone_clip_pos_zero_neg
#print axioms nonnegativeThreeCone_clip_neg_zero_pos
#print axioms nonnegativeThreeCone_clip_nonpos
#print axioms nonnegativeThreeCone_clip_all_neg
end
end Erdos1084.PaperBCompletion
