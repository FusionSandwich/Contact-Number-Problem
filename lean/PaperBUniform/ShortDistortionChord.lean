import PaperBUniform.SevenPairCensus
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-! Convert the old angular lens chord to the dot-product chord used in
the degree-six estimates. The total distortion is summed over the
actual unordered short edges. -/
namespace Erdos1084.PaperBUniform

open Classical Set BigOperators MeasureTheory Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 900000

def starShortDistortion {X : Finset Pt} {o : Pt}
    (p : ActualRCapIndex X o × ActualRCapIndex X o) : ℝ :=
  1/2 - starPairDot p

def starTotalShortDistortion (X : Finset Pt) (o : Pt) : ℝ :=
  ∑ p ∈ actualRShortPairs X o, starShortDistortion p

def starDistortedShortPairs (X : Finset Pt) (o : Pt) :
    Finset (ActualRCapIndex X o × ActualRCapIndex X o) :=
  (actualRShortPairs X o).filter (fun p => 0 < starShortDistortion p)

theorem star_short_distortion_bounds {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (p : ActualRCapIndex X o × ActualRCapIndex X o)
    (hp : p∈actualRShortPairs X o) :
    0 ≤ starShortDistortion p ∧ starShortDistortion p ≤ 1/6 := by
  have ha := (Finset.mem_filter.mp hp).2.2
  have hb := contactStarRay_inner_le_half hX _ _ ha.1
  have hdot : (1/3:ℝ) < starPairDot p := ha.2
  change starPairDot p ≤ (1/2:ℝ) at hb
  unfold starShortDistortion
  constructor <;> linarith only [hdot,hb]

theorem star_total_short_distortion_le {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) :
    starTotalShortDistortion X o ≤ ((starDistortedShortPairs X o).card:ℝ)/6 := by
  unfold starTotalShortDistortion
  have he : (∑ p ∈ starDistortedShortPairs X o, starShortDistortion p) =
      ∑ p ∈ actualRShortPairs X o, starShortDistortion p := by
    unfold starDistortedShortPairs
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    split_ifs with h
    · rfl
    · exact (le_antisymm (le_of_not_gt h) (star_short_distortion_bounds hX p hp).1).symm
  rw [←he]
  have H := Finset.sum_le_sum (s:=starDistortedShortPairs X o)
    (f:=fun p => starShortDistortion p) (g:=fun _ => (1/6:ℝ)) (fun p hp =>
      (star_short_distortion_bounds hX p (Finset.mem_filter.mp hp).1).2)
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_one_div] using H

private theorem arccos_dot_chord (p : ℝ) (hp : (1/3:ℝ)≤p) (hp1 : p≤1/2) :
    Real.arccos (1/3:ℝ) - Real.arccos p ≤
      (6*p-2)*(Real.arccos (1/3:ℝ)-Real.pi/3) := by
  let x := Real.pi/3
  let y := Real.arccos (1/3:ℝ)
  let a := 6*p-2
  let b := 1-a
  have ha : 0≤a := by dsimp [a]; linarith only [hp]
  have hb : 0≤b := by dsimp [a,b]; linarith only [hp1]
  have hx : x∈Icc (-(Real.pi/2)) (Real.pi/2) := by
    dsimp [x]
    constructor <;> linarith [Real.pi_pos]
  have hy0 : 0≤y := Real.arccos_nonneg _
  have hy1 : y≤Real.pi/2 := Real.arccos_le_pi_div_two.mpr (by norm_num)
  have hy : y∈Icc (-(Real.pi/2)) (Real.pi/2) := ⟨by linarith [Real.pi_pos],hy1⟩
  have hab : a+b=1 := by unfold b; ring
  have hcos := strictConcaveOn_cos_Icc.concaveOn.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hcos
  rw [show Real.cos x = 1/2 from Real.cos_pi_div_three,
      show Real.cos y = 1/3 from Real.cos_arccos (by norm_num) (by norm_num)] at hcos
  have hp' : p≤Real.cos (a*x+b*y) := by linarith only [hcos,hab,show a=6*p-2 from rfl]
  have hm : a*x+b*y≤Real.arccos p := by
    have H := Real.arccos_le_arccos hp'
    have h0 : 0≤a*x+b*y := add_nonneg (mul_nonneg ha (by unfold x; positivity)) (mul_nonneg hb hy0)
    have h1 : a*x+b*y≤Real.pi := by
      have Hx := mul_le_mul_of_nonneg_left hx.2 ha
      have Hy := mul_le_mul_of_nonneg_left hy.2 hb
      have hπ : a*(Real.pi/2)+b*(Real.pi/2)=Real.pi/2 := by rw [←add_mul,hab,one_mul]
      exact (add_le_add Hx Hy).trans (hπ.le.trans (by linarith only [Real.pi_pos]))
    rwa [Real.arccos_cos h0 h1] at H
  change y-Real.arccos p ≤ a*(y-x)
  dsimp only [b] at hm
  nlinarith only [hm]

theorem lensClosed_dot_chord (p : ℝ) (hp : (1/3:ℝ)≤p) (hp1 : p≤1/2) :
    lensClosed p ≤ (6*p-2)*lensClosed (1/2) := by
  have ha := pair_angle_bounds p hp hp1
  have H := lens_angle_chord (Real.arccos p) ha.1 ha.2
  rw [Real.cos_arccos (by linarith only [hp]) (by linarith only [hp1])] at H
  have hgap : 0<2*lensRadius-Real.pi/3 := by
    rw [lensRadius_double, ←Real.arccos_cos (by positivity : 0≤Real.pi/3)
      (by linarith [Real.pi_pos] : Real.pi/3≤Real.pi),Real.cos_pi_div_three]
    exact sub_pos.mpr (Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num))
  have hc := arccos_dot_chord p hp hp1
  rw [←lensRadius_double] at hc
  have hl := lensClosed_nonneg (1/2) (by norm_num) le_rfl
  apply H.trans
  apply (div_le_iff₀ hgap).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hc hl]

theorem actual_R_free_short_distortion_chord {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) :
    solidAngle.real (actualRFree X o) ≤
      4*Real.pi - (contactDeg X o:ℝ)*(2*Real.pi*(1-Real.sqrt (2/3))) +
        (((contactShortGraph X o).edgeFinset.card:ℝ)-6*starTotalShortDistortion X o)*lensClosed (1/2) := by
  rw [actual_R_free_short_edge_identity hX]
  change 4*Real.pi - _ + (∑ p ∈ actualRShortPairs X o, lensClosed (starPairDot p)) ≤ _
  have H : (∑ p ∈ actualRShortPairs X o, lensClosed (starPairDot p)) ≤
      ∑ p ∈ actualRShortPairs X o, (1-6*starShortDistortion p)*lensClosed (1/2) := by
    apply Finset.sum_le_sum
    intro p hp
    have ha := (Finset.mem_filter.mp hp).2.2
    have hb := contactStarRay_inner_le_half hX _ _ ha.1
    have hc : lensClosed (starPairDot p) ≤ (6*starPairDot p-2)*lensClosed (1/2) :=
      lensClosed_dot_chord _ ha.2.le hb
    unfold starShortDistortion
    linarith only [hc]
  rw [←Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_const,←Finset.mul_sum,
    actual_R_short_pairs_card,nsmul_eq_mul,mul_one] at H
  exact add_le_add_right H _

#print axioms star_total_short_distortion_le
#print axioms lensClosed_dot_chord
#print axioms actual_R_free_short_distortion_chord
end
end Erdos1084.PaperBUniform

