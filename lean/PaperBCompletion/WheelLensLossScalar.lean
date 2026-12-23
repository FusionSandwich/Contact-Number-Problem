import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# Selectively reused pure closed-lens calculus

The definition and pure derivative/continuity proof bodies are extracted
from the earlier PaperBLensCalculus development, with unique names
wheelLensClosed/wheelLensDensity. No measure or interval-integral closure
is imported. Identification with actual measured lenses is a later bridge.
The derivative theorem alone has a bounded 1.2M-heartbeat allowance.
-/

namespace Erdos1084.PaperBCompletion

open Set

noncomputable def wheelLensClosed (b : ℝ) : ℝ :=
  2*Real.pi-2*Real.arccos (3*b-2)-4*Real.sqrt (2/3)*
    Real.arccos (Real.sqrt (2*(1-b)/(1+b)))

noncomputable def wheelLensDensity (b : ℝ) : ℝ :=
  2*Real.sqrt (3*b-1)/(Real.sqrt 3*(1+b)*Real.sqrt (1-b))

theorem wheelLensClosed_tangent : wheelLensClosed (1/3) = 0 := by
  norm_num [wheelLensClosed]

set_option maxHeartbeats 1200000 in
theorem wheelLensClosed_hasDerivAt (b : ℝ) (hb : 1/3 < b) (hb1 : b < 1/2) :
    HasDerivAt wheelLensClosed (wheelLensDensity b) b := by
  have hp : 0 < 1+b := by linarith
  have hm : 0 < 1-b := by linarith
  have h3 : 0 < 3*b-1 := by linarith
  have hr0 : 0 < 2*(1-b)/(1+b) := div_pos (by linarith) hp
  have hr1 : 2*(1-b)/(1+b) < 1 := (div_lt_one hp).mpr (by linarith)
  let q := Real.sqrt (2*(1-b)/(1+b))
  let s := Real.sqrt (1-q^2)
  let t := Real.sqrt (1-(3*b-2)^2)
  let g := Real.sqrt (2/3)
  have hq : 0 < q := Real.sqrt_pos.mpr hr0
  have hq2 : q^2 = 2*(1-b)/(1+b) := Real.sq_sqrt hr0.le
  have hq1 : q < 1 := by nlinarith
  have hs : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hs2 : s^2 = 1-q^2 := Real.sq_sqrt (by nlinarith)
  have ht0 : 0 < 1-(3*b-2)^2 := by nlinarith
  have ht : 0 < t := Real.sqrt_pos.mpr ht0
  have ht2 : t^2 = 1-(3*b-2)^2 := Real.sq_sqrt ht0.le
  have hg : 0 < g := Real.sqrt_pos.mpr (by norm_num)
  have hg2 : g^2 = 2/3 := Real.sq_sqrt (by norm_num)
  have he2 : (g*t)^2 = ((1+b)*q*s)^2 := by
    simp only [mul_pow,hg2,ht2,hs2,hq2]
    field_simp
    ring
  have he : g*t = (1+b)*q*s := by
    have hl : 0 ≤ g*t := mul_nonneg hg.le ht.le
    have hr : 0 ≤ (1+b)*q*s := by positivity
    nlinarith
  have heg : g = (1+b)*q*s/t := (eq_div_iff ht.ne').mpr he
  have hA : 0 < Real.sqrt (1-b) := Real.sqrt_pos.mpr hm
  have hB : 0 < Real.sqrt (3*b-1) := Real.sqrt_pos.mpr h3
  have hroot : t = Real.sqrt 3*Real.sqrt (1-b)*Real.sqrt (3*b-1) := by
    have hsq : (Real.sqrt 3*Real.sqrt (1-b)*Real.sqrt (3*b-1))^2 = t^2 := by
      rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt hm.le,
        Real.sq_sqrt h3.le,ht2]
      ring
    have hnonneg : 0 ≤ Real.sqrt 3*Real.sqrt (1-b)*Real.sqrt (3*b-1) := by positivity
    nlinarith
  have hNum : HasDerivAt (fun x : ℝ => 2*(1-x)) (-2) b := by
    simpa only [Pi.sub_apply,id_eq,zero_sub,show (2:ℝ)*(-1) = -2 by norm_num] using!
      (((hasDerivAt_const b (1:ℝ)).sub (hasDerivAt_id b)).const_mul 2)
  have hDen : HasDerivAt (fun x : ℝ => 1+x) 1 b := by
    simpa only [Pi.add_apply,id_eq,zero_add] using! (hasDerivAt_const b (1:ℝ)).add (hasDerivAt_id b)
  have hratio : HasDerivAt (fun x : ℝ => 2*(1-x)/(1+x)) (-4/(1+b)^2) b := by
    have h := hNum.fun_div hDen hp.ne'
    have hRate : ((-2:ℝ)*(1+b)-2*(1-b)*1)/(1+b)^2 = -4/(1+b)^2 := by ring
    exact hRate ▸ h
  have hqder := (Real.hasDerivAt_sqrt hr0.ne').comp b hratio
  have hdelta := (Real.hasDerivAt_arccos (by linarith : q ≠ -1) (ne_of_lt hq1)).comp b hqder
  have hbeta := (Real.hasDerivAt_arccos (by linarith : 3*b-2 ≠ -1)
    (by linarith : 3*b-2 ≠ 1)).comp b (((hasDerivAt_id b).const_mul 3).sub_const 2)
  have H := ((hasDerivAt_const b (2*Real.pi)).sub (hbeta.const_mul 2)).sub (hdelta.const_mul (4*g))
  have hraw : (0-2*(-(1/t)*3))-4*g*(-(1/s)*(1/(2*q)*(-4/(1+b)^2))) = wheelLensDensity b := by
    calc
      _ = 6/t-8*g/(q*(1+b)^2*s) := by field_simp; ring
      _ = 2*(3*b-1)/((1+b)*t) := by rw [heg]; field_simp; ring
      _ = wheelLensDensity b := by
        rw [hroot]
        unfold wheelLensDensity
        calc
          _ = 2*(Real.sqrt (3*b-1))^2/((1+b)*(Real.sqrt 3*Real.sqrt (1-b)*Real.sqrt (3*b-1))) := by
            rw [Real.sq_sqrt h3.le]
          _ = _ := by
            have hC : 0 < Real.sqrt (3:ℝ) := by positivity
            field_simp [hp.ne', hA.ne', hB.ne', hC.ne'] <;> ring
  rw [← hraw]
  simpa only [wheelLensClosed,Pi.sub_apply,Function.comp_apply,q,s,t,g,mul_one,id_eq] using! H

theorem wheelLensClosed_continuousOn : ContinuousOn wheelLensClosed (Icc (1/3 : ℝ) (1/2)) := by
  intro b hb
  have hp : (1 : ℝ)+b ≠ 0 := by linarith [hb.1]
  have hr : ContinuousAt (fun x : ℝ => 2*(1-x)/(1+x)) b :=
    (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div
      (continuousAt_const.add continuousAt_id) hp
  have ha : ContinuousAt (fun x : ℝ => 3*x-2) b :=
    (continuousAt_const.mul continuousAt_id).sub continuousAt_const
  exact ((continuousAt_const.sub (continuousAt_const.mul (Real.continuous_arccos.continuousAt.comp ha))).sub
    (continuousAt_const.mul (Real.continuous_arccos.continuousAt.comp hr.sqrt))).continuousWithinAt

theorem wheelLensDensity_continuousOn : ContinuousOn wheelLensDensity (Icc (1/3 : ℝ) (1/2)) := by
  intro b hb
  have hb0 : 0 ≤ b := by linarith [hb.1]
  have hm : 0 < 1-b := by linarith [hb.2]
  have hd : Real.sqrt 3*(1+b)*Real.sqrt (1-b) ≠ 0 := by positivity
  have hn : ContinuousAt (fun x : ℝ => 2*Real.sqrt (3*x-1)) b :=
    continuousAt_const.mul ((continuousAt_const.mul continuousAt_id).sub continuousAt_const).sqrt
  have hden : ContinuousAt (fun x : ℝ => Real.sqrt 3*(1+x)*Real.sqrt (1-x)) b :=
    (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).mul
      (continuousAt_const.sub continuousAt_id).sqrt
  exact (hn.div hden hd).continuousWithinAt


#print axioms wheelLensClosed_hasDerivAt
#print axioms wheelLensClosed_continuousOn
#print axioms wheelLensDensity_continuousOn

end Erdos1084.PaperBCompletion
