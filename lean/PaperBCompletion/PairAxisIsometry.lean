import Chain3D.Statement
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reused actual pair-axis isometry

The two theorems below are extracted with unchanged statements and proofs
from recovered Chain3D/PaperBLensIntegral.lean, lines 192--198 and 221--242.
They apply to EVERY pair product b in [-1,1], including long diagonals.
No measure/integration proof closure is imported.

Mathlib supplies the Euclidean norm-square identity and the reflections.
-/

open scoped RealInnerProductSpace

local notation "!₂[" a "," b "," c "]" =>
  (Equiv.symm (WithLp.equiv 2 (Fin 3 → ℝ)) ![a,b,c])

namespace Erdos1084.Chain3D.PaperB

theorem paper_lens_axis_norm_one (b : ℝ) (hb : -1 ≤ b) (hb1 : b ≤ 1) :
    ‖(!₂[b,Real.sqrt (1-b^2),0] : Pt)‖ = 1 := by
  have hs : 0 ≤ 1-b^2 := by nlinarith
  have hz := Real.sq_sqrt hs
  have hn := EuclideanSpace.real_norm_sq_eq (!₂[b,Real.sqrt (1-b^2),0] : Pt)
  rw [Fin.sum_univ_three] at hn
  change ‖(!₂[b,Real.sqrt (1-b^2),0] : Pt)‖^2 =
    b^2+(Real.sqrt (1-b^2))^2+(0:ℝ)^2 at hn
  nlinarith only [hn,hz,norm_nonneg (!₂[b,Real.sqrt (1-b^2),0] : Pt)]

theorem exists_pair_axis_isometry (u v : Pt) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (b : ℝ) (hb : -1 ≤ b) (hb1 : b ≤ 1) (hi : ⟪u,v⟫ = b) :
    ∃ e : Pt ≃ₗᵢ[ℝ] Pt, e (EuclideanSpace.single 0 1) = u ∧
      e (!₂[b,Real.sqrt (1-b^2),0]) = v := by
  let a : Pt := EuclideanSpace.single 0 1
  let w : Pt := !₂[b,Real.sqrt (1-b^2),0]
  have ha : ‖a‖ = 1 := by simp [a]
  have hw : ‖w‖ = 1 := paper_lens_axis_norm_one b hb hb1
  let f : Pt ≃ₗᵢ[ℝ] Pt := (ℝ ∙ (a-u))ᗮ.reflection
  have hfa : f a = u := Submodule.reflection_sub (ha.trans hu.symm)
  have hfu : ⟪f w,u⟫ = b := by
    rw [← hfa,f.inner_map_map]
    simp [a,w,EuclideanSpace.inner_single_right]
  let g : Pt ≃ₗᵢ[ℝ] Pt := (ℝ ∙ (f w-v))ᗮ.reflection
  have hgw : g (f w) = v := Submodule.reflection_sub ((f.norm_map w).trans (hw.trans hv.symm))
  have hgu : g u = u := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    have hf : ⟪u,f w⟫ = b := (real_inner_comm (f w) u).trans hfu
    rw [inner_sub_right,hf,hi]
    ring
  exact ⟨f.trans g,by change g (f a) = u; rw [hfa,hgu],hgw⟩

#print axioms paper_lens_axis_norm_one
#print axioms exists_pair_axis_isometry

end Erdos1084.Chain3D.PaperB
