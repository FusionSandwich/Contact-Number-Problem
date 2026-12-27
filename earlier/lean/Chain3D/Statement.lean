import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The three-dimensional target, stated about actual point sets

`f₃(N)` is the largest number of unit-distance pairs among `N` points of `ℝ³` with all distances
`≥ 1`. The sharp conjecture is `liminf (6N − f₃(N)) / N^{2/3} = 6∛2`. Its lower-bound half is
equivalent to `SharpLowerBound3D` below: every large unit-separated `X` has
`6|X| − E(X) ≥ (6∛2 − ε)|X|^{2/3}`. The matching FCC construction (the upper-bound half) is
prior art and is not restated here.

Nothing in this file is assumed. These are plain definitions.
-/

namespace Erdos1084.Chain3D

/-- Points of `ℝ³` with the Euclidean distance. -/
abbrev Pt := EuclideanSpace ℝ (Fin 3)

/-- Distinct points are at distance at least `1`. -/
def UnitSeparated (X : Finset Pt) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y

open Classical in
/-- Ordered pairs at distance exactly `1`. Each contact is counted twice. -/
noncomputable def orderedContacts (X : Finset Pt) : ℕ :=
  ((X ×ˢ X).filter (fun p => dist p.1 p.2 = 1)).card

/-- The contact deficit `D(X) = 6|X| − E(X)`, where `E(X)` is the number of unordered
unit-distance pairs (half the ordered count). -/
noncomputable def deficit (X : Finset Pt) : ℝ :=
  6 * (X.card : ℝ) - (orderedContacts X : ℝ) / 2

/-- The sharp constant `c* = 6·2^{1/3} ≈ 7.5595`. -/
noncomputable def cStar : ℝ := 6 * (2 : ℝ) ^ ((1 : ℝ) / 3)

/-- `D ≥ (κ − ε)|X|^{2/3}` for all large unit-separated sets, for every `ε > 0`.
`DeficitLowerBound κ` is exactly `liminf (6N − f₃(N))/N^{2/3} ≥ κ`. -/
def DeficitLowerBound (κ : ℝ) : Prop :=
  ∀ ε > 0, ∃ N₀ : ℕ, ∀ X : Finset Pt, UnitSeparated X → N₀ ≤ X.card →
    (κ - ε) * (X.card : ℝ) ^ ((2 : ℝ) / 3) ≤ deficit X

/-- **The target.** The lower-bound half of the sharp 3D conjecture. -/
def SharpLowerBound3D : Prop := DeficitLowerBound cStar

/-- A lower bound for a larger constant implies the bound for a smaller one. This is the whole
`ε`–`N` step of the assembly (S5). -/
theorem DeficitLowerBound.mono {κ κ' : ℝ} (h : DeficitLowerBound κ) (hle : κ' ≤ κ) :
    DeficitLowerBound κ' := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := h ε hε
  refine ⟨N₀, fun X hX hN => le_trans ?_ (hN₀ X hX hN)⟩
  have hpow : 0 ≤ (X.card : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact mul_le_mul_of_nonneg_right (by linarith) hpow

end Erdos1084.Chain3D
