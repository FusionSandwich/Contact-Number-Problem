import Chain3D.PaperBFaceScalar

/-! Shared-budget endpoint certificates. These scalar theorems do not assert
that an actual protected residual supplies the required facial decomposition. -/
namespace Erdos1084.Chain3D.PaperB
open Set

/-- A convex piece is below any affine function which pays both endpoints. -/
theorem face_affine_certificate (f : ℝ → ℝ) (l u A q c : ℝ)
    (hf : ConvexOn ℝ (Icc l u) f) (hA : A ∈ Icc l u)
    (hl : f l ≤ q*l+c) (hu : f u ≤ q*u+c) : f A ≤ q*A+c := by
  have hsub : ConvexOn ℝ (Icc l u) (fun t => f t-q*t-c) := by
    refine ⟨hf.1, ?_⟩
    intro x hx y hy a b ha hb hab
    have H := hf.2 hx hy ha hb hab
    simp only [smul_eq_mul] at H ⊢
    have he : q*(a*x+b*y)+c = a*(q*x+c)+b*(q*y+c) := by
      rw [show b=1-a by linarith]
      ring
    linarith
  have H := facial_scalar_endpoint_bound _ l u A hsub hA
  have hm : max (f l-q*l-c) (f u-q*u-c) ≤ 0 := max_le (by linarith) (by linarith)
  linarith

/-- ONE nonnegative multiplier pays all faces from ONE shared upper budget.
No monotonicity of the individual face prices is assumed; slack corners are paid too. -/
theorem shared_budget_endpoint_certificate {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (l u A c : ι → ℝ) (q budget target : ℝ)
    (hq : 0 ≤ q) (hbudget : (∑ i ∈ s, A i) ≤ budget)
    (hf : ∀ i ∈ s, ConvexOn ℝ (Icc (l i) (u i)) (f i))
    (hA : ∀ i ∈ s, A i ∈ Icc (l i) (u i))
    (hl : ∀ i ∈ s, f i (l i) ≤ q*l i+c i)
    (hu : ∀ i ∈ s, f i (u i) ≤ q*u i+c i)
    (htarget : q*budget+(∑ i ∈ s, c i) ≤ target) :
    (∑ i ∈ s, f i (A i)) ≤ target := by
  calc
    _ ≤ ∑ i ∈ s, (q*A i+c i) := Finset.sum_le_sum (fun i hi =>
      face_affine_certificate _ _ _ _ _ _ (hf i hi) (hA i hi) (hl i hi) (hu i hi))
    _ = q*(∑ i ∈ s, A i)+(∑ i ∈ s, c i) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ q*budget+(∑ i ∈ s, c i) := by gcongr
    _ ≤ target := htarget

/-- Clipping the inner face envelope removes an unnecessary nonnegative
image premise. Only upper endpoint bounds and convexity remain. -/
theorem holePhi_comp_clipped_convex (ε U l u : ℝ) (f : ℝ → ℝ)
    (hε : 0 ≤ ε) (hε1 : ε ≤ Real.pi/2) (hTU : holeThreshold ε ≤ U)
    (hU : U < 4*Real.pi) (hU0 : 0 ≤ U)
    (hf : ConvexOn ℝ (Icc l u) f) (hl : f l ≤ U) (hu : f u ≤ U) :
    ConvexOn ℝ (Icc l u) (fun A => holePhi ε (max 0 (f A))) := by
  have hc : ConvexOn ℝ (Icc l u) (fun A => max 0 (f A)) :=
    (convexOn_const 0 (convex_Icc _ _)).sup hf
  apply holePhi_comp_convex ε U l u _ hε hε1 hTU hU hc
  intro A hA
  refine ⟨le_max_left _ _, max_le hU0 ?_⟩
  exact (facial_scalar_endpoint_bound f l u A hf hA).trans (max_le hl hu)

/-- The actual clipped hole is unchanged by clipping negative input to zero. -/
theorem holePhi_clip_zero (ε A : ℝ) : holePhi ε (max 0 A) = holePhi ε A := by
  have hT : 0 ≤ holeThreshold ε := mul_nonneg (by positivity)
    (sub_nonneg.mpr (Real.cos_le_one ε))
  by_cases hA : 0 ≤ A
  · rw [max_eq_right hA]
  · have hA0 : A ≤ 0 := le_of_not_ge hA
    simp [max_eq_left hA0, holePhi, hT, hA0.trans hT]

/-- Both the affine and curved formulas are upper envelopes of the coupled
price on their ENTIRE domain. A covering split can use rational endpoints;
it need not identify the transcendental perimeter transition exactly. -/
theorem face_coupled_envelopes (γ C lam mt ms A : ℝ) (hlam : 0 ≤ lam) :
    γ*A+C+lam*(mt-max ms (sphericalPerimeterProfile (4*Real.pi) A)) ≤
      γ*A+C+lam*(mt-ms) ∧
    γ*A+C+lam*(mt-max ms (sphericalPerimeterProfile (4*Real.pi) A)) ≤
      γ*A+C+lam*mt-lam*sphericalPerimeterProfile (4*Real.pi) A := by
  have H := mul_le_mul_of_nonneg_left (le_max_left ms
    (sphericalPerimeterProfile (4*Real.pi) A)) hlam
  have H' := mul_le_mul_of_nonneg_left (le_max_right ms
    (sphericalPerimeterProfile (4*Real.pi) A)) hlam
  constructor <;> nlinarith

/-- Explicit coverage, including the transition itself. -/
theorem rational_face_piece_coverage (l u cut A : ℝ) (hA : A ∈ Icc l u) :
    A ∈ Icc l (min cut u) ∨ A ∈ Icc (max l cut) u := by
  by_cases hc : A ≤ cut
  · exact Or.inl ⟨hA.1, le_min hc hA.2⟩
  · exact Or.inr ⟨max_le hA.1 (le_of_not_ge hc), hA.2⟩

/-- Endpoint image checks suffice for the actual hole composition, even
when the analytic face envelope is negative at an artificial box endpoint. -/
theorem hole_face_affine_certificate (ε U l u A q c : ℝ) (f : ℝ → ℝ)
    (hε : 0 ≤ ε) (hε1 : ε ≤ Real.pi/2) (hTU : holeThreshold ε ≤ U)
    (hU : U < 4*Real.pi) (hU0 : 0 ≤ U)
    (hf : ConvexOn ℝ (Icc l u) f) (hlU : f l ≤ U) (huU : f u ≤ U)
    (hA : A ∈ Icc l u)
    (hl : holePhi ε (f l) ≤ q*l+c) (hu : holePhi ε (f u) ≤ q*u+c) :
    holePhi ε (f A) ≤ q*A+c := by
  have H := face_affine_certificate _ l u A q c
    (holePhi_comp_clipped_convex ε U l u f hε hε1 hTU hU hU0 hf hlU huU)
    hA (by simpa only [holePhi_clip_zero] using hl)
    (by simpa only [holePhi_clip_zero] using hu)
  simpa only [holePhi_clip_zero] using H


#print axioms shared_budget_endpoint_certificate
#print axioms hole_face_affine_certificate
end Erdos1084.Chain3D.PaperB
