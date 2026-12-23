import Chain3D.PaperBLensEvaluation
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! Continuous scalar convexity used by the facial certificate.
Actual face topology, area/perimeter admission and all row checks remain separate. -/
namespace Erdos1084.Chain3D.PaperB
open Set

noncomputable def sphericalPerimeterProfile (P A : ℝ) : ℝ := Real.sqrt (A*(P-A))

theorem spherical_quadratic_concave (P : ℝ) :
    ConcaveOn ℝ (Icc 0 P) (fun A : ℝ => A*(P-A)) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  have he : (a*x+b*y)*(P-(a*x+b*y))-(a*(x*(P-x))+b*(y*(P-y))) = a*b*(x-y)^2 := by
    rw [show b = 1-a by linarith]
    ring
  have H := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x-y))
  linarith

theorem sphericalPerimeterProfile_concave (P : ℝ) :
    ConcaveOn ℝ (Icc 0 P) (sphericalPerimeterProfile P) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb hab
  have hx0 : 0 ≤ x*(P-x) := mul_nonneg hx.1 (by linarith [hx.2])
  have hy0 : 0 ≤ y*(P-y) := mul_nonneg hy.1 (by linarith [hy.2])
  have H := Real.strictConcaveOn_sqrt.concaveOn.2 hx0 hy0 ha hb hab
  have H' := (spherical_quadratic_concave P).2 hx hy ha hb hab
  exact H.trans (Real.sqrt_le_sqrt H')

/-- Covers the curved face price and the positive hole branch. It does NOT
assert convexity across a piecewise perimeter-floor transition. -/
theorem affine_sub_perimeter_convex (P a b k : ℝ) (hk : 0 ≤ k) :
    ConvexOn ℝ (Icc 0 P) (fun A => a*A+b-k*sphericalPerimeterProfile P A) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy u v hu hv huv
  have H := (sphericalPerimeterProfile_concave P).2 hx hy hu hv huv
  simp only [smul_eq_mul] at H ⊢
  have H' := mul_le_mul_of_nonneg_left H hk
  have he : a*(u*x+v*y)+b = u*(a*x+b)+v*(a*y+b) := by rw [show v=1-u by linarith]; ring
  nlinarith

/-- Both actual analytic formulas have this convex scalar form. -/
theorem hole_positive_branch_convex (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ Real.pi) :
    ConvexOn ℝ (Icc 0 (4*Real.pi)) (fun A =>
      2*Real.pi-(2*Real.pi-A)*Real.cos ε-
        sphericalPerimeterProfile (4*Real.pi) A*Real.sin ε) := by
  have H := affine_sub_perimeter_convex (4*Real.pi) (Real.cos ε)
    (2*Real.pi*(1-Real.cos ε)) (Real.sin ε) (Real.sin_nonneg_of_nonneg_of_le_pi hε hε1)
  convert H using 1
  funext A
  ring

theorem face_curved_price_convex (γ C lam : ℝ) (hlam : 0 ≤ lam) :
    ConvexOn ℝ (Icc 0 (4*Real.pi))
      (fun A => γ*A+C-lam*Real.sqrt (A*(4*Real.pi-A))) :=
  affine_sub_perimeter_convex (4*Real.pi) γ C lam hlam

/-- Every admitted scalar interval is bounded by its endpoint values.
This licenses endpoint reduction within each certified piece, not across pieces. -/
theorem facial_scalar_endpoint_bound (f : ℝ → ℝ) (l u A : ℝ)
    (hf : ConvexOn ℝ (Icc l u) f) (hA : A ∈ Icc l u) :
    f A ≤ max (f l) (f u) := by
  by_cases he : l=u
  · have ha : A=l := by linarith [hA.1,hA.2]
    simp [ha,he]
  have hd : 0 < u-l := by have := hA.1.trans hA.2; exact sub_pos.mpr (lt_of_le_of_ne this he)
  let a := (u-A)/(u-l)
  let b := (A-l)/(u-l)
  have ha : 0 ≤ a := div_nonneg (by linarith [hA.2]) hd.le
  have hb : 0 ≤ b := div_nonneg (by linarith [hA.1]) hd.le
  have hab : a+b=1 := by dsimp [a,b]; rw [← add_div]; convert div_self hd.ne' using 1; congr 1; ring
  have haD : a*(u-l)=u-A := div_mul_cancel₀ _ hd.ne'
  have hpt : a*l+b*u=A := by
    have H := congrArg (fun z : ℝ => z*u) hab
    beta_reduce at H
    nlinarith only [H,haD]
  have H := hf.2 (show l ∈ Icc l u from ⟨le_rfl,hA.1.trans hA.2⟩)
    (show u ∈ Icc l u from ⟨hA.1.trans hA.2,le_rfl⟩) ha hb hab
  change f (a*l+b*u) ≤ a*f l+b*f u at H
  rw [hpt] at H
  have Hl := mul_le_mul_of_nonneg_left (le_max_left (f l) (f u)) ha
  have Hu := mul_le_mul_of_nonneg_left (le_max_right (f l) (f u)) hb
  have Hconst := congrArg (fun z : ℝ => z*max (f l) (f u)) hab
  beta_reduce at Hconst
  nlinarith [Hconst]
/-- A two-face transfer preserves the SAME total area budget and remains
inside both admitted scalar pieces. -/
theorem coupled_face_price_convex (f g : ℝ → ℝ) (l₁ u₁ l₂ u₂ B : ℝ)
    (hf : ConvexOn ℝ (Icc l₁ u₁) f) (hg : ConvexOn ℝ (Icc l₂ u₂) g) :
    ConvexOn ℝ (Icc (max l₁ (B-u₂)) (min u₁ (B-l₂))) (fun x => f x+g (B-x)) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb hab
  have hx₁ : x ∈ Icc l₁ u₁ := ⟨(le_max_left _ _).trans hx.1,hx.2.trans (min_le_left _ _)⟩
  have hy₁ : y ∈ Icc l₁ u₁ := ⟨(le_max_left _ _).trans hy.1,hy.2.trans (min_le_left _ _)⟩
  have hx₂ : B-x ∈ Icc l₂ u₂ := by
    have H := (le_max_right l₁ (B-u₂)).trans hx.1
    have H' := hx.2.trans (min_le_right u₁ (B-l₂))
    constructor <;> linarith
  have hy₂ : B-y ∈ Icc l₂ u₂ := by
    have H := (le_max_right l₁ (B-u₂)).trans hy.1
    have H' := hy.2.trans (min_le_right u₁ (B-l₂))
    constructor <;> linarith
  have Hf := hf.2 hx₁ hy₁ ha hb hab
  have Hg := hg.2 hx₂ hy₂ ha hb hab
  have he : a*(B-x)+b*(B-y)=B-(a*x+b*y) := by rw [show b=1-a by linarith]; ring
  simp only [smul_eq_mul] at Hf Hg ⊢
  rw [he] at Hg
  linarith

theorem coupled_face_price_endpoint (f g : ℝ → ℝ) (l₁ u₁ l₂ u₂ B x : ℝ)
    (hf : ConvexOn ℝ (Icc l₁ u₁) f) (hg : ConvexOn ℝ (Icc l₂ u₂) g)
    (hx : x ∈ Icc l₁ u₁) (hx' : B-x ∈ Icc l₂ u₂) :
    f x+g (B-x) ≤ max
      (f (max l₁ (B-u₂))+g (B-max l₁ (B-u₂)))
      (f (min u₁ (B-l₂))+g (B-min u₁ (B-l₂))) := by
  apply facial_scalar_endpoint_bound (fun t => f t+g (B-t)) _ _ x
    (coupled_face_price_convex f g l₁ u₁ l₂ u₂ B hf hg)
  exact ⟨max_le hx.1 (by linarith [hx'.2]),le_min hx.2 (by linarith [hx'.1])⟩
noncomputable def holeThreshold (ε : ℝ) : ℝ := 2*Real.pi*(1-Real.cos ε)
noncomputable def holeBranch (ε A : ℝ) : ℝ :=
  2*Real.pi-(2*Real.pi-A)*Real.cos ε-sphericalPerimeterProfile (4*Real.pi) A*Real.sin ε
noncomputable def holePhi (ε A : ℝ) : ℝ := if A ≤ holeThreshold ε then 0 else holeBranch ε A

theorem holeBranch_hasDerivAt (ε A : ℝ) (hA : 0 < A) (hA1 : A < 4*Real.pi) :
    HasDerivAt (holeBranch ε)
      (Real.cos ε-(2*Real.pi-A)/sphericalPerimeterProfile (4*Real.pi) A*Real.sin ε) A := by
  have hp : 0 < A*(4*Real.pi-A) := mul_pos hA (by linarith)
  have hd := (hasDerivAt_id A).mul ((hasDerivAt_const A (4*Real.pi)).sub (hasDerivAt_id A))
  have hroot := (Real.hasDerivAt_sqrt hp.ne').comp A hd
  have H := ((hasDerivAt_const A (2*Real.pi)).sub
    (((hasDerivAt_const A (2*Real.pi)).sub (hasDerivAt_id A)).mul_const (Real.cos ε))).sub
    (hroot.mul_const (Real.sin ε))
  refine H.congr_deriv ?_
  dsimp [sphericalPerimeterProfile]
  ring

theorem holeBranch_deriv_nonneg (ε A : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ Real.pi/2)
    (hA : 0 < A) (hA1 : A < 4*Real.pi) (hT : holeThreshold ε ≤ A) :
    0 ≤ Real.cos ε-(2*Real.pi-A)/sphericalPerimeterProfile (4*Real.pi) A*Real.sin ε := by
  have hc : 0 ≤ Real.cos ε := Real.cos_nonneg_of_mem_Icc ⟨by linarith,hε1⟩
  have hs : 0 ≤ Real.sin ε := Real.sin_nonneg_of_nonneg_of_le_pi hε (by linarith [Real.pi_pos])
  let u := 2*Real.pi-A
  let H := sphericalPerimeterProfile (4*Real.pi) A
  have hH : 0 < H := Real.sqrt_pos.mpr (mul_pos hA (by linarith))
  have hH2 : H^2 = A*(4*Real.pi-A) := Real.sq_sqrt (mul_nonneg hA.le (by linarith [hA1]))
  have hu : u ≤ 2*Real.pi*Real.cos ε := by dsimp [u]; unfold holeThreshold at hT; linarith
  have htarget : 0 ≤ Real.cos ε*H-u*Real.sin ε := by
    by_cases hu0 : 0 ≤ u
    · have he : (Real.cos ε*H)^2-(u*Real.sin ε)^2 =
          (2*Real.pi*Real.cos ε)^2-u^2 := by
        have ht := Real.cos_sq_add_sin_sq ε
        have hquad : H^2+u^2 = (2*Real.pi)^2 := by dsimp [u]; nlinarith [hH2]
        calc
          _ = (Real.cos ε)^2*(H^2+u^2)-u^2*((Real.cos ε)^2+(Real.sin ε)^2) := by ring
          _ = _ := by rw [hquad,ht]; ring
      have hsq := pow_le_pow_left₀ hu0 hu 2
      have hp := mul_nonneg hc hH.le
      have hp' := mul_nonneg hu0 hs
      nlinarith
    · have H' := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hu0) hs
      exact sub_nonneg.mpr (H'.trans (mul_nonneg hc hH.le))
  have H' := div_nonneg htarget hH.le
  have he : (Real.cos ε*H-u*Real.sin ε)/H = Real.cos ε-u/H*Real.sin ε := by
    field_simp [hH.ne']
  rw [he] at H'
  exact H' 

theorem holeBranch_threshold_zero (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ Real.pi/2) :
    holeBranch ε (holeThreshold ε) = 0 := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hε (by linarith [Real.pi_pos])
  have ht := Real.cos_sq_add_sin_sq ε
  have hr : sphericalPerimeterProfile (4*Real.pi) (holeThreshold ε) = 2*Real.pi*Real.sin ε := by
    have he : (holeThreshold ε)*(4*Real.pi-holeThreshold ε) = (2*Real.pi*Real.sin ε)^2 := by
      unfold holeThreshold
      have H := congrArg (fun x : ℝ => (2*Real.pi)^2*x) ht
      beta_reduce at H
      nlinarith only [H]
    unfold sphericalPerimeterProfile
    rw [he,Real.sqrt_sq (by positivity)]
  unfold holeBranch
  rw [hr]
  unfold holeThreshold
  have H := congrArg (fun x : ℝ => 2*Real.pi*x) ht
  beta_reduce at H
  nlinarith only [H]

theorem holeBranch_monotone (ε U : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ Real.pi/2)
    (hU : U < 4*Real.pi) : MonotoneOn (holeBranch ε) (Icc (holeThreshold ε) U) := by
  have hT : 0 ≤ holeThreshold ε := mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one ε))
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (by unfold holeBranch sphericalPerimeterProfile; fun_prop)
  · rw [interior_Icc]
    intro A hA
    exact (holeBranch_hasDerivAt ε A (by linarith [hA.1]) (hA.2.trans hU)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro A hA
    rw [(holeBranch_hasDerivAt ε A (by linarith [hA.1]) (hA.2.trans hU)).deriv]
    exact holeBranch_deriv_nonneg ε A hε hε1 (by linarith [hA.1]) (hA.2.trans hU) hA.1.le

theorem holePhi_convex (ε U : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ Real.pi/2)
    (hTU : holeThreshold ε ≤ U) (hU : U < 4*Real.pi) :
    ConvexOn ℝ (Icc 0 U) (holePhi ε) := by
  have hT : 0 ≤ holeThreshold ε := mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one ε))
  have himage : (fun A => max (holeThreshold ε) A) '' Icc 0 U = Icc (holeThreshold ε) U := by
    ext A
    constructor
    · rintro ⟨B,hB,rfl⟩
      exact ⟨le_max_left _ _,max_le hTU hB.2⟩
    · intro hA
      exact ⟨A,⟨hT.trans hA.1,hA.2⟩,max_eq_right hA.1⟩
  have hg : ConvexOn ℝ (Icc (holeThreshold ε) U) (holeBranch ε) :=
    (hole_positive_branch_convex ε hε (by linarith [Real.pi_pos])).subset
      (by intro A hA; exact ⟨hT.trans hA.1,hA.2.trans hU.le⟩) (convex_Icc _ _)
  have hm : ConvexOn ℝ (Icc 0 U) (fun A => max (holeThreshold ε) A) :=
    (convexOn_const (holeThreshold ε) (convex_Icc _ _)).sup (convexOn_id (convex_Icc _ _))
  have hg' : ConvexOn ℝ ((fun A => max (holeThreshold ε) A) '' Icc 0 U) (holeBranch ε) := by
    rw [himage]
    exact hg
  have hmono : MonotoneOn (holeBranch ε) ((fun A => max (holeThreshold ε) A) '' Icc 0 U) := by
    rw [himage]
    exact holeBranch_monotone ε U hε hε1 hU
  have H := hg'.comp hm hmono
  convert H using 1
  funext A
  change (if A ≤ holeThreshold ε then 0 else holeBranch ε A) =
    holeBranch ε (max (holeThreshold ε) A)
  by_cases hA : A ≤ holeThreshold ε
  · rw [if_pos hA,max_eq_left hA,holeBranch_threshold_zero ε hε hε1]
  · rw [if_neg hA,max_eq_right (le_of_not_ge hA)]
theorem holePhi_eq_clamp (ε A : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ Real.pi/2) :
    holePhi ε A = holeBranch ε (max (holeThreshold ε) A) := by
  unfold holePhi
  by_cases hA : A ≤ holeThreshold ε
  · rw [if_pos hA,max_eq_left hA,holeBranch_threshold_zero ε hε hε1]
  · rw [if_neg hA,max_eq_right (le_of_not_ge hA)]

theorem holePhi_monotone (ε U : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ Real.pi/2)
    (hTU : holeThreshold ε ≤ U) (hU : U < 4*Real.pi) : MonotoneOn (holePhi ε) (Icc 0 U) := by
  intro A hA B hB hAB
  rw [holePhi_eq_clamp ε A hε hε1,holePhi_eq_clamp ε B hε hε1]
  exact holeBranch_monotone ε U hε hε1 hU
    ⟨le_max_left _ _,max_le hTU hA.2⟩ ⟨le_max_left _ _,max_le hTU hB.2⟩
    (max_le_max_left _ hAB)

/-- The actual scalar hole function composes with a convex admitted face
piece. The range premise remains explicit and must be checked for each row. -/
theorem holePhi_comp_convex (ε U l u : ℝ) (f : ℝ → ℝ)
    (hε : 0 ≤ ε) (hε1 : ε ≤ Real.pi/2) (hTU : holeThreshold ε ≤ U) (hU : U < 4*Real.pi)
    (hf : ConvexOn ℝ (Icc l u) f) (hrange : MapsTo f (Icc l u) (Icc 0 U)) :
    ConvexOn ℝ (Icc l u) (fun A => holePhi ε (f A)) := by
  refine ⟨hf.1,?_⟩
  intro x hx y hy a b ha hb hab
  have Hf := hf.2 hx hy ha hb hab
  have H := holePhi_monotone ε U hε hε1 hTU hU
    (hrange (hf.1 hx hy ha hb hab))
    ((convex_Icc (0 : ℝ) U) (hrange hx) (hrange hy) ha hb hab) Hf
  exact H.trans ((holePhi_convex ε U hε hε1 hTU hU).2 (hrange hx) (hrange hy) ha hb hab)

/-- A jointly admitted two-face budget can be reduced to its endpoints even
AFTER applying the nonlinear hole function to both face prices. -/
theorem coupled_hole_price_endpoint (ε U l₁ u₁ l₂ u₂ B x : ℝ) (f g : ℝ → ℝ)
    (hε : 0 ≤ ε) (hε1 : ε ≤ Real.pi/2) (hTU : holeThreshold ε ≤ U) (hU : U < 4*Real.pi)
    (hf : ConvexOn ℝ (Icc l₁ u₁) f) (hg : ConvexOn ℝ (Icc l₂ u₂) g)
    (hfr : MapsTo f (Icc l₁ u₁) (Icc 0 U)) (hgr : MapsTo g (Icc l₂ u₂) (Icc 0 U))
    (hx : x ∈ Icc l₁ u₁) (hx' : B-x ∈ Icc l₂ u₂) :
    holePhi ε (f x)+holePhi ε (g (B-x)) ≤ max
      (holePhi ε (f (max l₁ (B-u₂)))+holePhi ε (g (B-max l₁ (B-u₂))))
      (holePhi ε (f (min u₁ (B-l₂)))+holePhi ε (g (B-min u₁ (B-l₂)))) := by
  exact coupled_face_price_endpoint _ _ l₁ u₁ l₂ u₂ B x
    (holePhi_comp_convex ε U l₁ u₁ f hε hε1 hTU hU hf hfr)
    (holePhi_comp_convex ε U l₂ u₂ g hε hε1 hTU hU hg hgr) hx hx'

#print axioms holePhi_convex
#print axioms holePhi_monotone
#print axioms coupled_hole_price_endpoint
end Erdos1084.Chain3D.PaperB
