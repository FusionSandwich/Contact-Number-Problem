import PaperBCompletion.ActualFiveFanClosure
import PaperBCompletion.ActualSortedWheelEligible
import PaperBUniform.IntermediateCapAccounting
import PaperBUniform.ExactWheelAnchorCensus

/-! Pair products and positive cyclic gaps in the actual tangent frame of a
five-neighbour hub. A two-step rim diagonal crosses two gaps in one direction
and three in the other, which makes its intermediate lens vanish. -/
namespace Erdos1084.PaperBUniform

open Classical BigOperators Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 900000

def sortedWheelBearing {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u : ContactStarVertex X o) (hdeg : Fintype.card (ActualShortNeighbor u) = 5) (i : Fin 5) : ℝ :=
  orientedIncidentAngle u (actualFiveNeighborEquiv hX u hdeg i)

def sortedWheelRay {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u : ContactStarVertex X o) (hdeg : Fintype.card (ActualShortNeighbor u) = 5) (i : Fin 5) : Pt :=
  contactStarRay (actualFiveNeighborEquiv hX u hdeg i).val

theorem sorted_wheel_bearing_strictMono {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u : ContactStarVertex X o) (hdeg : Fintype.card (ActualShortNeighbor u) = 5) :
    StrictMono (sortedWheelBearing hX u hdeg) := by
  intro i j hij
  unfold sortedWheelBearing
  rw [actualFiveNeighborEquiv_angle,actualFiveNeighborEquiv_angle]
  exact ((orientedIncidentAngleSet u).orderEmbOfFin
    (actualFiveAngleSet_card hX u hdeg)).strictMono hij

theorem actual_neighbor_dot_from_bearing {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u : ContactStarVertex X o) (v w : ActualShortNeighbor u) :
    let a := ⟪contactStarRay u,contactStarRay v.val⟫
    let b := ⟪contactStarRay u,contactStarRay w.val⟫
    ⟪contactStarRay v.val,contactStarRay w.val⟫ = a*b +
      (Real.sqrt (1-a^2)*Real.sqrt (1-b^2)) *
        Real.cos (orientedIncidentAngle u w-orientedIncidentAngle u v) := by
  let p := contactStarRay u
  let q := contactStarRay v.val
  let r := contactStarRay w.val
  have hp : ‖p‖ = 1 := contactStarRay_norm _
  have hq : ‖q‖ = 1 := contactStarRay_norm _
  have hr : ‖r‖ = 1 := contactStarRay_norm _
  have H := actualNeighbor_argument_cos hX u v w
  have J := orientedTangentComplex_inner p (rayPoint (shortTangent p q))
    (rayPoint (shortTangent p r)) hp
    (shortTangent_ray_orthogonal p q hp) (shortTangent_ray_orthogonal p r hp)
  change (actualShortTangentComplex u v).re*(actualShortTangentComplex u w).re+
    (actualShortTangentComplex u v).im*(actualShortTangentComplex u w).im = _ at J
  rw [J, normalized_shortTangent_inner p q r hp hq hr] at H
  have hd := triangle_angle_den_pos _ _ v.2.2.le (contactStarRay_inner_le_half hX _ _ v.2.1)
    w.2.2.le (contactStarRay_inner_le_half hX _ _ w.2.1)
  have H' := (eq_div_iff hd.ne').mp H
  unfold triangleAngleDen at H'
  change ⟪q,r⟫ = ⟪p,q⟫*⟪p,r⟫ +
    (Real.sqrt (1-⟪p,q⟫^2)*Real.sqrt (1-⟪p,r⟫^2)) * _
  nlinarith only [H']

theorem five_positive_gap_sum (a : Fin 5 → ℝ) :
    (∑ i : Fin 5, fivePositiveGap a i) = 2*Real.pi := by
  simp [Fin.sum_univ_succ,fivePositiveGap]

private theorem five_gap_period (a : Fin 5 → ℝ) (i : Fin 5) :
    Real.cos (fivePositiveGap a i) = Real.cos (a (i+1)-a i) := by
  fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · change Real.cos (a 0+2*Real.pi-a 4) = Real.cos (a 0-a 4)
    convert Real.cos_add_two_pi (a 0-a 4) using 1 <;> ring

private theorem five_gap_bounds (a : Fin 5 → ℝ) (ha : StrictMono a)
    (hrange : ∀ i, -Real.pi < a i ∧ a i ≤ Real.pi)
    (hcos : ∀ i, Real.cos (a (i+1)-a i) ≤ (7/16 : ℝ)) :
    ∀ i, Real.pi/3 < fivePositiveGap a i ∧ fivePositiveGap a i ≤ Real.pi := by
  have h01 := ha (show (0 : Fin 5) < 1 by decide)
  have h12 := ha (show (1 : Fin 5) < 2 by decide)
  have h23 := ha (show (2 : Fin 5) < 3 by decide)
  have h34 := ha (show (3 : Fin 5) < 4 by decide)
  have hpos (i : Fin 5) : 0 < fivePositiveGap a i := by
    fin_cases i <;> norm_num [fivePositiveGap] <;> linarith [(hrange 0).1,(hrange 4).2]
  have hlo (i : Fin 5) : Real.pi/3 < fivePositiveGap a i := by
    by_contra H
    have Hc := Real.cos_le_cos_of_nonneg_of_le_pi (hpos i).le
      (show Real.pi/3 ≤ Real.pi by linarith [Real.pi_pos]) (le_of_not_gt H)
    rw [Real.cos_pi_div_three,five_gap_period a i] at Hc
    linarith only [Hc,hcos i]
  have hsum := five_positive_gap_sum a
  have h1 := hlo 0
  have h2 := hlo 1
  have h3 := hlo 2
  have h4 := hlo 3
  have h5 := hlo 4
  intro i
  refine ⟨hlo i,?_⟩
  simp [Fin.sum_univ_succ,fivePositiveGap] at hsum h1 h2 h3 h4 h5
  fin_cases i <;> norm_num [fivePositiveGap] <;> linarith only [hsum,h1,h2,h3,h4,h5]

private theorem sorted_wheel_gap_bounds {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u : ContactStarVertex X o) (hdeg : Fintype.card (ActualShortNeighbor u) = 5) :
    ∀ i, Real.pi/3 < fivePositiveGap (sortedWheelBearing hX u hdeg) i ∧
      fivePositiveGap (sortedWheelBearing hX u hdeg) i ≤ Real.pi := by
  apply five_gap_bounds
  · intro i j hij
    unfold sortedWheelBearing
    rw [actualFiveNeighborEquiv_angle,actualFiveNeighborEquiv_angle]
    exact ((orientedIncidentAngleSet u).orderEmbOfFin
      (actualFiveAngleSet_card hX u hdeg)).strictMono hij
  · intro i
    exact ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩
  · intro i
    unfold sortedWheelBearing
    rw [actualNeighbor_argument_cos hX]
    apply actualShortTangentComplex_separation hX u
    intro H
    have H' := (actualFiveNeighborEquiv hX u hdeg).injective H
    exact (show i ≠ i+1 by fin_cases i <;> decide) H'

theorem sorted_wheel_gap_eq_actual_angle {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u : ContactStarVertex X o) (hdeg : Fintype.card (ActualShortNeighbor u) = 5) (i : Fin 5) :
    fivePositiveGap (sortedWheelBearing hX u hdeg) i =
      actualTriangleAngle (contactStarRay u) (sortedWheelRay hX u hdeg i) (sortedWheelRay hX u hdeg (i+1)) := by
  let a := sortedWheelBearing hX u hdeg
  have H := sorted_wheel_gap_bounds hX u hdeg i
  change _ = actualTriangleAngle (contactStarRay u)
    (contactStarRay (actualFiveNeighborEquiv hX u hdeg i).val)
    (contactStarRay (actualFiveNeighborEquiv hX u hdeg (i+1)).val)
  rw [actualNeighbor_principal_argument_angle hX]
  change fivePositiveGap a i = Real.arccos (Real.cos (a (i+1)-a i))
  rw [← five_gap_period a i,Real.arccos_cos (by linarith [H.1,Real.pi_pos]) H.2]

private theorem wheelRimBearing_cos_lower (x y q : ℝ)
    (hx : (1/3:ℝ) ≤ x ∧ x ≤ 1/2) (hy : (1/3:ℝ) ≤ y ∧ y ≤ 1/2)
    (hq : (1/3:ℝ) ≤ q) : (1/9:ℝ) ≤ triangleAngleCos q x y := by
  let D := triangleAngleDen x y
  have hD : 0 < D := triangle_angle_den_pos _ _ hx.1 hx.2 hy.1 hy.2
  have hx0 : 0 ≤ x := by linarith only [hx.1]
  have hy0 : 0 ≤ y := by linarith only [hy.1]
  have hprod : x*y ≤ (1/4:ℝ) := by
    nlinarith only [mul_le_mul hx.2 hy.2 hy0 (by norm_num)]
  have hx2 : 0 ≤ 1-x^2 := by nlinarith only [pow_le_pow_left₀ hx0 hx.2 2]
  have hy2 : 0 ≤ 1-y^2 := by nlinarith only [pow_le_pow_left₀ hy0 hy.2 2]
  have hD2 : D^2 = (1-x^2)*(1-y^2) := by
    unfold D triangleAngleDen
    rw [mul_pow,Real.sq_sqrt hx2,Real.sq_sqrt hy2]
  have hDen : D ≤ 1-x*y := by
    by_contra! H
    have h := mul_pos (sub_pos.mpr H) (add_pos hD (show 0 < 1-x*y by linarith only [hprod]))
    nlinarith only [h,hD2,sq_nonneg (x-y)]
  apply (le_div_iff₀ hD).mpr
  linarith only [hq,hprod,hDen]

/-- The actual consecutive gaps of a complete wheel belong to the
interval used by the southern coverage estimate. -/
theorem sorted_complete_wheel_gap_interval {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u : ContactStarVertex X o) (d : Fintype.card (ActualShortNeighbor u) = 5)
    (hrim : ∀ i : Fin 5, (contactShortGraph X o).Adj
      (actualSortedWheelSites hX u d i.succ) (actualSortedWheelSites hX u d (i+1).succ))
    (i : Fin 5) :
    Real.arccos (7/16:ℝ) ≤ fivePositiveGap (sortedWheelBearing hX u d) i ∧
      fivePositiveGap (sortedWheelBearing hX u d) i ≤ Real.arccos (1/9:ℝ) := by
  let a := sortedWheelBearing hX u d
  let v := actualFiveNeighborEquiv hX u d i
  let w := actualFiveNeighborEquiv hX u d (i+1)
  have hne : v ≠ w := (actualFiveNeighborEquiv hX u d).injective.ne
    (show i ≠ i+1 by fin_cases i <;> decide)
  have hv : (1/3:ℝ) ≤ ⟪contactStarRay u,contactStarRay v.1⟫ ∧
      ⟪contactStarRay u,contactStarRay v.1⟫ ≤ 1/2 :=
    ⟨v.2.2.le,contactStarRay_inner_le_half hX u v.1 v.2.1⟩
  have hw : (1/3:ℝ) ≤ ⟪contactStarRay u,contactStarRay w.1⟫ ∧
      ⟪contactStarRay u,contactStarRay w.1⟫ ≤ 1/2 :=
    ⟨w.2.2.le,contactStarRay_inner_le_half hX u w.1 w.2.1⟩
  have hq : (1/3:ℝ) ≤ ⟪contactStarRay v.1,contactStarRay w.1⟫ := (hrim i).2.le
  have hlim := sorted_wheel_gap_bounds hX u d i
  have h0 : 0 ≤ fivePositiveGap a i := by linarith only [Real.pi_pos,hlim.1]
  have h1 : Real.arccos (Real.cos (fivePositiveGap a i)) = fivePositiveGap a i :=
    Real.arccos_cos h0 hlim.2
  have hlo : Real.cos (fivePositiveGap a i) ≤ (7/16:ℝ) := by
    rw [five_gap_period]
    show Real.cos (orientedIncidentAngle u w - orientedIncidentAngle u v) ≤ _
    rw [actualNeighbor_argument_cos hX]
    exact actualShortTangentComplex_separation hX u v w hne
  have hhi : (1/9:ℝ) ≤ Real.cos (fivePositiveGap a i) := by
    rw [sorted_wheel_gap_eq_actual_angle]
    erw [actualTriangleAngle_cos _ _ _
      (contactStarRay_norm _) (contactStarRay_norm _) (contactStarRay_norm _)]
    exact wheelRimBearing_cos_lower _ _ _ hv hw hq
  exact ⟨(Real.arccos_le_arccos hlo).trans_eq h1,h1.symm.trans_le (Real.arccos_le_arccos hhi)⟩

private theorem five_two_gap_period (a : Fin 5 → ℝ) (i : Fin 5) :
    Real.cos (fivePositiveGap a i + fivePositiveGap a (i+1)) = Real.cos (a (i+2)-a i) := by
  fin_cases i
  · change Real.cos ((a 1-a 0)+(a 2-a 1)) = Real.cos (a 2-a 0)
    congr 1; ring
  · change Real.cos ((a 2-a 1)+(a 3-a 2)) = Real.cos (a 3-a 1)
    congr 1; ring
  · change Real.cos ((a 3-a 2)+(a 4-a 3)) = Real.cos (a 4-a 2)
    congr 1; ring
  · change Real.cos ((a 4-a 3)+(a 0+2*Real.pi-a 4)) = Real.cos (a 0-a 3)
    convert Real.cos_add_two_pi (a 0-a 3) using 1 <;> ring
  · change Real.cos ((a 0+2*Real.pi-a 4)+(a 1-a 0)) = Real.cos (a 1-a 4)
    convert Real.cos_add_two_pi (a 1-a 4) using 1 <;> ring

private theorem five_two_gap_cos_le (a : Fin 5 → ℝ)
    (h : ∀ i, Real.pi/3 < fivePositiveGap a i) (i : Fin 5) :
    Real.cos (a (i+2)-a i) ≤ -(1/2 : ℝ) := by
  let g := fivePositiveGap a
  have hsum : g 0+g 1+g 2+g 3+g 4 = 2*Real.pi := by
    simpa [Fin.sum_univ_succ, add_assoc] using five_positive_gap_sum a
  have hu : g i+g (i+1) ≤ Real.pi := by
    have h0 : Real.pi/3 < g 0 := h 0
    have h1 : Real.pi/3 < g 1 := h 1
    have h2 : Real.pi/3 < g 2 := h 2
    have h3 : Real.pi/3 < g 3 := h 3
    have h4 : Real.pi/3 < g 4 := h 4
    fin_cases i
    · change g 0+g 1 ≤ Real.pi; linarith only [hsum,h2,h3,h4]
    · change g 1+g 2 ≤ Real.pi; linarith only [hsum,h0,h3,h4]
    · change g 2+g 3 ≤ Real.pi; linarith only [hsum,h0,h1,h4]
    · change g 3+g 4 ≤ Real.pi; linarith only [hsum,h0,h1,h2]
    · change g 4+g 0 ≤ Real.pi; linarith only [hsum,h1,h2,h3]
  have hl : 2*(Real.pi/3) ≤ g i+g (i+1) := by linarith only [h i,h (i+1)]
  have H := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ 2*(Real.pi/3)) hu hl
  rw [Real.cos_two_mul,Real.cos_pi_div_three] at H
  rw [← five_two_gap_period a i]
  linarith only [H]

theorem sorted_wheel_diagonal_dot_le {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u : ContactStarVertex X o) (hdeg : Fintype.card (ActualShortNeighbor u) = 5) (i : Fin 5) :
    ⟪sortedWheelRay hX u hdeg i,sortedWheelRay hX u hdeg (i+2)⟫ ≤ -(1/8 : ℝ) := by
  let v := actualFiveNeighborEquiv hX u hdeg i
  let w := actualFiveNeighborEquiv hX u hdeg (i+2)
  let p := ⟪contactStarRay u,contactStarRay v.val⟫
  let q := ⟪contactStarRay u,contactStarRay w.val⟫
  have hp0 : 0 ≤ p := (by norm_num : (0 : ℝ) ≤ 1/3).trans v.2.2.le
  have hq0 : 0 ≤ q := (by norm_num : (0 : ℝ) ≤ 1/3).trans w.2.2.le
  have hp1 : p ≤ 1/2 := contactStarRay_inner_le_half hX _ _ v.2.1
  have hq1 : q ≤ 1/2 := contactStarRay_inner_le_half hX _ _ w.2.1
  have hp2 : (3/4 : ℝ) ≤ 1-p^2 := by nlinarith [pow_le_pow_left₀ hp0 hp1 2]
  have hq2 : (3/4 : ℝ) ≤ 1-q^2 := by nlinarith [pow_le_pow_left₀ hq0 hq1 2]
  have hden : (3/4 : ℝ) ≤ Real.sqrt (1-p^2)*Real.sqrt (1-q^2) := by
    rw [← Real.sqrt_mul ((by norm_num : (0 : ℝ) ≤ 3/4).trans hp2)]
    apply Real.le_sqrt_of_sq_le
    exact (by norm_num : (3/4 : ℝ)^2 ≤ (3/4)*(3/4)).trans
      (mul_le_mul hp2 hq2 (by norm_num) ((by norm_num : (0 : ℝ) ≤ 3/4).trans hp2))
  have hcos : Real.cos (orientedIncidentAngle u w-orientedIncidentAngle u v) ≤ -(1/2 : ℝ) :=
    five_two_gap_cos_le (sortedWheelBearing hX u hdeg)
      (fun k => (sorted_wheel_gap_bounds hX u hdeg k).1) i
  have hmul := mul_le_mul_of_nonneg_left hcos
    (by positivity : 0 ≤ Real.sqrt (1-p^2)*Real.sqrt (1-q^2))
  have hpq := mul_le_mul hp1 hq1 hq0 (by norm_num : (0 : ℝ) ≤ 1/2)
  have H := actual_neighbor_dot_from_bearing hX u v w
  change ⟪contactStarRay v.val,contactStarRay w.val⟫ = p*q+
    (Real.sqrt (1-p^2)*Real.sqrt (1-q^2)) * _ at H
  change ⟪contactStarRay v.val,contactStarRay w.val⟫ ≤ _
  linarith only [H,hmul,hden,hpq]

theorem sorted_wheel_diagonal_lens_null {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u : ContactStarVertex X o) (hdeg : Fintype.card (ActualShortNeighbor u) = 5) (i : Fin 5) :
    solidAngle (unitLens (sortedWheelRay hX u hdeg i) (sortedWheelRay hX u hdeg (i+2)) 0.808) = 0 := by
  apply intermediate_lens_null_below_threshold _ _ (contactStarRay_norm _) (contactStarRay_norm _)
    (0.808 : ℝ) (by norm_num)
  exact (sorted_wheel_diagonal_dot_le hX u hdeg i).trans (by norm_num)

private theorem five_gap_lift (a : Fin 5 → ℝ) (i : Fin 5) :
    ∃ k : ℤ, a (i+1)-a i = fivePositiveGap a i + (k:ℝ)*(2*Real.pi) := by
  fin_cases i
  · exact ⟨0,by change a 1-a 0 = (a 1-a 0)+((0:ℤ):ℝ)*(2*Real.pi); simp⟩
  · exact ⟨0,by change a 2-a 1 = (a 2-a 1)+((0:ℤ):ℝ)*(2*Real.pi); simp⟩
  · exact ⟨0,by change a 3-a 2 = (a 3-a 2)+((0:ℤ):ℝ)*(2*Real.pi); simp⟩
  · exact ⟨0,by change a 4-a 3 = (a 4-a 3)+((0:ℤ):ℝ)*(2*Real.pi); simp⟩
  · refine ⟨-1,?_⟩
    change a 0-a 4 = (a 0+2*Real.pi-a 4)+((-1:ℤ):ℝ)*(2*Real.pi)
    push_cast
    ring

private theorem four_gaps_lift (b : Fin 5 → ℝ) (t : ℝ)
    (h : ∀ i : Fin 4, ∃ k : ℤ, b i.succ-b i.castSucc=t+(k:ℝ)*(2*Real.pi)) :
    ∀ i : Fin 5, ∃ k : ℤ, b i=b 0+(i.val:ℝ)*t+(k:ℝ)*(2*Real.pi) := by
  obtain ⟨k0,h0⟩ := h 0
  obtain ⟨k1,h1⟩ := h 1
  obtain ⟨k2,h2⟩ := h 2
  obtain ⟨k3,h3⟩ := h 3
  change b 1-b 0 = t+(k0:ℝ)*(2*Real.pi) at h0
  change b 2-b 1 = t+(k1:ℝ)*(2*Real.pi) at h1
  change b 3-b 2 = t+(k2:ℝ)*(2*Real.pi) at h2
  change b 4-b 3 = t+(k3:ℝ)*(2*Real.pi) at h3
  intro i
  fin_cases i
  · refine ⟨0,?_⟩
    change b 0 = b 0 + ((0:ℕ):ℝ)*t + ((0:ℤ):ℝ)*(2*Real.pi)
    simp
  · refine ⟨k0,?_⟩
    change b 1 = b 0 + ((1:ℕ):ℝ)*t + (k0:ℝ)*(2*Real.pi)
    push_cast
    linarith only [h0]
  · refine ⟨k0+k1,?_⟩
    change b 2 = b 0 + ((2:ℕ):ℝ)*t + ((k0+k1:ℤ):ℝ)*(2*Real.pi)
    push_cast
    linarith only [h0,h1]
  · refine ⟨k0+k1+k2,?_⟩
    change b 3 = b 0 + ((3:ℕ):ℝ)*t + ((k0+k1+k2:ℤ):ℝ)*(2*Real.pi)
    push_cast
    linarith only [h0,h1,h2]
  · refine ⟨k0+k1+k2+k3,?_⟩
    change b 4 = b 0 + ((4:ℕ):ℝ)*t + ((k0+k1+k2+k3:ℤ):ℝ)*(2*Real.pi)
    push_cast
    linarith only [h0,h1,h2,h3]

theorem sorted_wheel_single_rim_gram {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u : ContactStarVertex X o) (hdeg : Fintype.card (ActualShortNeighbor u) = 5)
    (j : Fin 5) (hsp : ∀ i, ⟪contactStarRay u,sortedWheelRay hX u hdeg i⟫ = 1/2)
    (hrim : ∀ i, i ≠ j → ⟪sortedWheelRay hX u hdeg i,sortedWheelRay hX u hdeg (i+1)⟫=1/2) :
    ∀ i k : Fin 5, ⟪sortedWheelRay hX u hdeg (j+1+i),sortedWheelRay hX u hdeg (j+1+k)⟫ =
      (fourExactGapGram i k : ℝ) := by
  let a := sortedWheelBearing hX u hdeg
  let b : Fin 5 → ℝ := fun i => a (j+1+i)
  let t := Real.arccos (1/3:ℝ)
  have ht : Real.cos t = 1/3 := Real.cos_arccos (by norm_num) (by norm_num)
  have hsqrt : Real.sqrt (1-(1/2:ℝ)^2)*Real.sqrt (1-(1/2:ℝ)^2) = (3/4:ℝ) := by
    rw [←pow_two,Real.sq_sqrt (by norm_num)]
    norm_num
  have hdot (i k : Fin 5) :
      ⟪sortedWheelRay hX u hdeg i,sortedWheelRay hX u hdeg k⟫ =
        1/4+(3/4)*Real.cos (a k-a i) := by
    have H := actual_neighbor_dot_from_bearing hX u (actualFiveNeighborEquiv hX u hdeg i)
      (actualFiveNeighborEquiv hX u hdeg k)
    change ⟪sortedWheelRay hX u hdeg i,sortedWheelRay hX u hdeg k⟫ =
      ⟪contactStarRay u,sortedWheelRay hX u hdeg i⟫ *
        ⟪contactStarRay u,sortedWheelRay hX u hdeg k⟫ +
        (Real.sqrt (1-⟪contactStarRay u,sortedWheelRay hX u hdeg i⟫^2)*
          Real.sqrt (1-⟪contactStarRay u,sortedWheelRay hX u hdeg k⟫^2)) * Real.cos (a k-a i) at H
    rw [hsp i,hsp k,hsqrt] at H
    linarith only [H]
  have hgap (i : Fin 5) (hij : i≠j) : fivePositiveGap a i = t := by
    have H := hdot i (i+1)
    rw [hrim i hij,←five_gap_period a i] at H
    have ht' : Real.cos (fivePositiveGap a i) = 1/3 := by linarith only [H]
    have hm := sorted_wheel_gap_bounds hX u hdeg i
    change fivePositiveGap a i = Real.arccos (1/3:ℝ)
    rw [←ht',Real.arccos_cos (by linarith only [hm.1,Real.pi_pos]) hm.2]
  have hlift : ∀ i : Fin 5, ∃ k : ℤ, b i=b 0+(i.val:ℝ)*t+(k:ℝ)*(2*Real.pi) := by
    apply four_gaps_lift
    intro i
    have hi : (i.succ : Fin 5) = i.castSucc + 1 := by fin_cases i <;> decide
    have hn : j+1+(i.castSucc : Fin 5) ≠ j := by fin_cases j <;> fin_cases i <;> decide
    change ∃ k : ℤ, a (j+1+(i.succ : Fin 5))-a (j+1+(i.castSucc : Fin 5)) = _
    rw [hi,←add_assoc]
    simpa only [hgap _ hn] using five_gap_lift a (j+1+(i.castSucc : Fin 5))
  apply four_exact_gap_gram_from_bearings (fun i => sortedWheelRay hX u hdeg (j+1+i)) t ht
  intro i k
  obtain ⟨m,hm⟩ := hlift i
  obtain ⟨n,hn⟩ := hlift k
  rw [hdot]
  change 1/4+(3/4)*Real.cos (b k-b i) = _
  have hc : Real.cos (b k-b i) = Real.cos (((k.val:ℝ)-i.val)*t) := by
    rw [hn,hm]
    convert Real.cos_add_int_mul_two_pi (((k.val:ℝ)-i.val)*t) (n-m) using 1 <;> push_cast <;> ring
  rw [hc,←Real.cos_neg (((k.val:ℝ)-i.val)*t)]
  rw [show -(((k.val:ℝ)-i.val)*t) = ((i.val:ℝ)-k.val)*t by ring]

#print axioms actual_neighbor_dot_from_bearing
#print axioms sorted_wheel_gap_eq_actual_angle
#print axioms sorted_wheel_diagonal_dot_le
#print axioms sorted_wheel_diagonal_lens_null
#print axioms sorted_wheel_single_rim_gram

end
end Erdos1084.PaperBUniform
