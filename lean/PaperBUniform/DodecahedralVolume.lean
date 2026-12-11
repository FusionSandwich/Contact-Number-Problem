import Mathlib.Algebra.BigOperators.Field
import PaperBUniform.ExposedSector
import PaperBUniform.BarycentricVariance

/-!
Hales–McLaughlin's truncated cell fits in this rational envelope. Use all
short tetrahedra, since dropping the circumradius filter only enlarges the
envelope. The published theorem supplies a measurable subset and its
volume lower bound. The inclusion in the clipped cell and disjointness
from the exposed sector are consequences proved here.
-/

namespace Erdos1084.PaperBUniform

open Classical BigOperators MeasureTheory Chain3D Chain3D.PaperB PaperBSplitWheel
open scoped RealInnerProductSpace

noncomputable section

abbrev truncationEdgeSq : ℝ := (2 * sectorInnerRadius) ^ 2

def TruncationSimplex (Z : Finset Pt) (c : Pt) (v : Fin 4 → Pt) : Prop :=
  v 0 = 0 ∧ Function.Injective v ∧ (∀ i, c + v i ∈ Z) ∧
    ∀ i j, ‖v i - v j‖ ^ 2 ≤ truncationEdgeSq

def truncationEnvelope (Z : Finset Pt) (c : Pt) : Set Pt :=
  {p | p ∈ voronoiCell Z c ∧
    (dist p c ≤ sectorInnerRadius ∨ ∃ (v : Fin 4 → Pt) (w : Fin 4 → ℝ),
      TruncationSimplex Z c v ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
        p = c + barycenter w v)}

/-- Section 2.1 and Theorem 2.1 of Hales–McLaughlin, expressed using the
envelope rather than the exact list of circumradius-qualified tetrahedra.
Its threshold 1.259 is larger than their truncation radius. -/
def PublishedDodecahedralTruncation : Prop :=
  ∀ Z : Finset Pt, (∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → (2 : ℝ) ≤ dist x y) →
    ∀ c ∈ Z, ∃ T : Set Pt, MeasurableSet T ∧ T ⊆ truncationEnvelope Z c ∧
      dodecVol ≤ volume.real T

theorem twicePacking_two_separated (Y : Finset Pt) (hY : UnitSeparated Y) :
    ∀ x ∈ twicePacking Y, ∀ y ∈ twicePacking Y, x ≠ y → (2 : ℝ) ≤ dist x y := by
  intro x hx y hy hxy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  have hne : a ≠ b := fun h => hxy (congrArg (fun z : Pt => (2 : ℝ) • z) h)
  have h := hY a ha b hb hne
  rw [dist_eq_norm] at h
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  linarith

theorem truncationEnvelope_subset_clipped (Z : Finset Pt) (c : Pt) :
    truncationEnvelope Z c ⊆ clippedVoronoiCell Z c uniformRadius := by
  intro p hp
  rcases hp with ⟨hc, hs | ⟨v, w, hsimplex, hw, hsum, hp⟩⟩
  · exact ⟨hc, hs.trans (by norm_num)⟩
  rcases hsimplex with ⟨_, _, hvZ, hedge⟩
  let q := barycenter w v
  have hd : ∀ i, ‖q‖ ≤ ‖q - v i‖ := by
    intro i
    have h := hc (c + v i) (hvZ i)
    rw [hp, dist_self_add_left, dist_eq_norm] at h
    have he : c + q - (c + v i) = q - v i := by abel
    rwa [he] at h
  have hq : ‖q‖ ^ 2 ≤ ∑ i, w i * ‖q - v i‖ ^ 2 := by
    have hsumm := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hd i) 2) (hw i)
    rwa [← Finset.sum_mul, hsum, one_mul] at hsumm
  rw [barycenter_centered_variance w v hsum] at hq
  have hvar := barycenter_variance_le w v (by decide) hsum hw truncationEdgeSq (sq_nonneg _) hedge
  have hsq : ‖q‖ ^ 2 ≤ uniformRadius ^ 2 := hq.trans (hvar.trans (by norm_num))
  refine ⟨hc, ?_⟩
  rw [Metric.mem_closedBall, hp, dist_self_add_left]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hsq

private theorem exposed_triangle_contradiction
    (g : Fin 3 → ℝ) (v : Fin 3 → Pt) (u : Pt) (s : ℝ)
    (hg : ∀ i, 0 ≤ g i) (hsum : ∑ i, g i = 1)
    (hunit : ‖u‖ = 1) (hs : 0 ≤ s) (hq : barycenter g v = s • u)
    (hvlo : ∀ i, (2 : ℝ) ≤ ‖v i‖) (hvhi : ∀ i, ‖v i‖ ^ 2 ≤ truncationEdgeSq)
    (hedge : ∀ i j, ‖v i - v j‖ ^ 2 ≤ truncationEdgeSq)
    (hrad : ∀ i, 2 * uniformRadius * ⟪u, v i⟫ ≤ ‖v i‖ ^ 2) : False := by
  let m := normMoment g v
  have hlo : 4 ≤ m := by
    have h := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) =>
      mul_le_mul_of_nonneg_left (show (4 : ℝ) ≤ ‖v i‖ ^ 2 by
        nlinarith [hvlo i, sq_nonneg (‖v i‖ - 2)]) (hg i)
    rwa [← Finset.sum_mul, hsum, one_mul] at h
  have hhi : m ≤ truncationEdgeSq := by
    have h := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) =>
      mul_le_mul_of_nonneg_left (hvhi i) (hg i)
    rwa [← Finset.sum_mul, hsum, one_mul] at h
  have hinner : (∑ i, g i * ⟪u, v i⟫) = s := by
    calc
      _ = ⟪u, barycenter g v⟫ := by simp only [barycenter, inner_sum, real_inner_smul_right]
      _ = s := by rw [hq, real_inner_smul_right, real_inner_self_eq_norm_sq, hunit]; ring
  have hradial : 2 * uniformRadius * s ≤ m := by
    have hb := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) =>
      mul_le_mul_of_nonneg_left (hrad i) (hg i)
    calc
      _ = ∑ i, g i * (2 * uniformRadius * ⟪u, v i⟫) := by
        rw [← hinner, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ m := hb
  have hnorm : ‖barycenter g v‖ = s := by
    rw [hq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, hunit, mul_one]
  have hv := barycenter_variance_le g v (by decide) hsum hg truncationEdgeSq (sq_nonneg _) hedge
  rw [hnorm] at hv
  have hquad := pow_le_pow_left₀ (show 0 ≤ 2 * uniformRadius * s by positivity) hradial 2
  have hprod := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
  have hchord : 0 ≤ (4 + truncationEdgeSq - 4 * uniformRadius ^ 2) *
      (truncationEdgeSq - m) := by
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr hhi)
  have hgap : 0 < 4 * uniformRadius ^ 2 * truncationEdgeSq -
      truncationEdgeSq ^ 2 - 4 * uniformRadius ^ 2 * truncationEdgeSq / 3 := by norm_num
  norm_num [truncationEdgeSq, sectorInnerRadius, uniformRadius] at hv hquad hprod hchord hgap
  nlinarith


theorem truncationEnvelope_disjoint_sector (Y : Finset Pt) (hY : UnitSeparated Y)
    (y : Pt) (hy : y ∈ Y) :
    Disjoint (truncationEnvelope (twicePacking Y) ((2 : ℝ) • y)) (coreExposedSector Y y) := by
  let c : Pt := (2 : ℝ) • y
  let Z := twicePacking Y
  have hc : c ∈ Z := Finset.mem_image.mpr ⟨y, hy, rfl⟩
  apply Set.disjoint_left.mpr
  intro p hp hz
  obtain ⟨_, htrunc⟩ := hp
  rcases hz with ⟨_, ⟨u, hu, t, ht, _, rfl⟩, rfl⟩
  have ht0 : 0 < t := lt_trans (by norm_num : 0 < sectorInnerRadius) ht
  have hout := Set.mem_image_of_mem Subtype.val hu
  rw [outsideUnitDirections_image] at hout
  obtain ⟨hnorm, hrad⟩ :=
    (outsideDirections_radial_iff _ _ _ _ (by norm_num)).mp hout
  rcases htrunc with hb | ⟨v, w, hsimp, hw, hw1, he⟩
  · rw [dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, hnorm, mul_one] at hb
    exact (not_le_of_gt ht) hb
  rcases hsimp with ⟨hv0, hvInj, hvZ, hedge⟩
  have hvec : barycenter w v = t • (u : Pt) := (add_left_cancel he).symm
  let s := ∑ i : Fin 3, w i.succ
  have hs : 0 < s := by
    have hn : 0 ≤ s := Finset.sum_nonneg (fun i _ => hw i.succ)
    by_contra h
    have hs0 : s = 0 := le_antisymm (le_of_not_gt h) hn
    have hzero : ∀ i : Fin 3, w i.succ = 0 := by
      intro i
      have hi : w i.succ ≤ s := Finset.single_le_sum (fun j _ => hw j.succ) (Finset.mem_univ i)
      exact le_antisymm (hi.trans hs0.le) (hw i.succ)
    unfold barycenter at hvec
    rw [Fin.sum_univ_succ, hv0, smul_zero, zero_add] at hvec
    simp only [hzero, zero_smul, Finset.sum_const_zero] at hvec
    have hb := congrArg norm hvec
    rw [norm_zero, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, hnorm, mul_one] at hb
    exact ht0.ne' hb.symm
  let g : Fin 3 → ℝ := fun i => w i.succ / s
  let a : Fin 3 → Pt := fun i => v i.succ
  have hg : ∀ i, 0 ≤ g i := fun i => div_nonneg (hw i.succ) hs.le
  have hg1 : ∑ i, g i = 1 := by
    unfold g
    rw [← Finset.sum_div]
    exact div_self hs.ne'
  have hvnorm : ∀ i, (2 : ℝ) ≤ ‖a i‖ := by
    intro i
    have hn0 : v i.succ ≠ 0 := by
      intro h
      exact (Fin.succ_ne_zero i) (hvInj (h.trans hv0.symm))
    have hne : c + v i.succ ≠ c := by
      intro h
      exact hn0 (add_left_cancel (h.trans (add_zero c).symm))
    have hh := twicePacking_two_separated Y hY (c + v i.succ) (hvZ _) c hc hne
    rwa [dist_self_add_left] at hh
  have ha_hi : ∀ i, ‖a i‖ ^ 2 ≤ truncationEdgeSq := by
    intro i
    simpa only [a, hv0, sub_zero] using hedge i.succ 0
  have ha_rad : ∀ i, 2 * uniformRadius * ⟪(u : Pt), a i⟫ ≤ ‖a i‖ ^ 2 := by
    intro i
    have hv := hrad (c + v i.succ) (hvZ i.succ)
    rwa [add_sub_cancel_left] at hv
  have hqscale : s • barycenter g a = t • (u : Pt) := by
    calc
      _ = ∑ i : Fin 3, w i.succ • v i.succ := by
        rw [barycenter, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [smul_smul]
        have hh : s * g i = w i.succ := by dsimp [g]; field_simp
        rw [hh]
      _ = _ := by
        unfold barycenter at hvec
        rwa [Fin.sum_univ_succ, hv0, smul_zero, zero_add] at hvec
  have hq : barycenter g a = (t / s) • (u : Pt) := by
    calc
      _ = s⁻¹ • (s • barycenter g a) := by rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
      _ = _ := by rw [hqscale, smul_smul]; congr 1; ring
  exact exposed_triangle_contradiction g a u (t / s) hg hg1 hnorm
    (div_nonneg ht0.le hs.le) hq hvnorm ha_hi (fun i j => hedge i.succ j.succ) ha_rad

theorem dodecahedral_sector_of_published (hn : PublishedDodecahedralTruncation) :
    DodecahedralSectorBound := by
  intro Y hY y hy
  have hyY := (Finset.mem_sdiff.mp hy).1
  have hc : (2 : ℝ) • y ∈ twicePacking Y := Finset.mem_image.mpr ⟨y, hyY, rfl⟩
  obtain ⟨T, hm, hs, hv⟩ := hn (twicePacking Y) (twicePacking_two_separated Y hY) _ hc
  exact core_volume_floor_of_disjoint_truncation Y y T hm
    (hs.trans (truncationEnvelope_subset_clipped _ _)) hv
    ((truncationEnvelope_disjoint_sector Y hY y hyY).mono_left hs)

theorem all_cardinality_from_local_prices (hH : PublishedHalesWeightedBound)
    (hclass : PublishedNativeShellClassification) (hBM : CompactBrunnMinkowski3)
    (hD : PublishedDodecahedralTruncation) (hprices : UniformPaidLocalPrices)
    (X : Finset Pt) (hX : UnitSeparated X) (hXne : X.Nonempty) :
    splitCoefficient * sizePower X.card < deficit X :=
  all_cardinality_from_local_geometry hH hclass hBM hprices
    (dodecahedral_sector_of_published hD) X hX hXne

theorem all_cardinality_weak_from_local_prices (hH : PublishedHalesWeightedBound)
    (hclass : PublishedNativeShellClassification) (hBM : CompactBrunnMinkowski3)
    (hD : PublishedDodecahedralTruncation) (hprices : UniformPaidLocalPrices)
    (X : Finset Pt) (hX : UnitSeparated X) :
    splitCoefficient * sizePower X.card ≤ deficit X :=
  all_cardinality_weak_from_local_geometry hH hclass hBM hprices
    (dodecahedral_sector_of_published hD) X hX

#print axioms truncationEnvelope_subset_clipped
#print axioms twicePacking_two_separated
#print axioms truncationEnvelope_disjoint_sector
#print axioms dodecahedral_sector_of_published
#print axioms all_cardinality_from_local_prices
#print axioms all_cardinality_weak_from_local_prices

end
end Erdos1084.PaperBUniform
