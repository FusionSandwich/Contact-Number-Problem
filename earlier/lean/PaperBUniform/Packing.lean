import PaperBUniform.Scalar
import Chain3D.Statement
import Mathlib.Tactic.Cases

/-! The finite transfer for arbitrary three-dimensional configurations.
The two ordinary-geometric inputs are explicit arguments of the theorem. -/

namespace Erdos1084.PaperBUniform

open BigOperators Chain3D PaperBSplitWheel
noncomputable section

open Classical in
/-- The number of actual unit contacts incident to a site. -/
def contactDegree (X : Finset Pt) (x : Pt) : ℕ :=
  (X.filter fun y => dist x y = 1).card

def SixCore (X : Finset Pt) : Prop :=
  ∀ x ∈ X, 6 ≤ contactDegree X x

open Classical in
private theorem degree_eq_sum (X : Finset Pt) (x : Pt) :
    contactDegree X x = ∑ y ∈ X, if dist x y = 1 then 1 else 0 := by
  simp only [contactDegree, Finset.card_filter]

private theorem orderedContacts_eq_sum (X : Finset Pt) :
    orderedContacts X = ∑ x ∈ X, contactDegree X x := by
  classical
  simp only [orderedContacts, Finset.card_filter, Finset.sum_product, degree_eq_sum]

open Classical in
private theorem degree_erase_split (X : Finset Pt) (x : Pt) (hx : x ∈ X) (y : Pt) :
    contactDegree X y =
      contactDegree (X.erase x) y + if dist y x = 1 then 1 else 0 := by
  simp only [degree_eq_sum]
  exact (Finset.sum_erase_add X (fun z => if dist y z = 1 then 1 else 0) hx).symm

open Classical in
private theorem deficit_erase (X : Finset Pt) (x : Pt) (hx : x ∈ X) :
    deficit (X.erase x) = deficit X - 6 + (contactDegree X x : ℝ) := by
  classical
  have hsym : (∑ y ∈ X.erase x, if dist y x = 1 then 1 else 0) =
      contactDegree (X.erase x) x := by
    simp only [degree_eq_sum, dist_comm x]
  have hself : contactDegree (X.erase x) x = contactDegree X x := by
    simpa using (degree_erase_split X x hx x).symm
  have hsum : (∑ y ∈ X.erase x, contactDegree X y) =
      ∑ y ∈ X.erase x, (contactDegree (X.erase x) y + if dist y x = 1 then 1 else 0) :=
    Finset.sum_congr rfl (fun y _ => degree_erase_split X x hx y)
  have he : orderedContacts X = orderedContacts (X.erase x) + 2 * contactDegree X x := by
    simp only [orderedContacts_eq_sum]
    rw [← Finset.add_sum_erase X (contactDegree X) hx, hsum, Finset.sum_add_distrib, hsym, hself]
    omega
  have heR : (orderedContacts X : ℝ) =
      (orderedContacts (X.erase x) : ℝ) + 2 * (contactDegree X x : ℝ) := by exact_mod_cast he
  have hcR : ((X.erase x).card : ℝ) + 1 = (X.card : ℝ) := by
    exact_mod_cast Finset.card_erase_add_one hx
  unfold deficit
  linarith

private theorem degree_add_one_le_card {X : Finset Pt} {x : Pt} (hx : x ∈ X) :
    contactDegree X x + 1 ≤ X.card := by
  classical
  have hs : (X.filter fun y => dist x y = 1) ⊆ X.erase x := by
    intro y hy
    obtain ⟨hy, hd⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_erase.mpr ⟨?_, hy⟩
    rintro rfl
    simp at hd
  have hdegree : contactDegree X x ≤ (X.erase x).card := Finset.card_le_card hs
  have hcard := Finset.card_erase_add_one hx
  omega

private theorem orderedContacts_le_card_mul_pred_real (X : Finset Pt) :
    (orderedContacts X : ℝ) ≤ (X.card : ℝ) * ((X.card : ℝ) - 1) := by
  rw [orderedContacts_eq_sum, Nat.cast_sum]
  calc
    ∑ x ∈ X, (contactDegree X x : ℝ)
        ≤ ∑ _x ∈ X, ((X.card : ℝ) - 1) := by
          apply Finset.sum_le_sum
          intro x hx
          have h : (contactDegree X x : ℝ) + 1 ≤ X.card := by
            exact_mod_cast degree_add_one_le_card hx
          linarith
    _ = (X.card : ℝ) * ((X.card : ℝ) - 1) := by simp <;> ring

def sizePower (n : ℝ) : ℝ := n ^ (2 / 3 : ℝ)

/-- The manuscript's two normalized volume inequalities, under a
hypothetical failure of the inequality on the ordinary six-core. -/
def NormalizedCoreGeometry : Prop :=
  ∀ X : Finset Pt, UnitSeparated X → X.Nonempty → SixCore X →
    deficit X ≤ splitCoefficient * sizePower X.card →
    ∃ w : DegreeIndex → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      zeta ≤ theta (averagePrice w) -
        splitCoefficient * mu (averagePrice w) / ((X.card : ℝ) ^ (1 / 3 : ℝ)) ∧
      1 ≤ theta (averagePrice w) +
        splitCoefficient * (averageLambda w - mu (averagePrice w)) /
          ((X.card : ℝ) ^ (1 / 3 : ℝ))

/-- The finite contact-graph bounds from the manuscript for core sizes
seven through twelve. -/
def SmallCoreGeometry : Prop :=
  ∀ X : Finset Pt, UnitSeparated X → SixCore X →
    7 ≤ X.card → X.card ≤ 12 → (X.card : ℝ) + 10 ≤ deficit X

theorem six_core_bound (hgeom : NormalizedCoreGeometry)
    (X : Finset Pt) (hsep : UnitSeparated X) (hne : X.Nonempty) (hcore : SixCore X) :
    splitCoefficient * sizePower X.card < deficit X := by
  by_contra! hfail
  obtain ⟨w, hw, hsum, hfloor, hretained⟩ := hgeom X hsep hne hcore hfail
  have hcard : 0 < (X.card : ℝ) := by exact_mod_cast hne.card_pos
  exact normalized_core_contradiction _ (Real.rpow_pos_of_pos hcard _) w hw hsum
    hfloor hretained

private theorem sizePower_cube {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = x ^ (2 : ℕ) := by
  rw [← Real.rpow_mul_natCast hx]
  have hexp : (2 / 3 : ℝ) * (↑(3 : ℕ) : ℝ) = (↑(2 : ℕ) : ℝ) := by norm_num
  rw [hexp, Real.rpow_natCast]

private theorem coefficient_cube_lt : splitCoefficient ^ 3 < 135 / 2 := by
  have h := (pow_lt_pow_iff_left₀ split_coefficient_pos.le
    (by norm_num : (0 : ℝ) ≤ 4.06095864295503585398) (by decide : 3 ≠ 0)).mpr
    split_coefficient_upper
  exact lt_trans h (by norm_num)

private theorem universal_linear_bound {x : ℝ} (hx : 0 ≤ x) :
    splitCoefficient * sizePower x < x + 10 := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · norm_num [sizePower, Real.zero_rpow]
  have hsq : 0 < x ^ 2 := pow_pos hxpos _
  have hpol : 0 ≤ (x - 20)^2 * (2*x + 5) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  apply (pow_lt_pow_iff_left₀
    (mul_nonneg split_coefficient_pos.le (Real.rpow_nonneg hx _))
    (by linarith : 0 ≤ x + 10) (by decide : 3 ≠ 0)).mp
  rw [mul_pow, sizePower_cube hx]
  have hstrict := mul_lt_mul_of_pos_right coefficient_cube_lt hsq
  nlinarith only [hstrict, hpol]

private theorem endpoint_thirteen : 22 < splitCoefficient * sizePower 13 := by
  have ha : (4 : ℝ) < splitCoefficient := lt_trans (by norm_num) split_coefficient_lower
  have hc := (pow_lt_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 4)
    split_coefficient_pos.le (by decide : 3 ≠ 0)).mpr ha
  apply (pow_lt_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 22)
    (mul_nonneg split_coefficient_pos.le (Real.rpow_nonneg (by norm_num) _))
    (by decide : 3 ≠ 0)).mp
  rw [mul_pow, sizePower_cube (by norm_num)]
  linarith

private theorem integer_deficit (X : Finset Pt) : ∃ z : ℤ, deficit X = z := by
  classical
  induction' X using Finset.strongInductionOn with X ih
  rcases X.eq_empty_or_nonempty with rfl | hX
  · exact ⟨0, by simp [deficit, orderedContacts]⟩
  obtain ⟨x, hx⟩ := hX
  obtain ⟨z, hz⟩ := ih (X.erase x) (Finset.erase_ssubset hx)
  refine ⟨z + 6 - (contactDegree X x : ℤ), ?_⟩
  have he := deficit_erase X x hx
  push_cast
  linarith

private theorem paid_core (X : Finset Pt) (hcard : 5 ≤ X.card) :
    ∃ Y ⊆ X, 5 ≤ Y.card ∧ (Y.card = 5 ∨ SixCore Y) ∧
      (X.card : ℝ) - Y.card + deficit Y ≤ deficit X := by
  classical
  induction' X using Finset.strongInductionOn with X ih
  by_cases h5 : X.card = 5
  · exact ⟨X, fun _ hx => hx, hcard, Or.inl h5, by linarith⟩
  by_cases hcore : SixCore X
  · exact ⟨X, fun _ hx => hx, hcard, Or.inr hcore, by linarith⟩
  unfold SixCore at hcore
  push_neg at hcore
  obtain ⟨x, hx, hd⟩ := hcore
  have hc := Finset.card_erase_add_one hx
  have hy5 : 5 ≤ (X.erase x).card := by omega
  obtain ⟨Y, hY, hY5, hcase, hpay⟩ := ih (X.erase x) (Finset.erase_ssubset hx) hy5
  have he := deficit_erase X x hx
  have hdR : (contactDegree X x : ℝ) ≤ 5 := by
    exact_mod_cast (show contactDegree X x ≤ 5 by omega)
  have hcR : ((X.erase x).card : ℝ) + 1 = (X.card : ℝ) := by exact_mod_cast hc
  exact ⟨Y, hY.trans (Finset.erase_subset x X), hY5, hcase, by linarith⟩

private theorem complete_graph_bound (X : Finset Pt) :
    6 * (X.card : ℝ) - (X.card : ℝ) * ((X.card : ℝ) - 1) / 2 ≤ deficit X := by
  unfold deficit
  linarith [orderedContacts_le_card_mul_pred_real X]

private theorem card_lt_five_bound (X : Finset Pt) (hpos : 0 < X.card)
    (hsmall : X.card < 5) : splitCoefficient * sizePower X.card < deficit X := by
  refine lt_of_lt_of_le ?_ (complete_graph_bound X)
  have hN : 0 ≤ (X.card : ℝ) := Nat.cast_nonneg _
  have hc : 0 ≤ 6 * (X.card : ℝ) - (X.card : ℝ) * ((X.card : ℝ) - 1) / 2 := by
    have hcases : X.card = 1 ∨ X.card = 2 ∨ X.card = 3 ∨ X.card = 4 := by omega
    rcases hcases with h | h | h | h <;> norm_num [h]
  apply (pow_lt_pow_iff_left₀
    (mul_nonneg split_coefficient_pos.le (Real.rpow_nonneg hN _)) hc (by decide : 3 ≠ 0)).mp
  rw [mul_pow, sizePower_cube hN]
  have hup := mul_lt_mul_of_pos_right coefficient_cube_lt
    (pow_pos (show 0 < (X.card : ℝ) by exact_mod_cast hpos) 2)
  refine lt_of_lt_of_le hup ?_
  have hcases : X.card = 1 ∨ X.card = 2 ∨ X.card = 3 ∨ X.card = 4 := by omega
  rcases hcases with h | h | h | h <;> norm_num [h]

private theorem concave_endpoints {m n : ℝ} (hm : 13 ≤ m) (hmn : m ≤ n) :
    min (n - 13 + splitCoefficient * sizePower 13) (splitCoefficient * sizePower n) ≤
      n - m + splitCoefficient * sizePower m := by
  rcases eq_or_lt_of_le (le_trans hm hmn) with hn | hn
  · have he : m = n := by linarith
    subst m
    simp
  let t : ℝ := (m - 13) / (n - 13)
  have hden : 0 < n - 13 := by linarith
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hm) hden.le
  have ht' : t ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hlinear : (1 - t) * 13 + t * n = m := by
    have h := div_mul_cancel₀ (m - 13) hden.ne'
    change t * (n - 13) = m - 13 at h
    nlinarith only [h]
  have hp := (Real.concaveOn_rpow (p := (2/3 : ℝ)) (by norm_num) (by norm_num)).2
    (show (13 : ℝ) ∈ Set.Ici 0 by norm_num)
    (show n ∈ Set.Ici 0 by exact le_trans (by norm_num) hn.le)
    (sub_nonneg.mpr ht') ht (by ring : 1 - t + t = 1)
  simp only [smul_eq_mul, hlinear] at hp
  change (1 - t) * sizePower 13 + t * sizePower n ≤ sizePower m at hp
  let lo := min (n - 13 + splitCoefficient * sizePower 13) (splitCoefficient * sizePower n)
  have ha := mul_le_mul_of_nonneg_left
    (min_le_left (n - 13 + splitCoefficient * sizePower 13) (splitCoefficient * sizePower n))
    (sub_nonneg.mpr ht')
  have hb := mul_le_mul_of_nonneg_left
    (min_le_right (n - 13 + splitCoefficient * sizePower 13) (splitCoefficient * sizePower n)) ht
  change (1-t)*lo ≤ _ at ha
  change t*lo ≤ _ at hb
  change lo ≤ _
  have hmul := mul_le_mul_of_nonneg_left hp split_coefficient_pos.le
  nlinarith only [ha, hb, hmul, hlinear]

/-- Strict all-cardinality transfer for arbitrary unit-separated finite
sets of Euclidean three-space, from the two explicitly stated inputs. -/
theorem all_cardinality_of_geometry (hgeom : NormalizedCoreGeometry)
    (hsmall : SmallCoreGeometry) (X : Finset Pt) (hsep : UnitSeparated X)
    (hne : X.Nonempty) : splitCoefficient * sizePower X.card < deficit X := by
  classical
  have hlinear := universal_linear_bound (x := (X.card : ℝ)) (Nat.cast_nonneg _)
  by_cases h5 : 5 ≤ X.card
  · obtain ⟨Y, hY, hY5, hcase, hpay⟩ := paid_core X h5
    have hsY : UnitSeparated Y := fun a ha b hb hab => hsep a (hY ha) b (hY hb) hab
    rcases hcase with hcard | hcore
    · have hgraph := complete_graph_bound Y
      norm_num [hcard] at hgraph hpay
      linarith
    have hneY : Y.Nonempty := Finset.card_pos.mp (by omega)
    have hmember := hneY
    obtain ⟨y, hy⟩ := hmember
    have h7 : 7 ≤ Y.card :=
      le_trans (Nat.succ_le_succ (hcore y hy)) (degree_add_one_le_card hy)
    by_cases h12 : Y.card ≤ 12
    · have hsmallY := hsmall Y hsY hcore h7 h12
      linarith
    have h13 : (13 : ℝ) ≤ Y.card := by exact_mod_cast (show 13 ≤ Y.card by omega)
    have hcard : (Y.card : ℝ) ≤ X.card := by exact_mod_cast Finset.card_le_card hY
    have hcorebound := six_core_bound hgeom Y hsY hneY hcore
    have hend := concave_endpoints h13 hcard
    have hmin : min ((X.card : ℝ) - 13 + splitCoefficient * sizePower 13)
        (splitCoefficient * sizePower X.card) < deficit X := by linarith
    by_cases hendpoints : splitCoefficient * sizePower X.card ≤
        (X.card : ℝ) - 13 + splitCoefficient * sizePower 13
    · simpa only [min_eq_right hendpoints] using hmin
    rw [min_eq_left (le_of_not_ge hendpoints)] at hmin
    obtain ⟨z, hz⟩ := integer_deficit X
    have hstrict : ((X.card : ℝ) + 9) < (z : ℝ) := by
      linarith [endpoint_thirteen]
    have hstrictInt : (X.card : ℤ) + 9 < z := by exact_mod_cast hstrict
    have hint : (X.card : ℤ) + 10 ≤ z := by omega
    have hintR : (X.card : ℝ) + 10 ≤ (z : ℝ) := by exact_mod_cast hint
    apply lt_of_lt_of_le hlinear
    rwa [hz]
  · exact card_lt_five_bound X hne.card_pos (lt_of_not_ge h5)

theorem coefficient_lower_bound_of_geometry (hgeom : NormalizedCoreGeometry)
    (hsmall : SmallCoreGeometry) : DeficitLowerBound splitCoefficient := by
  intro ε hε
  refine ⟨1, fun X hsep hX => le_trans ?_
    (all_cardinality_of_geometry hgeom hsmall X hsep (Finset.card_pos.mp hX)).le⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

#print axioms all_cardinality_of_geometry
#print axioms coefficient_lower_bound_of_geometry

end
end Erdos1084.PaperBUniform
