import PaperBUniform.WheelSouthBand
import PaperBUniform.CompleteWheelNorth

/-! Finite simultaneous coverage by the northern cap and southern
latitude panels. The covering caps use 0.63, which is strictly inside
the actual physical cutoff, so cap boundaries require no extra charge. -/
namespace Erdos1084.PaperBUniform

open Classical Set MeasureTheory Chain3D Chain3D.PaperB PaperBCompletion
open scoped BigOperators RealInnerProductSpace

noncomputable section

theorem panel_sum_ofFn_eq_finset_sum {R : Type*} [AddCommMonoid R] {n : ℕ} (f : Fin n → R) :
    (List.ofFn f).sum = ∑ i, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ,List.sum_cons,Fin.sum_univ_succ,ih]

private theorem covered_contact_caps_disjoint_free (X : Finset Pt) (o : Pt) :
    Disjoint (⋃ v : ContactStarVertex X o, unitCap (contactStarRay v) 0.63)
      (contactFreeUnitDirections X o) := by
  apply Set.disjoint_left.mpr
  intro p hp hfree
  obtain ⟨v,hv⟩ := Set.mem_iUnion.mp hp
  have hm : v.1 ∈ contactNeighbors X o := by rw [←contactStarSites_eq_neighbors]; exact v.2
  have H := hfree v.1 hm
  change (158731/100000:ℝ)*⟪(p:Pt),contactStarRay v⟫ ≤ 1 at H
  have hv' : (0.63:ℝ) ≤ ⟪(p:Pt),contactStarRay v⟫ := hv
  linarith only [H,hv']

/-- Disjoint measured parts of the contact caps are deducted once from
the full spherical area. -/
private theorem free_area_of_disjoint_cap_parts {X : Finset Pt} {o : Pt} {n : ℕ}
    (N : Set UnitDirections) (D : Fin n → Set UnitDirections)
    (hN : MeasurableSet N) (hM : ∀ i, MeasurableSet (D i))
    (hPair : Pairwise (fun i j => AEDisjoint solidAngle (D i) (D j)))
    (hND : Disjoint N (⋃ i, D i))
    (hC : N ⊆ (⋃ v : ContactStarVertex X o, unitCap (contactStarRay v) 0.63))
    (hCov : ∀ i, D i ⊆ (⋃ v : ContactStarVertex X o, unitCap (contactStarRay v) 0.63)) :
    solidAngle.real (contactFreeUnitDirections X o) ≤
      4*Real.pi - solidAngle.real N - ∑ i, solidAngle.real (D i) := by
  have hSum := finite_real_iUnion_aedisjoint solidAngle D hM hPair
  have hSum' : solidAngle.real (⋃ i, D i) = ∑ i, solidAngle.real (D i) := hSum
  have hUnion := measure_union hND (MeasurableSet.iUnion hM) (μ := solidAngle)
  have hTotal : solidAngle.real (N ∪ ⋃ i, D i) =
      solidAngle.real N + solidAngle.real (⋃ i, D i) := by
    change (solidAngle (N ∪ ⋃ i, D i)).toReal =
      (solidAngle N).toReal + (solidAngle (⋃ i, D i)).toReal
    rw [hUnion,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  have hCh := Set.union_subset hC (Set.iUnion_subset hCov)
  have hFree : contactFreeUnitDirections X o ⊆ (N ∪ ⋃ i, D i)ᶜ := by
    intro p hp hc
    exact Set.disjoint_left.mp (covered_contact_caps_disjoint_free X o) (hCh hc) hp
  have hM' := hN.union (MeasurableSet.iUnion hM)
  have hSplit := measureReal_inter_add_sdiff (μ := solidAngle) (s := Set.univ) (t := N ∪ ⋃ i, D i)
    hM' (measure_ne_top _ _)
  rw [Set.univ_inter,←Set.compl_eq_univ_diff,solidAngle_real_univ,hTotal,hSum'] at hSplit
  have H := measureReal_mono (μ:=solidAngle) hFree
  linarith only [H,hSplit]

theorem complete_wheel_area_from_south_panels {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u : ContactStarVertex X o) (d : Fintype.card (ActualShortNeighbor u) = 5)
    (hrim : ∀ i : Fin 5, (contactShortGraph X o).Adj
      (actualSortedWheelSites hX u d i.succ) (actualSortedWheelSites hX u d (i+1).succ))
    {n : ℕ} (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (lo hi w : Fin n → ℝ) (hlo : ∀ i, 0 < lo i) (hwidth : ∀ i, lo i ≤ hi i)
    (hhi : ∀ i, hi i ≤ 1) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ Real.pi/2)
    (hd : Pairwise (fun i j => Disjoint (Ico (lo i) (hi i)) (Ico (lo j) (hi j))))
    (hcert : ∀ i, w i = 0 ∨ (0.63:ℝ) ≤ latitudeDot (-hi i) (1/2) (Real.cos (w i))) :
    actualContactArea X o ≤ (158731/100000:ℝ)^2 *
      (2*Real.pi*(1+δ) - ∑ i, (hi i-lo i)*(2*Real.pi -
        ∑ j : Fin 5, max 0 (fivePositiveGap (sortedWheelBearing hX u d) j-2*w i))) := by
  classical
  let N := unitCap (contactStarRay u) δ
  let C := ⋃ v : ContactStarVertex X o, unitCap (contactStarRay v) 0.63
  let g := fivePositiveGap (sortedWheelBearing hX u d)
  have hC : N ⊆ C := (show N ⊆ unitCap (contactStarRay u) 0 from
    fun _ hp => hδ.le.trans hp).trans (sorted_complete_wheel_north_covered hX u d hrim)
  have hN := unitCap_real_area _ (contactStarRay_norm u) δ hδ hδ1
  have hPanels (i : Fin n) := sorted_wheel_south_panel hX u d hrim (lo i) (hi i) (w i)
    (hlo i) (hwidth i) (hhi i) (hw0 i) (hw1 i) (hcert i)
  choose D hM hCov hBand hArea using hPanels
  have hPair : Pairwise (fun i j => AEDisjoint solidAngle (D i) (D j)) := by
    intro i j hij
    apply Disjoint.aedisjoint
    exact Set.disjoint_left.mpr (fun p hp hq => Set.disjoint_left.mp (hd hij) (hBand i p hp) (hBand j p hq))
  have hND : Disjoint N (⋃ i, D i) := by
    apply Set.disjoint_left.mpr
    intro p hp H
    obtain ⟨i,hi'⟩ := Set.mem_iUnion.mp H
    have hs := (hBand i p hi').1
    have hn : δ ≤ ⟪(p:Pt),contactStarRay u⟫ := hp
    linarith only [hs,hn,hδ,hlo i]
  have hFree := free_area_of_disjoint_cap_parts N D
    (unitCap_isClosed _ _).measurableSet hM hPair hND hC hCov
  change solidAngle.real N = _ at hN
  simp_rw [hN,hArea] at hFree
  have hB : solidAngle.real (contactFreeUnitDirections X o) ≤
      2*Real.pi*(1+δ) - ∑ i, (hi i-lo i)*(2*Real.pi - ∑ j : Fin 5, max 0 (g j-2*w i)) := by
    linear_combination hFree
  exact mul_le_mul_of_nonneg_left hB (sq_nonneg _)

/-- Coverage from the hub cap and certified panels in both hemispheres.
The geometry requires five short spokes and makes no assumption on which
rim edges are short. Each northern panel ends at or below the hub cap. -/
theorem wheel_area_from_latitude_panels {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u : ContactStarVertex X o) (d : Fintype.card (ActualShortNeighbor u) = 5)
    {n : ℕ} (south : Fin n → Bool) (lo hi : Fin n → ℝ) (w : Fin n → Fin 5 → ℝ)
    (hlo : ∀ i, 0 < lo i) (hwidth : ∀ i, lo i ≤ hi i) (hhi : ∀ i, hi i ≤ 1)
    (hNorth : ∀ i, south i = false → hi i ≤ (0.63 : ℝ))
    (hw0 : ∀ i j, 0 ≤ w i j) (hw1 : ∀ i j, w i j ≤ Real.pi/2)
    (hd : ∀ i j, i ≠ j → south i = south j →
      Disjoint (Ico (lo i) (hi i)) (Ico (lo j) (hi j)))
    (hcert : ∀ i j, 0 < w i j → ∀ z ∈ Ico (lo i) (hi i), (0.63:ℝ) ≤
      latitudeDot (if south i then -z else z)
        ⟪contactStarRay u,sortedWheelRay hX u d j⟫ (Real.cos (w i j))) :
    actualContactArea X o ≤ (158731/100000:ℝ)^2 *
      (2*Real.pi*(1+0.63) - ∑ i, (hi i-lo i)*(2*Real.pi -
        ∑ j : Fin 5, max 0 (fivePositiveGap (sortedWheelBearing hX u d) j-w i j-w i (j+1)))) := by
  classical
  let N := unitCap (contactStarRay u) 0.63
  have hN := unitCap_real_area (contactStarRay u) (contactStarRay_norm u) 0.63 (by norm_num) (by norm_num)
  have hC : N ⊆ (⋃ v : ContactStarVertex X o, unitCap (contactStarRay v) 0.63) :=
    fun _ hp => Set.mem_iUnion.mpr ⟨u,hp⟩
  have hPanels (i : Fin n) := sorted_wheel_latitude_panel hX u d (south i) (lo i) (hi i) (w i)
    (hlo i) (hwidth i) (hhi i) (hw0 i) (hw1 i) (hcert i)
  choose D hM hCov hBand hArea using hPanels
  have hPair : Pairwise (fun i j => AEDisjoint solidAngle (D i) (D j)) := by
    intro i j hij
    apply Disjoint.aedisjoint
    apply Set.disjoint_left.mpr
    intro p hp hq
    have hp' := hBand i p hp
    have hq' := hBand j p hq
    by_cases h : south i = south j
    · rw [h] at hp'
      exact Set.disjoint_left.mp (hd i j hij h) hp' hq'
    · cases hi' : south i <;> cases hj' : south j
      · exact h (hi'.trans hj'.symm)
      · simp only [signedLatitudeHeight,hi',hj',Bool.false_eq_true,if_false,if_true] at hp' hq'
        linarith only [hp'.1,hq'.1,hlo i,hlo j]
      · simp only [signedLatitudeHeight,hi',hj',Bool.false_eq_true,if_false,if_true] at hp' hq'
        linarith only [hp'.1,hq'.1,hlo i,hlo j]
      · exact h (hi'.trans hj'.symm)
  have hND : Disjoint N (⋃ i, D i) := by
    apply Set.disjoint_left.mpr
    intro p hp H
    obtain ⟨i,hi'⟩ := Set.mem_iUnion.mp H
    have hs := hBand i p hi'
    have hn : (0.63 : ℝ) ≤ ⟪(p:Pt),contactStarRay u⟫ := hp
    cases h : south i
    · have hcap := hNorth i h
      simp [signedLatitudeHeight,h] at hs
      exact (not_lt_of_ge (hcap.trans hn)) hs.2
    · simp [signedLatitudeHeight,h] at hs
      linarith only [hs.1,hlo i,hn]
  have hFree := free_area_of_disjoint_cap_parts N D
    (unitCap_isClosed _ _).measurableSet hM hPair hND hC hCov
  change solidAngle.real N = _ at hN
  simp_rw [hN,hArea] at hFree
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linear_combination hFree

#print axioms complete_wheel_area_from_south_panels
#print axioms wheel_area_from_latitude_panels

end
end Erdos1084.PaperBUniform
