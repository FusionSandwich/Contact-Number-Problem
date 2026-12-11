import PaperBUniform.MarkedWheelGeometry

/-! The cap census uses the original seven vertices, with each unordered
pair entered exactly once. The five diagonals have zero lens by the actual
wheel bearings. The external ray accounts for the six remaining pairs. -/
namespace Erdos1084.PaperBUniform

open Classical Set MeasureTheory BigOperators Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 850000

private def rimLabel (i : Fin 5) : Fin 7 := i.succ.castSucc

private theorem wheel_pair_sum (A : Fin 7 → Fin 7 → ℝ) (hs : ∀ i j, A i j = A j i) :
    (∑ i : Fin 7, ∑ j : Fin 7, if i < j then A i j else 0) =
      (∑ i : Fin 5, A 0 (rimLabel i)) + (∑ i : Fin 5, A (rimLabel i) (rimLabel (i+1))) +
        (∑ i : Fin 5, A (rimLabel i) (rimLabel (i+2))) +
        (∑ i : Fin 5, A (Fin.last 6) (rimLabel i)) + A (Fin.last 6) 0 := by
  simp (config := {decide := true}) only [Fin.sum_univ_succ, Fin.sum_univ_zero,
    if_true, if_false, add_zero, zero_add]
  change _ = (A 0 1 + (A 0 2 + (A 0 3 + (A 0 4 + A 0 5)))) +
    (A 1 2 + (A 2 3 + (A 3 4 + (A 4 5 + A 5 1)))) +
    (A 1 3 + (A 2 4 + (A 3 5 + (A 4 1 + A 5 2)))) +
    (A 6 1 + (A 6 2 + (A 6 3 + (A 6 4 + A 6 5)))) + A 6 0
  rw [hs 5 1, hs 4 1, hs 5 2, hs 6 1, hs 6 2, hs 6 3, hs 6 4, hs 6 5, hs 6 0]
  ring_nf
  change A 0 1 + A 0 2 + A 0 3 + A 0 4 + A 0 5 + A 0 6 +
    A 1 2 + A 1 3 + A 1 4 + A 1 5 + A 1 6 +
    A 2 3 + A 2 4 + A 2 5 + A 2 6 +
    A 3 4 + A 3 5 + A 3 6 + A 4 5 + A 4 6 + A 5 6 = _
  ring

def markedWheelLens {X : Finset Pt} {o : Pt} {hX : UnitSeparated X}
    (_W : MarkedWheel (o:=o) hX) (g : ℝ) (v w : ContactStarVertex X o) : ℝ :=
  solidAngle.real (unitLens (contactStarRay v) (contactStarRay w) g)

theorem marked_wheel_cap_pair_bound {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (W : MarkedWheel (o:=o) hX) (hseven : Fintype.card (ContactStarVertex X o) = 7)
    (g : ℝ) (hg : 0 < g) (hg1 : g ≤ 1) (ht : -(1/8:ℝ) ≤ 2*g^2-1) :
    solidAngle.real (intermediateFree X o g) ≤
      4*Real.pi-7*(2*Real.pi*(1-g)) +
      (∑ i : Fin 5, markedWheelLens W g W.hub (W.rim i)) +
      (∑ i : Fin 5, markedWheelLens W g (W.rim i) (W.rim (i+1))) +
      (∑ i : Fin 5, markedWheelLens W g W.outside (W.rim i)) +
        markedWheelLens W g W.outside W.hub := by
  let e := W.enumeration hseven
  let cap := fun i : Fin 7 => unitCap (contactStarRay (e i)) g
  let A := fun i j : Fin 7 => solidAngle.real (cap i ∩ cap j)
  have hS (i j : Fin 7) : A i j = A j i := by unfold A; rw [Set.inter_comm]
  have hE0 : e 0 = W.hub := by
    change (Fin.snoc (actualSortedWheelSites hX W.hub W.degree) W.outside :
      Fin 7 → ContactStarVertex X o) ((0:Fin 6).castSucc) = _
    rw [Fin.snoc_castSucc]
    rfl
  have hE (i : Fin 5) : e (rimLabel i) = W.rim i := by
    change (Fin.snoc (actualSortedWheelSites hX W.hub W.degree) W.outside :
      Fin 7 → ContactStarVertex X o) i.succ.castSucc = _
    rw [Fin.snoc_castSucc]
    rfl
  have hF : e (Fin.last 6) = W.outside := by
    change (Fin.snoc (actualSortedWheelSites hX W.hub W.degree) W.outside :
      Fin 7 → ContactStarVertex X o) (Fin.last 6) = _
    rw [Fin.snoc_last]
  have hpair : finiteCapPairSum solidAngle cap =
      (∑ i : Fin 5, markedWheelLens W g W.hub (W.rim i)) +
      (∑ i : Fin 5, markedWheelLens W g (W.rim i) (W.rim (i+1))) +
      (∑ i : Fin 5, markedWheelLens W g (W.rim i) (W.rim (i+2))) +
      (∑ i : Fin 5, markedWheelLens W g W.outside (W.rim i)) +
        markedWheelLens W g W.outside W.hub := by
    change (∑ i : Fin 7, ∑ j : Fin 7, if i < j then A i j else 0) = _
    rw [wheel_pair_sum A hS]
    unfold A cap markedWheelLens unitLens
    simp only [hE0,hE,hF]
  have hdiag (i : Fin 5) : markedWheelLens W g (W.rim i) (W.rim (i+2)) = 0 := by
    unfold markedWheelLens Measure.real
    have hd : ⟪contactStarRay (W.rim i),contactStarRay (W.rim (i+2))⟫ ≤ -(1/8:ℝ) :=
      sorted_wheel_diagonal_dot_le hX W.hub W.degree i
    have hn := intermediate_lens_null_below_threshold _ _
      (contactStarRay_norm (W.rim i)) (contactStarRay_norm (W.rim (i+2))) g hg (hd.trans ht)
    simpa only [ENNReal.toReal_zero] using congrArg ENNReal.toReal hn
  have hu : (⋃ i, cap i) = ⋃ v : ContactStarVertex X o, unitCap (contactStarRay v) g := by
    ext w
    simp only [Set.mem_iUnion]
    constructor
    · exact fun ⟨i,hi⟩ => ⟨e i,hi⟩
    · rintro ⟨v,hv⟩
      obtain ⟨i,rfl⟩ := e.surjective v
      exact ⟨i,hv⟩
  have hcap (i : Fin 7) : solidAngle.real (cap i) = 2*Real.pi*(1-g) :=
    unitCap_real_area _ (contactStarRay_norm _) g hg hg1
  have H := finite_cap_free_bonferroni solidAngle 7 cap (fun i => (unitCap_isClosed _ _).measurableSet)
  rw [hu,solidAngle_real_univ,hpair] at H
  simp_rw [hcap,hdiag] at H
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
    Finset.sum_const_zero,add_zero] at H
  change solidAngle.real (intermediateFree X o g) ≤ _ at H
  linarith only [H]

#print axioms marked_wheel_cap_pair_bound
end
end Erdos1084.PaperBUniform
