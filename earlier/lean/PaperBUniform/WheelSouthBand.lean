import PaperBUniform.WheelLatitudeGeometry
import PaperBUniform.WheelBearings
import PaperBUniform.CyclicLongitudeInterval

/-! Measured latitude coverage on one panel. Each gap contributes the
parts within the certified widths of its endpoints, counted once even
when the two widths overlap. -/
namespace Erdos1084.PaperBUniform

open Classical Set MeasureTheory Chain3D Chain3D.PaperB PaperBCompletion
open scoped BigOperators RealInnerProductSpace

noncomputable section

private theorem cyclic_gap_endpoint_cos (a : Fin 5 → ℝ) (φ : ℝ) (i : Fin 5) :
    Real.cos (φ-(a i+fivePositiveGap a i)) = Real.cos (φ-a (i+1)) := by
  fin_cases i
  · congr 1
    change φ-(a 0+(a 1-a 0)) = φ-a 1
    ring
  · congr 1
    change φ-(a 1+(a 2-a 1)) = φ-a 2
    ring
  · congr 1
    change φ-(a 2+(a 3-a 2)) = φ-a 3
    ring
  · congr 1
    change φ-(a 3+(a 4-a 3)) = φ-a 4
    ring
  · change Real.cos (φ-(a 4+(a 0+2*Real.pi-a 4))) = Real.cos (φ-a 0)
    rw [show φ-(a 4+(a 0+2*Real.pi-a 4)) = (φ-a 0)-2*Real.pi by ring,
      Real.cos_sub_two_pi]

private theorem five_gap_before_later (a : Fin 5 → ℝ) (ha : StrictMono a)
    {i j : Fin 5} (hij : i < j) : a i + fivePositiveGap a i ≤ a j := by
  have h0 := ha (show (0:Fin 5)<1 by decide)
  have h1 := ha (show (1:Fin 5)<2 by decide)
  have h2 := ha (show (2:Fin 5)<3 by decide)
  have h3 := ha (show (3:Fin 5)<4 by decide)
  fin_cases i <;> fin_cases j <;> try (exfalso; exact (by decide : ¬(_ < _)) hij)
  all_goals norm_num [fivePositiveGap] <;> linarith only [h0,h1,h2,h3]

private theorem five_gap_before_next_turn (a : Fin 5 → ℝ) (ha : StrictMono a)
    (hRange : ∀ i, -Real.pi < a i ∧ a i ≤ Real.pi) (i j : Fin 5) :
    a j + fivePositiveGap a j ≤ a i + 2*Real.pi := by
  have he : a 0 ≤ a i := ha.monotone (Fin.zero_le i)
  have h0 := (hRange 0).1
  have h1 := (hRange 1).2
  have h2 := (hRange 2).2
  have h3 := (hRange 3).2
  have h4 := (hRange 4).2
  fin_cases j <;> norm_num [fivePositiveGap] <;> linarith only [he,h0,h1,h2,h3,h4]

private def coveredGapLongitudes (a g wL wR : ℝ) : Set ℝ :=
  cyclicLongitudeInterval a 0 (min wL g) ∪
    cyclicLongitudeInterval a (g-min wR (g-min wL g)) g

private theorem coveredGapLongitudes_subset (a g wL wR : ℝ) (hg : 0 ≤ g)
    (hwL : 0 ≤ wL) :
    coveredGapLongitudes a g wL wR ⊆ cyclicLongitudeInterval a 0 g := by
  have hdL : min wL g ≤ g := min_le_right _ _
  have hdL0 : 0 ≤ min wL g := le_min hwL hg
  have hdR : min wR (g-min wL g) ≤ g-min wL g := min_le_right _ _
  intro φ h
  rcases h with ⟨H,hφ⟩ | ⟨H,hφ⟩
  · refine ⟨?_,hφ⟩
    rcases H with H | H
    · exact Or.inl ⟨H.1,by linarith only [H.2,hdL]⟩
    · exact Or.inr ⟨H.1,by linarith only [H.2,hdL]⟩
  · refine ⟨?_,hφ⟩
    rcases H with H | H
    · exact Or.inl ⟨by linarith only [H.1,hdR,hdL0],H.2⟩
    · exact Or.inr ⟨by linarith only [H.1,hdR,hdL0],H.2⟩

private theorem coveredGapLongitudes_length {a g wL wR : ℝ}
    (ha0 : -Real.pi ≤ a) (ha1 : a ≤ Real.pi) (hg0 : 0 ≤ g) (hg1 : g ≤ 2*Real.pi)
    (hwL : 0 ≤ wL) (hwR : 0 ≤ wR) :
    volume.real (coveredGapLongitudes a g wL wR) = g-max 0 (g-wL-wR) := by
  let dL := min wL g
  let dR := min wR (g-dL)
  have hdL0 : 0 ≤ dL := le_min hwL hg0
  have hdL1 : dL ≤ g := min_le_right _ _
  have hdR0 : 0 ≤ dR := le_min hwR (sub_nonneg.mpr hdL1)
  have hdR1 : dR ≤ g-dL := min_le_right _ _
  have hd : Disjoint (cyclicLongitudeInterval a 0 dL) (cyclicLongitudeInterval a (g-dR) g) :=
    cyclicLongitudeInterval_disjoint le_rfl hg1 (by linarith only [hdR1])
  have hchart : volume (Ioo (-Real.pi) Real.pi) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hfin (l r : ℝ) : volume (cyclicLongitudeInterval a l r) ≠ ⊤ :=
    ne_top_of_le_ne_top hchart (measure_mono (cyclicLongitudeInterval_subset_chart a l r))
  change (volume (cyclicLongitudeInterval a 0 dL ∪ cyclicLongitudeInterval a (g-dR) g)).toReal = _
  rw [measure_union hd (cyclicLongitudeInterval_measurable _ _ _),ENNReal.toReal_add (hfin _ _) (hfin _ _)]
  change volume.real (cyclicLongitudeInterval a 0 dL)+volume.real (cyclicLongitudeInterval a (g-dR) g) = _
  rw [cyclicLongitudeInterval_real_length ha0 ha1 le_rfl hdL0 (hdL1.trans hg1),
    cyclicLongitudeInterval_real_length ha0 ha1 (by linarith only [hdR1,hdL0])
      (by linarith only [hdR0]) hg1]
  dsimp only [dL,dR]
  by_cases hL : wL ≤ g
  · rw [min_eq_left hL]
    by_cases hR : wR ≤ g-wL
    · rw [min_eq_left hR,max_eq_right (by linarith only [hR])]
      ring
    · rw [min_eq_right (le_of_not_ge hR),max_eq_left (by linarith only [not_le.mp hR])]
      ring
  · rw [min_eq_right (le_of_not_ge hL),sub_self,min_eq_right hwR,
      max_eq_left (by linarith only [not_le.mp hL,hwR])]
    ring

private theorem coveredGapLongitudes_cos (a : Fin 5 → ℝ) (i : Fin 5) (w : Fin 5 → ℝ) {φ : ℝ}
    (hwπ : ∀ j, w j ≤ Real.pi)
    (hφ : φ ∈ coveredGapLongitudes (a i) (fivePositiveGap a i) (w i) (w (i+1))) :
    (0 < w i ∧ Real.cos (w i) ≤ Real.cos (φ-a i)) ∨
      (0 < w (i+1) ∧ Real.cos (w (i+1)) ≤ Real.cos (φ-a (i+1))) := by
  let g := fivePositiveGap a i
  let dL := min (w i) g
  let dR := min (w (i+1)) (g-dL)
  have hdL : dL ≤ w i := min_le_left _ _
  have hdR : dR ≤ w (i+1) := min_le_left _ _
  have H (j : Fin 5) (x : ℝ) (hx : 0 ≤ x) (hx' : x < w j) :
      0 < w j ∧ Real.cos (w j) ≤ Real.cos x :=
    ⟨hx.trans_lt hx',Real.cos_le_cos_of_nonneg_of_le_pi hx (hwπ j) hx'.le⟩
  rcases hφ with ⟨h | h,_⟩ | ⟨h | h,_⟩
  · exact Or.inl (H i (φ-a i) (by linarith only [h.1]) (by linarith only [h.2,hdL]))
  · have hh := H i (φ-a i+2*Real.pi) (by linarith only [h.1]) (by linarith only [h.2,hdL])
    exact Or.inl (by rwa [Real.cos_add_two_pi] at hh)
  · obtain ⟨hp,hh⟩ := H (i+1) (a i+g-φ) (by linarith only [h.2]) (by linarith only [h.1,hdR])
    rw [← Real.cos_neg (a i+g-φ),neg_sub] at hh
    exact Or.inr ⟨hp,hh.trans_eq (cyclic_gap_endpoint_cos a φ i)⟩
  · obtain ⟨hp,hh⟩ := H (i+1) (a i+g-φ-2*Real.pi)
      (by linarith only [h.2]) (by linarith only [h.1,hdR])
    rw [Real.cos_sub_two_pi,← Real.cos_neg (a i+g-φ),neg_sub] at hh
    exact Or.inr ⟨hp,hh.trans_eq (cyclic_gap_endpoint_cos a φ i)⟩

/-- Integrate individual certified widths on either side of the equator.
An end with zero width contributes an empty interval. The formula also
applies across a gap whose endpoints do not form a short edge. -/
theorem sorted_wheel_latitude_panel {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u : ContactStarVertex X o) (d : Fintype.card (ActualShortNeighbor u) = 5)
    (south : Bool) (l r : ℝ) (w : Fin 5 → ℝ) (hl : 0 < l) (hlr : l ≤ r) (hr : r ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (hwπ : ∀ i, w i ≤ Real.pi/2)
    (hcert : ∀ i, 0 < w i → ∀ z ∈ Ico l r, (0.63 : ℝ) ≤
      latitudeDot (if south then -z else z) ⟪contactStarRay u,sortedWheelRay hX u d i⟫ (Real.cos (w i))) :
    ∃ D : Set UnitDirections, MeasurableSet D ∧
      D ⊆ (⋃ v : ContactStarVertex X o, unitCap (contactStarRay v) 0.63) ∧
      (∀ p ∈ D, signedLatitudeHeight south (contactStarRay u) (p:Pt) ∈ Ico l r) ∧
      solidAngle.real D = (r-l)*(2*Real.pi -
        ∑ i : Fin 5, max 0 (fivePositiveGap (sortedWheelBearing hX u d) i-w i-w (i+1))) := by
  let a := sortedWheelBearing hX u d
  let g := fivePositiveGap a
  let E (i : Fin 5) := coveredGapLongitudes (a i) (g i) (w i) (w (i+1))
  let A (i : Fin 5) := signedLatitudeBand south (contactStarRay u) l r (E i)
  have hRange (i : Fin 5) : -Real.pi < a i ∧ a i ≤ Real.pi :=
    ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩
  have hMono := sorted_wheel_bearing_strictMono hX u d
  have hg0 (i : Fin 5) : 0 ≤ g i := by
    change 0 ≤ fivePositiveGap (sortedWheelBearing hX u d) i
    rw [sorted_wheel_gap_eq_actual_angle]
    exact InnerProductGeometry.angle_nonneg _ _
  have hg1 (i : Fin 5) : g i ≤ 2*Real.pi := by
    have H : g i ≤ Real.pi := by
      change fivePositiveGap (sortedWheelBearing hX u d) i ≤ Real.pi
      rw [sorted_wheel_gap_eq_actual_angle]
      exact InnerProductGeometry.angle_le_pi _ _
    linarith only [H,Real.pi_pos]
  have hE (i : Fin 5) : MeasurableSet (E i) :=
    (cyclicLongitudeInterval_measurable _ _ _).union (cyclicLongitudeInterval_measurable _ _ _)
  have hChart (i : Fin 5) : E i ⊆ Ioo (-Real.pi) Real.pi := fun _ h =>
    (h.elim (fun hx => cyclicLongitudeInterval_subset_chart _ _ _ hx)
      (fun hx => cyclicLongitudeInterval_subset_chart _ _ _ hx))
  have hAd (i : Fin 5) : MeasurableSet (A i) :=
    signedLatitudeBand_measurable south _ (contactStarRay_norm u) l r _ (hE i)
  have hEd : Pairwise (fun i j => Disjoint (E i) (E j)) := by
    have H {i j : Fin 5} (hij : i < j) : Disjoint (E i) (E j) := by
      apply (cyclicLongitudeInterval_disjoint_across (a := a i) (b := a j) (l := 0) (r := g i)
        (l' := 0) (r' := g j)
        (by simpa only [add_zero] using five_gap_before_later a hMono hij)
        (by simpa only [add_zero] using five_gap_before_next_turn a hMono hRange i j)).mono
      · exact coveredGapLongitudes_subset _ _ _ _ (hg0 i) (hw i)
      · exact coveredGapLongitudes_subset _ _ _ _ (hg0 j) (hw j)
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact H h
    · exact (H h).symm
  have hDis : Pairwise (fun i j => AEDisjoint solidAngle (A i) (A j)) := by
    intro i j hij
    apply Disjoint.aedisjoint
    exact Set.disjoint_left.mpr (fun p hp hq => Set.disjoint_left.mp (hEd hij) hp.2 hq.2)
  have hSum : solidAngle.real (⋃ i, A i) = ∑ i, solidAngle.real (A i) :=
    finite_real_iUnion_aedisjoint solidAngle A hAd hDis
  have hAarea (i : Fin 5) : solidAngle.real (A i) = (r-l)*(g i-max 0 (g i-w i-w (i+1))) := by
    rw [signedLatitudeBand_real_area south _ (contactStarRay_norm u) l r hl hlr hr _ (hE i) (hChart i),
      coveredGapLongitudes_length (hRange i).1.le (hRange i).2 (hg0 i) (hg1 i) (hw i) (hw (i+1))]
  refine ⟨⋃ i, A i,MeasurableSet.iUnion hAd,?_,?_,?_⟩
  · intro p hp
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
    let z := signedLatitudeHeight south (contactStarRay u) (p:Pt)
    have hlat : z ∈ Ico l r := hi.1
    have hz : (if south then -z else z) = ⟪(p:Pt),contactStarRay u⟫ := by
      cases south <;> simp [z,signedLatitudeHeight]
    have hcos := coveredGapLongitudes_cos a i w
      (fun j => by linarith only [hwπ j,Real.pi_pos]) hi.2
    have hcovered (j : Fin 5) (hj : 0 < w j ∧
        Real.cos (w j) ≤ Real.cos (wheelLongitude (contactStarRay u) (p:Pt)-a j)) :
        p ∈ ⋃ v : ContactStarVertex X o, unitCap (contactStarRay v) 0.63 := by
      let v := actualFiveNeighborEquiv hX u d j
      have hlo : (1/3:ℝ) ≤ ⟪contactStarRay u,contactStarRay v.1⟫ := v.2.2.le
      have hhi := contactStarRay_inner_le_half hX u v.1 v.2.1
      have hArg : wheelLongitude (contactStarRay u) (contactStarRay v.1) = a j :=
        wheelLongitude_eq_oriented_angle _ _ (contactStarRay_norm u) (contactStarRay_norm v.1) hlo hhi
      have hwidth := hcert j hj.1 z hlat
      rw [hz] at hwidth
      change (0.63 : ℝ) ≤ latitudeDot ⟪(p:Pt),contactStarRay u⟫
        ⟪contactStarRay u,contactStarRay v.1⟫ (Real.cos (w j)) at hwidth
      apply Set.mem_iUnion.mpr
      refine ⟨v.1,?_⟩
      change (0.63:ℝ) ≤ ⟪(p:Pt),contactStarRay v.1⟫
      rw [unit_dot_from_wheel_coordinates _ _ _ (contactStarRay_norm u)
        (by simpa only [Metric.mem_sphere,dist_zero_right] using p.property)
        (contactStarRay_norm v.1),hArg,real_inner_comm (contactStarRay u) (contactStarRay v.1)]
      unfold latitudeDot at hwidth ⊢
      exact hwidth.trans (add_le_add_right
        (mul_le_mul_of_nonneg_left hj.2 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) _)
    exact hcos.elim (hcovered i) (hcovered (i+1))
  · intro p hp
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
    exact hi.1
  · rw [hSum]
    simp_rw [hAarea,← Finset.mul_sum,Finset.sum_sub_distrib]
    rw [show (∑ x : Fin 5, g x) = 2*Real.pi from five_positive_gap_sum a]

/-- The complete-wheel calculation uses a single common width and the
southern endpoint of the panel as a uniform dot-product certificate. -/
theorem sorted_wheel_south_panel {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u : ContactStarVertex X o) (d : Fintype.card (ActualShortNeighbor u) = 5)
    (hrim : ∀ i : Fin 5, (contactShortGraph X o).Adj
      (actualSortedWheelSites hX u d i.succ) (actualSortedWheelSites hX u d (i+1).succ))
    (l r w : ℝ) (hl : 0 < l) (hlr : l ≤ r) (hr : r ≤ 1)
    (hw : 0 ≤ w) (hwπ : w ≤ Real.pi/2)
    (hcert : w = 0 ∨ (0.63 : ℝ) ≤ latitudeDot (-r) (1/2) (Real.cos w)) :
    ∃ D : Set UnitDirections, MeasurableSet D ∧
      D ⊆ (⋃ v : ContactStarVertex X o, unitCap (contactStarRay v) 0.63) ∧
      (∀ p ∈ D, -⟪(p:Pt),contactStarRay u⟫ ∈ Ico l r) ∧
      solidAngle.real D = (r-l)*(2*Real.pi -
        ∑ i : Fin 5, max 0 (fivePositiveGap (sortedWheelBearing hX u d) i-2*w)) := by
  have h (i : Fin 5) (hpos : 0 < w) (z : ℝ) (hz : z ∈ Ico l r) :
      (0.63 : ℝ) ≤ latitudeDot (-z) ⟪contactStarRay u,sortedWheelRay hX u d i⟫ (Real.cos w) := by
    let v := actualFiveNeighborEquiv hX u d i
    have hlo : (1/3:ℝ) ≤ ⟪contactStarRay u,contactStarRay v.1⟫ := v.2.2.le
    have hhi := contactStarRay_inner_le_half hX u v.1 v.2.1
    have hcos0 : 0 ≤ Real.cos w :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith only [hw,Real.pi_pos],hwπ⟩
    have hq := hcert.resolve_left hpos.ne'
    exact hq.trans ((latitudeDot_southern_latitude_bound (hl.le.trans hz.1) hz.2.le hcos0).trans
      (latitudeDot_southern_height_bound (by linarith only [hl,hz.1])
        (by change 0 ≤ ⟪contactStarRay u,contactStarRay v.1⟫; linarith only [hlo]) hhi hcos0))
  obtain ⟨D,hD,hcover,hlat,harea⟩ :=
    sorted_wheel_latitude_panel hX u d true l r (fun _ => w) hl hlr hr
      (fun _ => hw) (fun _ => hwπ) h
  refine ⟨D,hD,hcover,hlat,?_⟩
  simpa only [show ∀ x : ℝ, x-w-w = x-2*w by intro x; ring] using harea

#print axioms sorted_wheel_latitude_panel
#print axioms sorted_wheel_south_panel

end
end Erdos1084.PaperBUniform
