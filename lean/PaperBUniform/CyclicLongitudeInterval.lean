import PaperBUniform.SignedLatitudeBand

/-! A portion of a cyclic gap in the principal longitude chart. All
intervals are open at their ends, so adjacent portions are disjoint. -/
namespace Erdos1084.PaperBUniform

open Set MeasureTheory

noncomputable section

/-- Coordinates at offsets between `l` and `r` from principal longitude
`a`, with a possible single crossing of the chart boundary. -/
def cyclicLongitudeInterval (a l r : ℝ) : Set ℝ :=
  (Ioo (a+l) (a+r) ∪ Ioo (a+l-2*Real.pi) (a+r-2*Real.pi)) ∩ Ioo (-Real.pi) Real.pi

theorem cyclicLongitudeInterval_measurable (a l r : ℝ) :
    MeasurableSet (cyclicLongitudeInterval a l r) :=
  (measurableSet_Ioo.union measurableSet_Ioo).inter measurableSet_Ioo

theorem cyclicLongitudeInterval_subset_chart (a l r : ℝ) :
    cyclicLongitudeInterval a l r ⊆ Ioo (-Real.pi) Real.pi := fun _ h => h.2

private theorem interval_real_length {l r : ℝ} (h : l ≤ r) :
    volume.real (Ioo l r) = r-l := by
  rw [Measure.real,Real.volume_Ioo,ENNReal.toReal_ofReal (sub_nonneg.mpr h)]

theorem cyclicLongitudeInterval_real_length {a l r : ℝ}
    (ha0 : -Real.pi ≤ a) (ha1 : a ≤ Real.pi)
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 2*Real.pi) :
    volume.real (cyclicLongitudeInterval a l r) = r-l := by
  let x := a+l
  let y := a+r
  have hxy : x ≤ y := by unfold x y; linarith only [hlr]
  have hx : -Real.pi ≤ x := by unfold x; linarith only [ha0,hl]
  have hy : y ≤ 3*Real.pi := by unfold y; linarith only [ha1,hr]
  change volume.real ((Ioo x y ∪ Ioo (x-2*Real.pi) (y-2*Real.pi)) ∩ Ioo (-Real.pi) Real.pi) = _
  by_cases hY : y ≤ Real.pi
  · have hEq : (Ioo x y ∪ Ioo (x-2*Real.pi) (y-2*Real.pi)) ∩ Ioo (-Real.pi) Real.pi = Ioo x y := by
      ext z
      constructor
      · rintro ⟨hz,hchart⟩
        exact hz.elim id (fun H => False.elim (by linarith only [H.2,hchart.1,hY]))
      · intro hz
        exact ⟨Or.inl hz,hx.trans_lt hz.1,hz.2.trans_le hY⟩
    rw [hEq,interval_real_length hxy]
    dsimp [x,y]
    ring
  · by_cases hX : Real.pi ≤ x
    · have hEq : (Ioo x y ∪ Ioo (x-2*Real.pi) (y-2*Real.pi)) ∩ Ioo (-Real.pi) Real.pi =
          Ioo (x-2*Real.pi) (y-2*Real.pi) := by
        ext z
        constructor
        · rintro ⟨hz,hchart⟩
          exact hz.elim (fun H => False.elim (by linarith only [H.1,hchart.2,hX])) id
        · intro hz
          exact ⟨Or.inr hz,by linarith only [hz.1,hX],by linarith only [hz.2,hy]⟩
      rw [hEq,interval_real_length (sub_le_sub_right hxy _)]
      dsimp [x,y]
      ring
    · have hEq : (Ioo x y ∪ Ioo (x-2*Real.pi) (y-2*Real.pi)) ∩ Ioo (-Real.pi) Real.pi =
          Ioo x Real.pi ∪ Ioo (-Real.pi) (y-2*Real.pi) := by
        ext z
        constructor
        · rintro ⟨hz,hchart⟩
          rcases hz with H | H
          · exact Or.inl ⟨H.1,hchart.2⟩
          · exact Or.inr ⟨hchart.1,H.2⟩
        · rintro (H | H)
          · exact ⟨Or.inl ⟨H.1,H.2.trans (lt_of_not_ge hY)⟩,hx.trans_lt H.1,H.2⟩
          · exact ⟨Or.inr ⟨by linarith only [H.1,lt_of_not_ge hX],H.2⟩,
              H.1,by linarith only [H.2,hy]⟩
      have hd : Disjoint (Ioo x Real.pi) (Ioo (-Real.pi) (y-2*Real.pi)) := by
        apply Set.disjoint_left.mpr
        intro z hz hz'
        have hw : y-x ≤ 2*Real.pi := by unfold x y; linarith only [hl,hr]
        linarith only [hz.1,hz'.2,hw]
      rw [hEq,Measure.real,measure_union hd measurableSet_Ioo,ENNReal.toReal_add
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)]
      change volume.real (Ioo x Real.pi)+volume.real (Ioo (-Real.pi) (y-2*Real.pi)) = _
      rw [interval_real_length (le_of_lt (lt_of_not_ge hX)),
        interval_real_length (by linarith only [lt_of_not_ge hY])]
      dsimp [x,y]
      ring

theorem cyclicLongitudeInterval_disjoint {a l r l' r' : ℝ} (hl : 0 ≤ l)
    (hr' : r' ≤ 2*Real.pi) (h : r ≤ l') :
    Disjoint (cyclicLongitudeInterval a l r) (cyclicLongitudeInterval a l' r') := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  rcases hz.1 with H | H <;> rcases hz'.1 with H' | H'
  all_goals linarith only [hl,hr',h,H.1,H.2,H'.1,H'.2,Real.pi_pos]

theorem cyclicLongitudeInterval_disjoint_across {a b l r l' r' : ℝ}
    (h : a+r ≤ b+l') (h' : b+r' ≤ a+l+2*Real.pi) :
    Disjoint (cyclicLongitudeInterval a l r) (cyclicLongitudeInterval b l' r') := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  rcases hz.1 with H | H <;> rcases hz'.1 with H' | H'
  all_goals linarith only [h,h',H.1,H.2,H'.1,H'.2,Real.pi_pos]

#print axioms cyclicLongitudeInterval_real_length
#print axioms cyclicLongitudeInterval_disjoint

end
end Erdos1084.PaperBUniform
