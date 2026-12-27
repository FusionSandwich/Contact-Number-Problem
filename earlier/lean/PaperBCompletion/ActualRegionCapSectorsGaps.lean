import PaperBCompletion.ActualDartRegionSurjectiveCoverage

/-! Literal principal-azimuth cyclic gaps: the wrapping gap is TWO open
intervals. They are disjoint and have exact lifted gap widths, including
one neighbour/full turn. No cyclic partition or measure premise is supplied. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
noncomputable section

def regionCyclicAzimuth {X : Finset Pt} {o : Pt} (u : ContactStarVertex X o)
    (i : DartAngleIndex u) : Set ℝ :=
  if i.val+1<(orientedIncidentAngleSet u).card then
    Ioo (dartAngleIndexValue u i) (dartAngleIndexValue u (dartNextAngleIndex i))
  else Ioo (dartAngleIndexValue u i) Real.pi ∪
    Ioo (-Real.pi) (dartAngleIndexValue u (dartNextAngleIndex i))

theorem regionCyclicAzimuth_measurable {X : Finset Pt} {o : Pt} (u : ContactStarVertex X o)
    (i : DartAngleIndex u) : MeasurableSet (regionCyclicAzimuth u i) := by
  unfold regionCyclicAzimuth
  split_ifs
  · exact measurableSet_Ioo
  · exact measurableSet_Ioo.union measurableSet_Ioo

theorem regionCyclicAzimuth_subset_chart {X : Finset Pt} {o : Pt} (u : ContactStarVertex X o)
    (i : DartAngleIndex u) : regionCyclicAzimuth u i⊆Ioo (-Real.pi) Real.pi := by
  intro phi hp
  have h0 := dartAngleIndexValue_principal u i
  have h1 := dartAngleIndexValue_principal u (dartNextAngleIndex i)
  unfold regionCyclicAzimuth at hp
  split_ifs at hp
  · exact ⟨lt_trans h0.1 hp.1,lt_of_lt_of_le hp.2 h1.2⟩
  · rcases hp with hp|hp
    · exact ⟨lt_trans h0.1 hp.1,hp.2⟩
    · exact ⟨hp.1,lt_of_lt_of_le hp.2 h1.2⟩

theorem regionCyclicAzimuth_real_length {X : Finset Pt} {o : Pt} (u : ContactStarVertex X o)
    (i : DartAngleIndex u) :
    volume.real (regionCyclicAzimuth u i)=dartCyclicSectorEnd u i-dartAngleIndexValue u i := by
  by_cases h : i.val+1<(orientedIncidentAngleSet u).card
  · have hn : 0≤dartAngleIndexValue u (dartNextAngleIndex i)-dartAngleIndexValue u i := by
      have H := dartCyclicSectorEnd_gt u i
      rw [dartCyclicSectorEnd,if_pos h] at H
      linarith
    rw [Measure.real,regionCyclicAzimuth,if_pos h,Real.volume_Ioo,ENNReal.toReal_ofReal hn,
      dartCyclicSectorEnd,if_pos h]
  · have hnext : (dartNextAngleIndex i).val=0 := by simp only [dartNextAngleIndex,dif_neg h]
    have hle : dartAngleIndexValue u (dartNextAngleIndex i)≤dartAngleIndexValue u i :=
      (dartAngleIndexValue_strictMono u).monotone (by change (dartNextAngleIndex i).val ≤ i.val;rw [hnext];exact Nat.zero_le _)
    have hd : Disjoint (Ioo (dartAngleIndexValue u i) Real.pi)
        (Ioo (-Real.pi) (dartAngleIndexValue u (dartNextAngleIndex i))) := by
      apply Set.disjoint_left.mpr
      intro phi hp hq
      exact (not_lt_of_ge hle) (lt_trans hp.1 hq.2)
    have hn0 : 0≤Real.pi-dartAngleIndexValue u i := sub_nonneg.mpr (dartAngleIndexValue_principal u i).2
    have hn1 : 0≤dartAngleIndexValue u (dartNextAngleIndex i)-(-Real.pi) :=
      sub_nonneg.mpr (dartAngleIndexValue_principal u (dartNextAngleIndex i)).1.le
    rw [Measure.real,regionCyclicAzimuth,if_neg h,measure_union hd measurableSet_Ioo,
      ENNReal.toReal_add (by rw [Real.volume_Ioo];exact ENNReal.ofReal_ne_top)
        (by rw [Real.volume_Ioo];exact ENNReal.ofReal_ne_top),
      Real.volume_Ioo,Real.volume_Ioo,ENNReal.toReal_ofReal hn0,ENNReal.toReal_ofReal hn1,
      dartCyclicSectorEnd,if_neg h]
    ring

private theorem regionCyclicAzimuth_disjoint_of_lt {X : Finset Pt} {o : Pt}
    (u : ContactStarVertex X o) (i j : DartAngleIndex u) (hij : i<j) :
    Disjoint (regionCyclicAzimuth u i) (regionCyclicAzimuth u j) := by
  have hijv : i.val<j.val := hij
  have hi : i.val+1<(orientedIncidentAngleSet u).card :=
    lt_of_le_of_lt (Nat.succ_le_of_lt hijv) j.isLt
  have hend : dartAngleIndexValue u (dartNextAngleIndex i)≤dartAngleIndexValue u j :=
    (dartAngleIndexValue_strictMono u).monotone (by
      change (dartNextAngleIndex i).val≤j.val
      simp only [dartNextAngleIndex,dif_pos hi]
      omega)
  apply Set.disjoint_left.mpr
  intro phi hp hq
  rw [regionCyclicAzimuth,if_pos hi] at hp
  by_cases hj : j.val+1<(orientedIncidentAngleSet u).card
  · rw [regionCyclicAzimuth,if_pos hj] at hq
    exact (not_lt_of_ge hend) (lt_trans hq.1 hp.2)
  · rw [regionCyclicAzimuth,if_neg hj] at hq
    rcases hq with hq|hq
    · exact (not_lt_of_ge hend) (lt_trans hq.1 hp.2)
    · have hnext : (dartNextAngleIndex j).val=0 := by simp only [dartNextAngleIndex,dif_neg hj]
      have hmin : dartAngleIndexValue u (dartNextAngleIndex j)≤dartAngleIndexValue u i :=
        (dartAngleIndexValue_strictMono u).monotone (by change (dartNextAngleIndex j).val ≤ i.val;rw [hnext];exact Nat.zero_le _)
      exact (not_lt_of_ge hmin) (lt_trans hp.1 hq.2)

theorem regionCyclicAzimuth_pairwiseDisjoint {X : Finset Pt} {o : Pt} (u : ContactStarVertex X o) :
    Pairwise (fun i j : DartAngleIndex u=>Disjoint (regionCyclicAzimuth u i) (regionCyclicAzimuth u j)) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact regionCyclicAzimuth_disjoint_of_lt u i j h
  · exact (regionCyclicAzimuth_disjoint_of_lt u j i h).symm

#print axioms regionCyclicAzimuth_subset_chart
#print axioms regionCyclicAzimuth_real_length
#print axioms regionCyclicAzimuth_pairwiseDisjoint
end
end Erdos1084.PaperBCompletion
