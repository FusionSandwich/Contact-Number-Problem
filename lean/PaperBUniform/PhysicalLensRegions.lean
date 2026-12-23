import PaperBUniform.PhysicalHalfLens
import PaperBCompletion.ActualLensRegionAssignmentRegions

/-! Assign the physical-radius lenses to genuine regions. Scaling the
two cap axes lets the existing connected-half theorem apply at the
physical cutoff. A short edge's older strict midpoint witness then
identifies the region of the whole enlarged half. -/
namespace Erdos1084.PaperBUniform

open Set MeasureTheory Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace

noncomputable section

local notation "c₀" => (100000/158731:ℝ)

def physicalLensStrictHalf (u v n : Pt) : Set UnitDirections :=
  unitLens u v c₀ ∩ {p | 0 < ⟪(p:Pt),n⟫}

private theorem physical_lens_strict_half_isPreconnected (u v n : Pt) :
    IsPreconnected (physicalLensStrictHalf u v n) := by
  let g : ℝ := Real.sqrt (2/3)
  have hg : 0 < g := Real.sqrt_pos.mpr (by norm_num)
  let s := g / c₀
  have hs : 0 < s := div_pos hg (by norm_num)
  have hsc : s*c₀ = g := div_mul_cancel₀ _ (by norm_num)
  have hBound (p : UnitDirections) (a : Pt) :
      g ≤ ⟪(p:Pt),s • a⟫ ↔ c₀ ≤ ⟪(p:Pt),a⟫ := by
    rw [real_inner_smul_right]
    calc
      g ≤ s*⟪(p:Pt),a⟫ ↔ s*c₀ ≤ s*⟪(p:Pt),a⟫ := by rw [hsc]
      _ ↔ _ := mul_le_mul_iff_of_pos_left hs
  have heq : actualRLensStrictPos (s • u) (s • v) n = physicalLensStrictHalf u v n := by
    ext p
    change ((g ≤ ⟪(p:Pt),s • u⟫ ∧ g ≤ ⟪(p:Pt),s • v⟫) ∧ 0 < ⟪(p:Pt),n⟫) ↔
      ((c₀ ≤ ⟪(p:Pt),u⟫ ∧ c₀ ≤ ⟪(p:Pt),v⟫) ∧ 0 < ⟪(p:Pt),n⟫)
    rw [hBound p u,hBound p v]
  rw [←heq]
  exact actualRLensStrictPos_isPreconnected _ _ _

theorem physical_lens_isPreconnected (u v : Pt) : IsPreconnected (unitLens u v c₀) := by
  have hEq : physicalLensStrictHalf u v u = unitLens u v c₀ := by
    ext p
    change (p ∈ unitLens u v c₀ ∧ 0 < ⟪(p:Pt),u⟫) ↔ p ∈ unitLens u v c₀
    exact ⟨And.left,fun h => ⟨h,lt_of_lt_of_le (by norm_num) h.1⟩⟩
  rw [←hEq]
  exact physical_lens_strict_half_isPreconnected _ _ _

/-- The physical cap of a contact vertex misses every original short
arc whose two endpoints are different from that vertex. -/
theorem physical_cap_excludes_nonincident_arc {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (a : ContactStarVertex X o) (e : ActualStarDart X o)
    (ha : a ≠ e.fst) (hb : a ≠ e.snd) (p : UnitDirections)
    (hp : (p:Pt) ∈ contactShortArc e.fst e.snd) :
    p ∉ unitCap (contactStarRay a) c₀ := by
  intro h
  have hCap : c₀ ≤ ⟪(p:Pt),contactStarRay a⟫ := h
  have H := actual_nonincident_physical_cap_clearance hX e.fst e.snd a e.adj ha hb (p:Pt) hp
  rw [real_inner_comm] at H
  linarith only [H,hCap]

/-- At a point of the physical lens, the trace can only be the edge
joining the two centres. In particular the lens of a nonshort pair
avoids the whole original trace. -/
private theorem physical_lens_trace_edge {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (a b : ContactStarVertex X o) (hne : a ≠ b)
    (p : UnitDirections) (hp : p ∈ unitLens (contactStarRay a) (contactStarRay b) c₀)
    (ht : p ∈ actualSphericalTrace X o) :
    ∃ e : ActualStarDart X o, (p:Pt) ∈ contactShortArc e.fst e.snd ∧
      ((e.fst = a ∧ e.snd = b) ∨ (e.fst = b ∧ e.snd = a)) := by
  rcases ht with hv | he
  · obtain ⟨w,rfl⟩ := hv
    by_cases hwa : w = a
    · have hCap : c₀ ≤ ⟪contactStarRay w,contactStarRay b⟫ := hp.2
      have hwb : w ≠ b := fun h => hne (hwa.symm.trans h)
      exact False.elim ((not_le_of_gt ((contactStarRay_inner_le_half hX w b hwb).trans_lt
        (by norm_num))) hCap)
    · have hCap : c₀ ≤ ⟪contactStarRay w,contactStarRay a⟫ := hp.1
      exact False.elim
        ((not_le_of_gt ((contactStarRay_inner_le_half hX w a hwa).trans_lt
          (by norm_num))) hCap)
  · obtain ⟨e,hArc⟩ := Set.mem_iUnion.mp he
    have ends (z : ContactStarVertex X o) (hz : p ∈ unitCap (contactStarRay z) c₀) :
        z = e.fst ∨ z = e.snd := by
      by_contra! hn
      exact physical_cap_excludes_nonincident_arc hX z e hn.1 hn.2 p hArc hz
    refine ⟨e,hArc,?_⟩
    rcases ends a hp.1 with ha | ha <;> rcases ends b hp.2 with hb | hb
    · exact False.elim (hne (ha.trans hb.symm))
    · exact Or.inl ⟨ha.symm,hb.symm⟩
    · exact Or.inr ⟨hb.symm,ha.symm⟩
    · exact False.elim (hne (ha.trans hb.symm))

theorem physical_nonshort_lens_subset_complement {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (a b : ContactStarVertex X o) (hne : a ≠ b)
    (hNo : ¬ (contactShortGraph X o).Adj a b) :
    unitLens (contactStarRay a) (contactStarRay b) c₀ ⊆ actualComplement X o := by
  intro p hp ht
  obtain ⟨d,_,h | h⟩ := physical_lens_trace_edge hX a b hne p hp ht
  · exact hNo (by simpa only [h.1,h.2] using d.adj)
  · exact hNo (by simpa only [h.1,h.2] using d.adj.symm)

/-- A witness places the entirety of a nonshort lens in one genuine face. -/
theorem physical_nonshort_lens_subset_face {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (a b : ContactStarVertex X o) (hne : a ≠ b)
    (hNo : ¬ (contactShortGraph X o).Adj a b) (F : ActualComplementaryFace X o)
    {p : UnitDirections} (hp : p ∈ unitLens (contactStarRay a) (contactStarRay b) c₀)
    (hpF : p ∈ F.val) :
    unitLens (contactStarRay a) (contactStarRay b) c₀ ⊆ F.val := by
  rw [actualComplementaryFace_eq_region F hpF]
  exact (physical_lens_isPreconnected _ _).subset_connectedComponentIn hp
    (physical_nonshort_lens_subset_complement hX a b hne hNo)

theorem physical_nonshort_lens_other_face_zero {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (a b : ContactStarVertex X o) (hne : a ≠ b)
    (hNo : ¬ (contactShortGraph X o).Adj a b) (F G : ActualComplementaryFace X o)
    (hFG : F ≠ G) {p : UnitDirections}
    (hp : p ∈ unitLens (contactStarRay a) (contactStarRay b) c₀) (hpG : p ∈ G.val) :
    solidAngle.real (F.val ∩ unitLens (contactStarRay a) (contactStarRay b) c₀) = 0 := by
  have hSub := physical_nonshort_lens_subset_face hX a b hne hNo G hp hpG
  have hEmpty : F.val ∩ unitLens (contactStarRay a) (contactStarRay b) c₀ = ∅ := by
    ext w
    constructor
    · rintro ⟨hwF,hw⟩
      exact False.elim (Set.disjoint_left.mp (actualComplementaryFace_pairwiseDisjoint X o hFG)
        hwF (hSub hw))
    · intro hw
      exact False.elim hw
  rw [hEmpty]
  simp [Measure.real]

private theorem physical_strict_half_subset_complement {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (a b : ContactStarVertex X o) (hne : a ≠ b) (n : Pt)
    (ha : ⟪n,contactStarRay a⟫ = 0) (hb : ⟪n,contactStarRay b⟫ = 0) :
    physicalLensStrictHalf (contactStarRay a) (contactStarRay b) n ⊆ actualComplement X o := by
  intro p hp ht
  obtain ⟨e,hArc,hEnds⟩ := physical_lens_trace_edge hX a b hne p hp.1 ht
  have hu : ⟪n,contactStarRay e.fst⟫ = 0 := by
    rcases hEnds with h | h
    · rw [h.1]; exact ha
    · rw [h.1]; exact hb
  have hv : ⟪n,contactStarRay e.snd⟫ = 0 := by
    rcases hEnds with h | h
    · rw [h.2]; exact hb
    · rw [h.2]; exact ha
  obtain ⟨A,B,_,_,_,he⟩ := hArc
  have hz : ⟪(p:Pt),n⟫ = 0 := by
    rw [he,real_inner_comm n (rayPoint _),rayPoint_inner,inner_add_right,
      real_inner_smul_right,real_inner_smul_right,hu,hv]
    simp only [mul_zero,zero_add,zero_div]
  exact hp.2.ne' hz

private theorem physical_edge_negative_half_subset_right_region {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o) :
    physicalLensStrictHalf (contactStarRay d.fst) (contactStarRay d.snd) (-(actualDartLensNormal d)) ⊆
      (actualDartRightRegion hX d).val := by
  let n := actualDartLensNormal d
  have hNu : ⟪n,contactStarRay d.fst⟫ = 0 := by
    rw [real_inner_comm]
    exact rightTransportCross_orthogonal_left _ _
  have hNv : ⟪n,contactStarRay d.snd⟫ = 0 := by
    rw [real_inner_comm]
    exact rightTransportCross_orthogonal_right _ _
  let H := physicalLensStrictHalf (contactStarRay d.fst) (contactStarRay d.snd) (-n)
  have hSub : H ⊆ actualComplement X o :=
    physical_strict_half_subset_complement hX d.fst d.snd d.adj.ne (-n)
      (by rw [inner_neg_left,hNu,neg_zero]) (by rw [inner_neg_left,hNv,neg_zero])
  obtain ⟨p,hp,hpR⟩ := assignment_negative_lens_region_witness hX d
  have hc : c₀ ≤ Real.sqrt (2/3:ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
  have hpH : p ∈ H := by
    change (c₀ ≤ ⟪(p:Pt),contactStarRay d.fst⟫ ∧ c₀ ≤ ⟪(p:Pt),contactStarRay d.snd⟫) ∧
      0 < ⟪(p:Pt),-n⟫
    rw [inner_neg_right,neg_pos]
    exact ⟨⟨hc.trans hp.1.1,hc.trans hp.1.2⟩,hp.2⟩
  have hPC : IsPreconnected H := physical_lens_strict_half_isPreconnected _ _ _
  rw [actualComplementaryFace_eq_region (actualDartRightRegion hX d) hpR]
  exact hPC.subset_connectedComponentIn hpH hSub

private theorem physical_edge_positive_half_subset_reverse_region {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o) :
    physicalLensStrictHalf (contactStarRay d.fst) (contactStarRay d.snd) (actualDartLensNormal d) ⊆
      (actualDartRightRegion hX d.symm).val := by
  have heq : physicalLensStrictHalf (contactStarRay d.fst) (contactStarRay d.snd) (actualDartLensNormal d) =
      physicalLensStrictHalf (contactStarRay d.snd) (contactStarRay d.fst) (-(actualDartLensNormal d.symm)) := by
    have hN : actualDartLensNormal d.symm = -actualDartLensNormal d :=
      rightCross_antisymm _ _
    rw [hN,neg_neg]
    unfold physicalLensStrictHalf unitLens
    rw [Set.inter_comm (unitCap (contactStarRay d.fst) c₀) (unitCap (contactStarRay d.snd) c₀)]
  rw [heq]
  exact physical_edge_negative_half_subset_right_region hX d.symm

theorem physical_edge_lens_point_either_region {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o) (p : UnitDirections)
    (hp : p ∈ unitLens (contactStarRay d.fst) (contactStarRay d.snd) c₀)
    (hOff : ⟪(p:Pt),actualDartLensNormal d⟫ ≠ 0) :
    p ∈ (actualDartRightRegion hX d).val ∨ p ∈ (actualDartRightRegion hX d.symm).val := by
  rcases lt_or_gt_of_ne hOff with h | h
  · exact Or.inl (physical_edge_negative_half_subset_right_region hX d
      ⟨hp, by change 0 < ⟪(p:Pt),-actualDartLensNormal d⟫; rw [inner_neg_right]; exact neg_pos.mpr h⟩)
  · exact Or.inr (physical_edge_positive_half_subset_reverse_region hX d ⟨hp,h⟩)

/-- A region different from the reverse dart region can receive at most
half of the physical lens. -/
theorem physical_edge_lens_region_le_half {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o) (F : ActualComplementaryFace X o)
    (hReverse : F ≠ actualDartRightRegion hX d.symm) :
    solidAngle.real (F.val ∩ unitLens (contactStarRay d.fst) (contactStarRay d.snd) c₀) ≤
      solidAngle.real (unitLens (contactStarRay d.fst) (contactStarRay d.snd) c₀)/2 := by
  let n := actualDartLensNormal d
  have hSub : F.val ∩ unitLens (contactStarRay d.fst) (contactStarRay d.snd) c₀ ⊆
      unitLens (contactStarRay d.fst) (contactStarRay d.snd) c₀ ∩ {p : UnitDirections | 0 ≤ ⟪(p:Pt),-n⟫} := by
    rintro p ⟨hpF,hp⟩
    refine ⟨hp,?_⟩
    change 0 ≤ ⟪(p:Pt),-n⟫
    rw [inner_neg_right,neg_nonneg]
    by_contra! h
    exact Set.disjoint_left.mp (actualComplementaryFace_pairwiseDisjoint X o hReverse)
      hpF (physical_edge_positive_half_subset_reverse_region hX d ⟨hp,h⟩)
  have hNu : ⟪-n,contactStarRay d.fst⟫ = 0 := by
    rw [inner_neg_left,real_inner_comm _ n,show ⟪contactStarRay d.fst,n⟫ = 0 from
      rightTransportCross_orthogonal_left _ _,neg_zero]
  have hNv : ⟪-n,contactStarRay d.snd⟫ = 0 := by
    rw [inner_neg_left,real_inner_comm _ n,show ⟪contactStarRay d.snd,n⟫ = 0 from
      rightTransportCross_orthogonal_right _ _,neg_zero]
  exact (measureReal_mono hSub).trans_eq (unit_lens_positive_half_real_area _ _ (-n) c₀
    (neg_ne_zero.mpr (actualDartLensNormal_ne_zero hX d)) hNu hNv)

theorem physical_edge_lens_region_zero {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o) (F : ActualComplementaryFace X o)
    (hForward : F ≠ actualDartRightRegion hX d) (hReverse : F ≠ actualDartRightRegion hX d.symm) :
    solidAngle.real (F.val ∩ unitLens (contactStarRay d.fst) (contactStarRay d.snd) c₀) = 0 := by
  let n := actualDartLensNormal d
  have hSub : F.val ∩ unitLens (contactStarRay d.fst) (contactStarRay d.snd) c₀ ⊆ triangleEquator n := by
    rintro p ⟨hpF,hp⟩
    change ⟪(p:Pt),n⟫ = 0
    apply le_antisymm
    · by_contra! h
      exact Set.disjoint_left.mp (actualComplementaryFace_pairwiseDisjoint X o hReverse)
        hpF (physical_edge_positive_half_subset_reverse_region hX d ⟨hp,h⟩)
    · by_contra! h
      have hn : 0 < ⟪(p:Pt),-n⟫ := by rw [inner_neg_right,neg_pos]; exact h
      exact Set.disjoint_left.mp (actualComplementaryFace_pairwiseDisjoint X o hForward)
        hpF (physical_edge_negative_half_subset_right_region hX d ⟨hp,hn⟩)
  have H := measure_mono_null hSub (solidAngle_equator_zero n (actualDartLensNormal_ne_zero hX d))
  simp [Measure.real,H]

#print axioms physical_nonshort_lens_subset_complement
#print axioms physical_nonshort_lens_other_face_zero
#print axioms physical_edge_lens_region_le_half
#print axioms physical_edge_lens_region_zero
#print axioms physical_lens_isPreconnected

end
end Erdos1084.PaperBUniform
