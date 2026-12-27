import PaperBCompletion.ActualTraceSubdivisionParameters

/-! Exact ORDER geometry on an ORIGINAL minor arc. Positive subarc
coefficients give strict parameter betweenness, and conversely. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 500000

theorem actualTraceSubdivision_arc_point_norm {X : Finset Pt} {o : Pt}
    (_hX : UnitSeparated X) (d : ActualStarDart X o) (t : ComplementaryArcInterval) :
    ‖complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd) t‖=1 :=
  rayPoint_norm_one _ (complementaryArcVector_norm_pos _ _ (contactStarRay_norm _) (contactStarRay_norm _) d.adj.2.le t)

private theorem trace_positive_weighted_between (α β s t r : ℝ)
    (hα : 0<α) (hβ : 0<β) (hst : s<t) (H : r*(α+β)=α*s+β*t) : s<r ∧ r<t := by
  have hs : 0<α+β := add_pos hα hβ
  have H0 : (r-s)*(α+β)=β*(t-s) := by rw [sub_mul,H];ring
  have H1 : (t-r)*(α+β)=α*(t-s) := by rw [sub_mul,H];ring
  exact ⟨sub_pos.mp ((mul_pos_iff_of_pos_right hs).mp (by rw [H0];exact mul_pos hβ (sub_pos.mpr hst))),
    sub_pos.mp ((mul_pos_iff_of_pos_right hs).mp (by rw [H1];exact mul_pos hα (sub_pos.mpr hst)))⟩

theorem actualTraceSubdivision_arc_weighted_parameter {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o) (s t r : ComplementaryArcInterval)
    (A B : ℝ) (hA : 0<A) (hB : 0<B)
    (he : complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd) r=
      A • complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd) s+
      B • complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd) t) :
    let α := A/‖complementaryArcVector (contactStarRay d.fst) (contactStarRay d.snd) s‖
    let β := B/‖complementaryArcVector (contactStarRay d.fst) (contactStarRay d.snd) t‖
    (r:ℝ)*(α+β)=α*(s:ℝ)+β*(t:ℝ) := by
  intro α β
  have hs := complementaryArcVector_norm_pos _ _ (contactStarRay_norm d.fst) (contactStarRay_norm d.snd) d.adj.2.le s
  have ht := complementaryArcVector_norm_pos _ _ (contactStarRay_norm d.fst) (contactStarRay_norm d.snd) d.adj.2.le t
  have hα : 0<α := div_pos hA hs
  have hβ : 0<β := div_pos hB ht
  have hsum : 0<α+β := add_pos hα hβ
  let m : ComplementaryArcInterval := ⟨(α*(s:ℝ)+β*(t:ℝ))/(α+β),
    div_nonneg (add_nonneg (mul_nonneg hα.le s.property.1) (mul_nonneg hβ.le t.property.1)) hsum.le,
    (div_le_one hsum).mpr (by
      have H0 := mul_le_of_le_one_right hα.le s.property.2
      have H1 := mul_le_of_le_one_right hβ.le t.property.2
      linarith only [H0,H1])⟩
  have hvec : complementaryArcVector (contactStarRay d.fst) (contactStarRay d.snd) m=
      (α+β)⁻¹ • (α • complementaryArcVector (contactStarRay d.fst) (contactStarRay d.snd) s+
        β • complementaryArcVector (contactStarRay d.fst) (contactStarRay d.snd) t) := by
    unfold complementaryArcVector
    dsimp only [m]
    match_scalars <;> field_simp [hsum.ne'] <;> ring
  have hscale : α • complementaryArcVector (contactStarRay d.fst) (contactStarRay d.snd) s+
      β • complementaryArcVector (contactStarRay d.fst) (contactStarRay d.snd) t=
      A • complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd) s+
      B • complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd) t := by
    simp only [complementaryArcPoint,rayPoint,smul_smul]
    rfl
  have hp : complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd) m=
      complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd) r := by
    change rayPoint (complementaryArcVector _ _ m)=_
    rw [hvec,hscale,rayPoint_pos_smul _ (inv_pos.mpr hsum),←he]
    simp only [rayPoint,actualTraceSubdivision_arc_point_norm hX d r,inv_one,one_smul]
  have hm : m=r := complementaryArcPoint_injective _ _ (contactStarRay_norm _) (contactStarRay_norm _)
    d.adj.2.le (contactStarRay_inner_le_half hX _ _ d.adj.1) hp
  have H := congrArg (fun z : ComplementaryArcInterval=>(z:ℝ)*(α+β)) hm
  change ((α*(s:ℝ)+β*(t:ℝ))/(α+β))*(α+β)=(r:ℝ)*(α+β) at H
  rw [div_mul_cancel₀ _ hsum.ne'] at H
  exact H.symm

theorem actualTraceSubdivision_arc_strict_between {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o) (s t r : ComplementaryArcInterval)
    (hst : s≠t) (A B : ℝ) (hA : 0<A) (hB : 0<B)
    (he : complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd) r=
      A • complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd) s+
      B • complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd) t) :
    ((s:ℝ)<r ∧ (r:ℝ)<t) ∨ ((t:ℝ)<r ∧ (r:ℝ)<s) := by
  let α := A/‖complementaryArcVector (contactStarRay d.fst) (contactStarRay d.snd) s‖
  let β := B/‖complementaryArcVector (contactStarRay d.fst) (contactStarRay d.snd) t‖
  have hα : 0<α := div_pos hA (complementaryArcVector_norm_pos _ _ (contactStarRay_norm _) (contactStarRay_norm _) d.adj.2.le s)
  have hβ : 0<β := div_pos hB (complementaryArcVector_norm_pos _ _ (contactStarRay_norm _) (contactStarRay_norm _) d.adj.2.le t)
  have H := actualTraceSubdivision_arc_weighted_parameter hX d s t r A B hA hB he
  change (r:ℝ)*(α+β)=α*(s:ℝ)+β*(t:ℝ) at H
  have hst' : (s:ℝ)≠(t:ℝ) := fun h=>hst (Subtype.ext h)
  obtain h|h := lt_or_gt_of_ne hst'
  · exact Or.inl (trace_positive_weighted_between α β s t r hα hβ h H)
  · apply Or.inr
    apply trace_positive_weighted_between β α t s r hβ hα h
    calc
      (r:ℝ)*(β+α)=(r:ℝ)*(α+β) := by ring
      _=α*(s:ℝ)+β*(t:ℝ) := H
      _=β*(t:ℝ)+α*(s:ℝ) := by ring

theorem actualTraceSubdivision_arc_between_positive {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o) (s r t : ComplementaryArcInterval)
    (hsr : (s:ℝ)<r) (hrt : (r:ℝ)<t) :
    ∃A B : ℝ,0<A ∧ 0<B ∧
      complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd) r=
      A • complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd) s+
      B • complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd) t := by
  have hst : (s:ℝ)<t := hsr.trans hrt
  have hden : 0<(t:ℝ)-s := sub_pos.mpr hst
  let lam := ((t:ℝ)-r)/((t:ℝ)-s)
  let mu := ((r:ℝ)-s)/((t:ℝ)-s)
  have hlam : 0<lam := div_pos (sub_pos.mpr hrt) hden
  have hmu : 0<mu := div_pos (sub_pos.mpr hsr) hden
  have hs := complementaryArcVector_norm_pos _ _ (contactStarRay_norm d.fst) (contactStarRay_norm d.snd) d.adj.2.le s
  have ht := complementaryArcVector_norm_pos _ _ (contactStarRay_norm d.fst) (contactStarRay_norm d.snd) d.adj.2.le t
  have hr := complementaryArcVector_norm_pos _ _ (contactStarRay_norm d.fst) (contactStarRay_norm d.snd) d.adj.2.le r
  have hvec : complementaryArcVector (contactStarRay d.fst) (contactStarRay d.snd) r=
      lam • complementaryArcVector (contactStarRay d.fst) (contactStarRay d.snd) s+
      mu • complementaryArcVector (contactStarRay d.fst) (contactStarRay d.snd) t := by
    unfold complementaryArcVector
    dsimp only [lam,mu]
    match_scalars <;> field_simp [hden.ne'] <;> ring
  refine ⟨‖complementaryArcVector (contactStarRay d.fst) (contactStarRay d.snd) r‖⁻¹*lam*
      ‖complementaryArcVector (contactStarRay d.fst) (contactStarRay d.snd) s‖,
    ‖complementaryArcVector (contactStarRay d.fst) (contactStarRay d.snd) r‖⁻¹*mu*
      ‖complementaryArcVector (contactStarRay d.fst) (contactStarRay d.snd) t‖,
    mul_pos (mul_pos (inv_pos.mpr hr) hlam) hs,mul_pos (mul_pos (inv_pos.mpr hr) hmu) ht,?_⟩
  change ‖complementaryArcVector _ _ r‖⁻¹ • complementaryArcVector _ _ r=_
  calc
    _ = ‖complementaryArcVector _ _ r‖⁻¹ •
        (lam • complementaryArcVector _ _ s + mu • complementaryArcVector _ _ t) :=
      congrArg (fun z : Pt => ‖complementaryArcVector _ _ r‖⁻¹ • z) hvec
    _ = _ := by
      simp only [complementaryArcPoint,rayPoint,smul_add,smul_smul]
      congr 1 <;> congr 1 <;> field_simp [hs.ne',ht.ne'] <;> ring

#print axioms actualTraceSubdivision_arc_point_norm
#print axioms actualTraceSubdivision_arc_weighted_parameter
#print axioms actualTraceSubdivision_arc_strict_between
#print axioms actualTraceSubdivision_arc_between_positive
end
end Erdos1084.PaperBCompletion
