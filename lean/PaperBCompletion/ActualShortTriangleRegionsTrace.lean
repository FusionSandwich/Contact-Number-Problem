import PaperBCompletion.ActualShortTriangleRegionsBoundary

/-! COMPLETE actual trace exclusion. A one-corner incident arc entering the
strict cone must cross the opposite original short edge. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace BigOperators
noncomputable section

private theorem shortTriangle_incident_a_clear {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) (z : ContactStarVertex X o)
    (haz : (contactShortGraph X o).Adj t.a z) (p : UnitDirections)
    (hp : p∈actualShortTriangleInterior hX t)
    (he : (p:Pt)∈contactShortArc t.a z) : False := by
  obtain ⟨A,B,hA,hB,hs,he⟩ := he
  have hpos (i : Fin 3) (hzero : shortTriangleCoord hX t (contactStarRay t.a) i=0) :
      0<shortTriangleCoord hX t (contactStarRay z) i := by
    by_contra hn
    have hz : shortTriangleCoord hX t (contactStarRay z) i≤0 := le_of_not_gt hn
    have H := hp i
    rw [he,rayPoint,map_smul,map_add,map_smul,map_smul] at H
    change 0<‖A • contactStarRay t.a+B • contactStarRay z‖⁻¹*
      (A*shortTriangleCoord hX t (contactStarRay t.a) i+B*shortTriangleCoord hX t (contactStarRay z) i) at H
    rw [hzero,mul_zero,zero_add] at H
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos
      (inv_nonneg.mpr (norm_nonneg _)) (mul_nonpos_of_nonneg_of_nonpos hB hz))) H
  have hv1 := shortTriangleCoord_vertex hX t 0 1
  have hv2 := shortTriangleCoord_vertex hX t 0 2
  change shortTriangleCoord hX t (contactStarRay t.a) 1=0 at hv1
  change shortTriangleCoord hX t (contactStarRay t.a) 2=0 at hv2
  have hz1 := hpos 1 hv1
  have hz2 := hpos 2 hv2
  have hzb : z≠t.b := by
    intro hz
    have H := shortTriangleCoord_vertex hX t 1 2
    change shortTriangleCoord hX t (contactStarRay t.b) 2=0 at H
    rw [hz,H] at hz2
    exact lt_irrefl _ hz2
  have hzc : z≠t.c := by
    intro hz
    have H := shortTriangleCoord_vertex hX t 2 1
    change shortTriangleCoord hX t (contactStarRay t.c) 1=0 at H
    rw [hz,H] at hz1
    exact lt_irrefl _ hz1
  have hout := shortTriangle_no_other_original_ray hX t z haz.1.symm hzb hzc
  have hz0 : shortTriangleCoord hX t (contactStarRay z) 0<0 := by
    by_contra hn
    apply hout
    intro i
    fin_cases i
    · exact le_of_not_gt hn
    · exact hz1.le
    · exact hz2.le
  let q := rayPoint ((-shortTriangleCoord hX t (contactStarRay z) 0) • contactStarRay t.a+contactStarRay z)
  have hq1 : q∈contactShortArc t.a z := by
    refine ⟨_,1,(neg_pos.mpr hz0).le,by norm_num,by linarith only [hz0],?_⟩
    simp only [one_smul]
    rfl
  have hraw : (-shortTriangleCoord hX t (contactStarRay z) 0) • contactStarRay t.a+contactStarRay z=
      shortTriangleCoord hX t (contactStarRay z) 1 • contactStarRay t.b+
      shortTriangleCoord hX t (contactStarRay z) 2 • contactStarRay t.c := by
    calc
      _=(-shortTriangleCoord hX t (contactStarRay z) 0) • contactStarRay t.a+
        (shortTriangleCoord hX t (contactStarRay z) 0 • contactStarRay t.a+
        shortTriangleCoord hX t (contactStarRay z) 1 • contactStarRay t.b+
        shortTriangleCoord hX t (contactStarRay z) 2 • contactStarRay t.c) :=
        congrArg (fun w : Pt=>(-shortTriangleCoord hX t (contactStarRay z) 0) • contactStarRay t.a+w)
          (shortTriangleCoord_reconstruct_three hX t (contactStarRay z))
      _=_ := by module
  have hq2 : q∈contactShortArc t.b t.c := by
    refine ⟨_,_,hz1.le,hz2.le,add_pos hz1 hz2,?_⟩
    change rayPoint _=rayPoint _
    rw [hraw]
  exact Set.disjoint_left.mp (actual_contact_edges_noncrossing hX t.a z t.b t.c haz t.bc
    t.ab.1 t.ac.1 hzb hzc) hq1 hq2

def ActualShortTriangle.rotate {X : Finset Pt} {o : Pt} (t : ActualShortTriangle X o) :
    ActualShortTriangle X o := ⟨t.b,t.c,t.a,t.bc,t.ab.symm,t.ac.symm⟩

theorem actualShortTriangleInterior_rotate {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) :
    actualShortTriangleInterior hX t.rotate=actualShortTriangleInterior hX t := by
  ext p
  rw [actualShortTriangleInterior_iff,actualShortTriangleInterior_iff]
  constructor
  · rintro ⟨A,B,C,hA,hB,hC,he⟩
    refine ⟨C,A,B,hC,hA,hB,?_⟩
    rw [he]
    change A • contactStarRay t.b+B • contactStarRay t.c+C • contactStarRay t.a=_
    module
  · rintro ⟨A,B,C,hA,hB,hC,he⟩
    refine ⟨B,C,A,hB,hC,hA,?_⟩
    change (p:Pt)=B • contactStarRay t.b+C • contactStarRay t.c+A • contactStarRay t.a
    rw [he]
    change A • contactStarRay t.a+B • contactStarRay t.b+C • contactStarRay t.c=_
    module

theorem actualShortTriangleInterior_subset_complement {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) :
    actualShortTriangleInterior hX t⊆actualComplement X o := by
  intro p hp ht
  rcases ht with hv|he
  · obtain ⟨z,rfl⟩ := hv
    exact shortTriangleInterior_no_original_vertex hX t z hp
  · obtain ⟨d,he⟩ := Set.mem_iUnion.mp he
    have incident (z w : ContactStarVertex X o) (hzw : (contactShortGraph X o).Adj z w)
        (he : (p:Pt)∈contactShortArc z w) (hz : z=t.a ∨ z=t.b ∨ z=t.c) : False := by
      rcases hz with rfl|rfl|rfl
      · exact shortTriangle_incident_a_clear hX t w hzw p hp he
      · have hp' : p∈actualShortTriangleInterior hX t.rotate := by rwa [actualShortTriangleInterior_rotate]
        exact shortTriangle_incident_a_clear hX t.rotate w hzw p hp' he
      · have hp' : p∈actualShortTriangleInterior hX t.rotate.rotate := by
          rw [actualShortTriangleInterior_rotate,actualShortTriangleInterior_rotate]
          exact hp
        exact shortTriangle_incident_a_clear hX t.rotate.rotate w hzw p hp' he
    by_cases hf : d.fst=t.a ∨ d.fst=t.b ∨ d.fst=t.c
    · exact incident d.fst d.snd d.adj he hf
    by_cases hs : d.snd=t.a ∨ d.snd=t.b ∨ d.snd=t.c
    · have he' : (p:Pt)∈contactShortArc d.snd d.fst := by
        change (p:Pt)∈minorArc (contactStarRay d.snd) (contactStarRay d.fst)
        rw [complementary_minorArc_comm]
        exact he
      exact incident d.snd d.fst d.adj.symm he' hs
    have clear (z : ContactStarVertex X o) (hzf : z≠d.fst) (hzs : z≠d.snd) :
        (158731/100000:ℝ)*⟪contactStarRay z,(p:Pt)⟫<1 :=
      actual_nonincident_physical_cap_clearance hX d.fst d.snd z d.adj hzf hzs (p:Pt) he
    have hfa : t.a≠d.fst := by intro h;exact hf (Or.inl h.symm)
    have hfb : t.b≠d.fst := by intro h;exact hf (Or.inr (Or.inl h.symm))
    have hfc : t.c≠d.fst := by intro h;exact hf (Or.inr (Or.inr h.symm))
    have hsa : t.a≠d.snd := by intro h;exact hs (Or.inl h.symm)
    have hsb : t.b≠d.snd := by intro h;exact hs (Or.inr (Or.inl h.symm))
    have hsc : t.c≠d.snd := by intro h;exact hs (Or.inr (Or.inr h.symm))
    obtain ⟨A,B,C,hA,hB,hC,hep⟩ := (actualShortTriangleInterior_iff hX t p).mp hp
    have hnorm : ‖(p:Pt)‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using p.property
    have hpRay : (p:Pt)=rayPoint (A • contactStarRay t.a+B • contactStarRay t.b+C • contactStarRay t.c) := by
      rw [←hep]
      simp only [rayPoint,hnorm,inv_one,one_smul]
    have H := actual_short_triangle_physical_coverage t.a t.b t.c t.ab t.ac t.bc A B C
      hA.le hB.le hC.le (by linarith only [hA,hB,hC])
    change 1<(158731/100000:ℝ)*⟪contactStarRay t.a,rayPoint _⟫ ∨
      1<(158731/100000:ℝ)*⟪contactStarRay t.b,rayPoint _⟫ ∨
      1<(158731/100000:ℝ)*⟪contactStarRay t.c,rayPoint _⟫ at H
    rw [←hpRay] at H
    rcases H with H|H|H
    · linarith only [H,clear t.a hfa hsa]
    · linarith only [H,clear t.b hfb hsb]
    · linarith only [H,clear t.c hfc hsc]

#print axioms actualShortTriangleInterior_rotate
#print axioms actualShortTriangleInterior_subset_complement
end
end Erdos1084.PaperBCompletion
