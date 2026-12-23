import PaperBUniform.PhysicalLensRegions
import PaperBCompletion.ActualOriginalFaceFrontierVertex
import Mathlib.Tactic.Module

/-! A direction inside a physical cap can approach its centre along the
normalized chord. Until the endpoint, the chord stays in its original
face. This detects cap centres missing from the original face walk. -/
namespace Erdos1084.PaperBUniform

open Set MeasureTheory Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace

noncomputable section

local notation "c₀" => (100000/158731:ℝ)

theorem complementary_arc_zero_mem_closure_positive :
    (⟨0,by norm_num⟩ : ComplementaryArcInterval) ∈
      closure {t : ComplementaryArcInterval | 0 < (t:ℝ)} := by
  let S : Set ComplementaryArcInterval := {t | 0 < (t:ℝ)}
  have hImage : (Subtype.val : ComplementaryArcInterval → ℝ) '' S = Ioc 0 1 := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨ht,t.2.2⟩
    · intro hx
      exact ⟨⟨x,hx.1.le,hx.2⟩,hx.1,rfl⟩
  have hInd : Topology.IsInducing (Subtype.val : ComplementaryArcInterval → ℝ) := ⟨rfl⟩
  change (⟨0,by norm_num⟩ : ComplementaryArcInterval) ∈ closure S
  rw [hInd.closure_eq_preimage_closure_image,hImage,closure_Ioc (by norm_num : (0:ℝ) ≠ 1)]
  exact ⟨le_rfl, by norm_num⟩

private theorem vertex_in_physical_cap {X : Finset Pt} {o : Pt} (u : ContactStarVertex X o) :
    complementaryVertexDirection u ∈ unitCap (contactStarRay u) c₀ := by
  change c₀ ≤ ⟪contactStarRay u,contactStarRay u⟫
  rw [real_inner_self_eq_norm_sq,contactStarRay_norm]
  norm_num

private theorem original_point_mem_incident_arc {u v p : Pt}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hp : ‖p‖ = 1)
    (hlo : (1/3:ℝ) ≤ ⟪u,v⟫) (hhi : ⟪u,v⟫ ≤ 1/2) (hCap : c₀ ≤ ⟪p,u⟫)
    (t : ComplementaryArcInterval) (ht : 0 < (t:ℝ))
    (hArc : complementaryArcPoint u p t ∈ minorArc u v) : p ∈ minorArc u v := by
  have hThird : (1/3:ℝ) ≤ ⟪u,p⟫ := by
    rw [real_inner_comm]
    linarith only [hCap]
  let W := complementaryArcVector u p t
  have hW := complementaryArcVector_norm_pos u p hu hp hThird t
  obtain ⟨a,b,ha,hb,hab,he⟩ := hArc
  let Y := a • u+b • v
  have hY : 0 < ‖Y‖ := by
    have H := short_arc_norm_lower u v hu hv hlo a b ha hb hab
    unfold Y
    linarith only [H,hab]
  let k := ‖W‖/‖Y‖
  have hk : 0 < k := div_pos hW hY
  have hWY : W = k • Y := by
    have H := congrArg (fun x : Pt => ‖W‖ • x) he
    change ‖W‖ • rayPoint W = ‖W‖ • rayPoint Y at H
    rw [rayPoint_reconstruct W hW,rayPoint,smul_smul] at H
    simpa only [k,div_eq_mul_inv] using H
  let A := ((t:ℝ)⁻¹)*(k*a-(1-(t:ℝ)))
  let B := ((t:ℝ)⁻¹)*(k*b)
  have hP : p = A • u+B • v := by
    symm
    calc
      A • u+B • v = (t:ℝ)⁻¹ • (k • Y-(1-(t:ℝ)) • u) := by
        unfold A B Y
        module
      _ = (t:ℝ)⁻¹ • ((t:ℝ) • p) := by
        rw [←hWY]
        change (t:ℝ)⁻¹ • ((1-(t:ℝ)) • u+(t:ℝ) • p-(1-(t:ℝ)) • u) = _
        congr 1
        abel
      _ = p := by rw [smul_smul,inv_mul_cancel₀ ht.ne',one_smul]
  have hB : 0 ≤ B := mul_nonneg (inv_nonneg.mpr ht.le) (mul_nonneg hk.le hb)
  have hA : 0 < A := by
    by_contra! hA
    let z := ⟪u,v⟫
    have hz0 : 0 ≤ z := (by norm_num : (0:ℝ) ≤ 1/3).trans hlo
    have hz1 : 0 ≤ 1-z^2 := by
      have H := mul_nonneg (show 0 ≤ 1-z by linarith only [hhi]) (show 0 ≤ 1+z by linarith only [hz0])
      nlinarith only [H]
    have hPV : ⟪p,v⟫ ≤ 1 := by simpa only [hp,hv,one_mul] using real_inner_le_norm p v
    have hRelation : ⟪p,u⟫-z*⟪p,v⟫ = A*(1-z^2) := by
      rw [hP]
      simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hu,hv,
        one_pow,mul_one,real_inner_comm u v]
      change A+B*z-z*(A*z+B) = _
      ring
    have H := mul_nonpos_of_nonpos_of_nonneg hA hz1
    have H' := mul_le_mul_of_nonneg_left hPV hz0
    change z ≤ 1/2 at hhi
    linarith only [H,H',hRelation,hhi,hCap]
  refine ⟨A,B,hA.le,hB,by linarith only [hA,hB],?_⟩
  rw [←hP,rayPoint,hp,inv_one,one_smul]

/-- A cap meeting an open original face gives a boundary vertex of
that same face, even when the cap is larger than the small radius-R cap. -/
theorem physical_cap_centre_mem_frontier {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) [Nontrivial (ContactStarVertex X o)]
    (hconn : (contactShortGraph X o).Connected) (F : ActualComplementaryFace X o)
    (u : ContactStarVertex X o) {p : UnitDirections} (hpF : p ∈ F.val)
    (hp : p ∈ unitCap (contactStarRay u) c₀) :
    complementaryVertexDirection u ∈ frontier F.val := by
  let U := contactStarRay u
  have hU := contactStarRay_norm u
  have hP := direction_norm p
  have hp' : c₀ ≤ ⟪U,(p:Pt)⟫ := by rw [real_inner_comm]; exact hp
  have hThird : (1/3:ℝ) ≤ ⟪U,(p:Pt)⟫ := by linarith only [hp']
  let f := complementarySphereArcPoint U (p:Pt) hU hP hThird
  have hf : Continuous f := (complementaryArcPoint_continuous _ _ hU hP hThird).subtype_mk _
  have hCap (t : ComplementaryArcInterval) : f t ∈ unitCap U c₀ := by
    let W := complementaryArcVector U (p:Pt) t
    have hNorm : ‖W‖ ≤ 1 := by
      have H := norm_add_le ((1-(t:ℝ)) • U) ((t:ℝ) • (p:Pt))
      change ‖W‖ ≤ _ at H
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr t.2.2),abs_of_nonneg t.2.1,hU,hP] at H
      linarith only [H]
    have hNum : c₀ ≤ ⟪U,W⟫ := by
      unfold W complementaryArcVector
      rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
        hU,one_pow,mul_one]
      have H := mul_le_mul_of_nonneg_left hp' t.2.1
      have H' := mul_le_mul_of_nonneg_right (show c₀ ≤ (1:ℝ) by norm_num)
        (sub_nonneg.mpr t.2.2)
      linarith only [H,H']
    change c₀ ≤ ⟪rayPoint W,U⟫
    rw [real_inner_comm (U) (rayPoint W),rayPoint_inner]
    have H := mul_le_mul_of_nonneg_left hNorm (show 0 ≤ c₀ by norm_num)
    apply (le_div_iff₀ (complementaryArcVector_norm_pos _ _ hU hP hThird t)).mpr
    linarith only [H,hNum]
  have hpComp := originalFrontier_face_subset_complement F hpF
  have hIncident (t : ComplementaryArcInterval) (ht : 0 < (t:ℝ))
      (d : ActualStarDart X o) (hd : u = d.fst ∨ u = d.snd)
      (hArc : (f t:Pt) ∈ contactShortArc d.fst d.snd) : False := by
    have hStep {v : ContactStarVertex X o} (hv : (contactShortGraph X o).Adj u v)
        (hV : (f t:Pt) ∈ contactShortArc u v) : (p:Pt) ∈ contactShortArc u v :=
      original_point_mem_incident_arc hU (contactStarRay_norm v) hP hv.2.le
        (contactStarRay_inner_le_half hX u v hv.ne) hp t ht hV
    apply hpComp
    apply Or.inr
    apply Set.mem_iUnion.mpr
    refine ⟨d,?_⟩
    rcases hd with hd | hd
    · have hD : (contactShortGraph X o).Adj u d.snd := hd.symm ▸ d.adj
      have h := hStep hD (by rwa [hd])
      rwa [hd] at h
    · have hD : (contactShortGraph X o).Adj u d.fst := hd.symm ▸ d.adj.symm
      have h := hStep hD (by
        change (f t:Pt) ∈ minorArc (contactStarRay u) (contactStarRay d.fst)
        rwa [hd,complementary_minorArc_comm])
      change (p:Pt) ∈ minorArc (contactStarRay d.fst) (contactStarRay d.snd)
      rw [complementary_minorArc_comm,←hd]
      exact h
  let S : Set ComplementaryArcInterval := {t | 0 < (t:ℝ)}
  have hAvoid : f '' S ⊆ actualComplement X o := by
    rintro q ⟨t,ht,rfl⟩ hTrace
    rcases hTrace with hVertex | hArc
    · obtain ⟨w,hw⟩ := hVertex
      by_cases hwU : w = u
      · subst w
        obtain ⟨v,hv⟩ := originalFrontier_connected_neighbor hconn u
        let d : ActualStarDart X o := ⟨(u,v),hv⟩
        apply hIncident t ht d (Or.inl rfl)
        rw [←hw]
        refine ⟨1,0,by norm_num,by norm_num,by norm_num,?_⟩
        change contactStarRay u = rayPoint ((1:ℝ) • U+(0:ℝ) • contactStarRay v)
        simp [rayPoint,hU,U,contactStarRay_norm]
      · have H : c₀ ≤ ⟪contactStarRay w,U⟫ := by
          have H := hCap t
          rwa [←hw] at H
        linarith only [H,contactStarRay_inner_le_half hX w u hwU]
    · obtain ⟨d,hd⟩ := Set.mem_iUnion.mp hArc
      by_cases hEnds : u = d.fst ∨ u = d.snd
      · exact hIncident t ht d hEnds hd
      · push_neg at hEnds
        exact physical_cap_excludes_nonincident_arc hX u d hEnds.1 hEnds.2 (f t) hd (hCap t)
  have hPre : IsPreconnected S := by
    let g (t : Ioc (0:ℝ) 1) : ComplementaryArcInterval := ⟨t.val,t.2.1.le,t.2.2⟩
    have hg : Continuous g := continuous_subtype_val.subtype_mk _
    letI : PreconnectedSpace (Ioc (0:ℝ) 1) :=
      isPreconnected_iff_preconnectedSpace.mp (convex_Ioc (0:ℝ) 1).isPreconnected
    have he : Set.range g = S := by
      ext t
      constructor
      · rintro ⟨x,rfl⟩
        exact x.2.1
      · intro ht
        exact ⟨⟨t.val,ht,t.2.2⟩,Subtype.ext rfl⟩
    rw [←he]
    exact isPreconnected_range hg
  have hpImage : p ∈ f '' S := by
    refine ⟨⟨1,by norm_num⟩,by norm_num [S],Subtype.ext ?_⟩
    exact complementaryArcPoint_one _ _ hP
  have hSub : f '' S ⊆ F.val := by
    rw [actualComplementaryFace_eq_region F hpF]
    exact (hPre.image f hf.continuousOn).subset_connectedComponentIn hpImage hAvoid
  let zero : ComplementaryArcInterval := ⟨0,by norm_num⟩
  have hZero : zero ∈ closure S := complementary_arc_zero_mem_closure_positive
  have hEq : f zero = complementaryVertexDirection u :=
    Subtype.ext (complementaryArcPoint_zero _ _ hU)
  have hClosure := closure_mono hSub (mem_closure_image hf.continuousAt hZero)
  rw [hEq] at hClosure
  refine ⟨hClosure,fun h => ?_⟩
  exact originalFrontier_face_subset_complement F (interior_subset h) (Or.inl (Set.mem_range_self u))

/-- The physical cap of a contact absent from the actual face walk
has empty intersection with the face. -/
theorem physical_cap_disjoint_of_no_face_dart {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) [Nontrivial (ContactStarVertex X o)]
    (hconn : (contactShortGraph X o).Connected) (F : ActualComplementaryFace X o)
    (u : ContactStarVertex X o)
    (hNo : ∀ d : ActualWholeWalkFaceDart hX F, u ≠ d.val.fst ∧ u ≠ d.val.snd) :
    Disjoint F.val (unitCap (contactStarRay u) c₀) := by
  apply Set.disjoint_left.mpr
  intro p hpF hp
  have hFrontier := physical_cap_centre_mem_frontier hX hconn F u hpF hp
  obtain ⟨d,hd⟩ := actual_original_vertex_frontier_dart hX hconn F u hFrontier
  exact physical_cap_excludes_nonincident_arc hX u d.val (hNo d).1 (hNo d).2
    (complementaryVertexDirection u) hd (vertex_in_physical_cap u)

#print axioms physical_cap_centre_mem_frontier
#print axioms physical_cap_disjoint_of_no_face_dart

end
end Erdos1084.PaperBUniform
