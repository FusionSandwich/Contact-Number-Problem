import PaperBUniform.PhysicalActiveTriangle
import PaperBUniform.PhysicalCapFrontier
import PaperBCompletion.SphericalTriangleMeasureActual
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Module

/-! The positive cone for two short spokes and one active nonshort
base. The earlier three-ray registration gives coordinates, and an
incident edge entering the cone must cross the opposite side. -/
namespace Erdos1084.PaperBUniform

open Set Chain3D Chain3D.PaperB PaperBCompletion
open scoped BigOperators RealInnerProductSpace

noncomputable section

local notation "c₀" => (100000/158731:ℝ)

structure ActualSpokeTriangle (X : Finset Pt) (o : Pt) where
  a : ContactStarVertex X o
  b : ContactStarVertex X o
  c : ContactStarVertex X o
  base : ⟪contactStarRay a,contactStarRay b⟫ ∈ Icc (2*c₀^2-1) (1/3)
  ac : (contactShortGraph X o).Adj a c
  bc : (contactShortGraph X o).Adj b c

variable {X : Finset Pt} {o : Pt}

def ActualSpokeTriangle.vertex (t : ActualSpokeTriangle X o) (i : Fin 3) : ContactStarVertex X o :=
  ![t.a,t.b,t.c] i

def ActualSpokeTriangle.ray (t : ActualSpokeTriangle X o) (i : Fin 3) : Pt :=
  contactStarRay (t.vertex i)

private theorem spoke_triangle_ab_ne (t : ActualSpokeTriangle X o) : t.a ≠ t.b := by
  intro h
  have H := t.base.2
  rw [h,real_inner_self_eq_norm_sq,contactStarRay_norm] at H
  norm_num at H

private theorem spoke_triangle_vertex_injective (t : ActualSpokeTriangle X o) :
    Function.Injective t.vertex := by
  intro i j h
  have hab := spoke_triangle_ab_ne t
  have hac := t.ac.ne
  have hbc := t.bc.ne
  fin_cases i <;> fin_cases j <;>
    simp_all [ActualSpokeTriangle.vertex,hab,Ne.symm hab,hac,Ne.symm hac,hbc,Ne.symm hbc]

private theorem active_spoke_canonical_independent (x y z : ℝ)
    (hz0 : -1 < z) (hz1 : z < 1) (hG : 0 < quadGram x y z) :
    LinearIndependent ℝ ![quadCoord 1 0 0,quadDiagonal z,quadTip x y 1 z] := by
  have h1 := triangleConeNormal1_basis x y z hz0 hz1
  have h2 := triangleConeNormal2_basis x y z hz0 hz1
  have h3 := triangleConeNormal3_basis x y z
  have hd := quadDen_pos z hz0 hz1
  have hr := Real.sqrt_pos.mpr hG
  apply Fintype.linearIndependent_iff.mpr
  intro f hf i
  rw [Fin.sum_univ_three] at hf
  change f 0 • quadCoord 1 0 0+f 1 • quadDiagonal z+f 2 • quadTip x y 1 z = 0 at hf
  have hA := congrArg (fun p : Pt => ⟪triangleConeNormal1 x y z,p⟫) hf
  have hB := congrArg (fun p : Pt => ⟪triangleConeNormal2 x y z,p⟫) hf
  have hC := congrArg (fun p : Pt => ⟪triangleConeNormal3,p⟫) hf
  simp only [inner_add_right,real_inner_smul_right,h1.1,h1.2.1,h1.2.2,h2.1,h2.2.1,h2.2.2,
    h3.1,h3.2.1,h3.2.2,mul_zero,zero_add,add_zero,inner_zero_right] at hA hB hC
  have hAz : f 0 = 0 := (mul_eq_zero.mp hA).resolve_right (mul_ne_zero hd.ne' hr.ne')
  have hBz : f 1 = 0 := (mul_eq_zero.mp hB).resolve_right (mul_ne_zero hd.ne' hr.ne')
  have hCz : f 2 = 0 := (mul_eq_zero.mp hC).resolve_right (div_ne_zero hr.ne' hd.ne')
  fin_cases i <;> assumption

private theorem active_spoke_basis_independent (hX : UnitSeparated X) (t : ActualSpokeTriangle X o) :
    LinearIndependent ℝ t.ray := by
  let a := contactStarRay t.a
  let b := contactStarRay t.b
  let c := contactStarRay t.c
  let x := ⟪a,c⟫
  let y := ⟪b,c⟫
  let z := ⟪a,b⟫
  have hx0 : (1/3:ℝ) ≤ x := t.ac.2.le
  have hy0 : (1/3:ℝ) ≤ y := t.bc.2.le
  have hx1 : x ≤ 1/2 := contactStarRay_inner_le_half hX _ _ t.ac.ne
  have hy1 : y ≤ 1/2 := contactStarRay_inner_le_half hX _ _ t.bc.ne
  have hz0 : -(11/50:ℝ) ≤ z := (by norm_num : -(11/50:ℝ) ≤ 2*c₀^2-1).trans t.base.1
  have hz1 : z ≤ 1/3 := t.base.2
  have hx : 0 ≤ x := (by norm_num : (0:ℝ) ≤ 1/3).trans hx0
  have hy : 0 ≤ y := (by norm_num : (0:ℝ) ≤ 1/3).trans hy0
  have hxy : x*y ≤ (1/4:ℝ) := by
    nlinarith only [mul_le_mul hx1 hy1 hy (by norm_num : (0:ℝ) ≤ 1/2)]
  have hxy' : 0 ≤ x*y := mul_nonneg hx hy
  have hzSq : z^2 ≤ (1/9:ℝ) := by
    have hAbs : |z| ≤ (1/3:ℝ) := abs_le.mpr ⟨by linarith only [hz0],hz1⟩
    have H := pow_le_pow_left₀ (abs_nonneg z) hAbs 2
    rw [sq_abs] at H
    linarith only [H]
  have hXYZ : -(11/200:ℝ) ≤ x*y*z := by
    have H := mul_le_mul_of_nonneg_left hz0 hxy'
    linarith only [H,hxy]
  have hG : 0 < quadGram x y z := by
    unfold quadGram
    nlinarith only [hXYZ,hzSq,pow_le_pow_left₀ hx hx1 2,pow_le_pow_left₀ hy hy1 2]
  have hZ0 : -1 < z := by linarith only [hz0]
  have hZ1 : z < 1 := by linarith only [hz1]
  obtain ⟨e,he₀,he₁,he₂⟩ := exists_actual_triangle_registration a b c
    (contactStarRay_norm _) (contactStarRay_norm _) (contactStarRay_norm _)
    x y z hZ0 hZ1 rfl rfl rfl
  have H := (active_spoke_canonical_independent x y z hZ0 hZ1 hG).map'
    e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  have he : (e.toLinearMap ∘ ![quadCoord 1 0 0,quadDiagonal z,quadTip x y 1 z]) = t.ray := by
    funext i
    fin_cases i
    · exact he₀
    · exact he₁
    · exact he₂
  rwa [he] at H

private def activeSpokeBasis (hX : UnitSeparated X) (t : ActualSpokeTriangle X o) : Module.Basis (Fin 3) ℝ Pt :=
  basisOfLinearIndependentOfCardEqFinrank (active_spoke_basis_independent hX t) (by simp [Pt])

private theorem activeSpokeBasis_ray (hX : UnitSeparated X) (t : ActualSpokeTriangle X o) (i : Fin 3) :
    activeSpokeBasis hX t i = t.ray i :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i

def activeSpokeCoord (hX : UnitSeparated X) (t : ActualSpokeTriangle X o) : Pt ≃ₗ[ℝ] (Fin 3 → ℝ) :=
  (activeSpokeBasis hX t).equivFun

theorem activeSpokeCoord_ray (hX : UnitSeparated X) (t : ActualSpokeTriangle X o) (i j : Fin 3) :
    activeSpokeCoord hX t (t.ray i) j = if i = j then 1 else 0 := by
  rw [←activeSpokeBasis_ray hX t i]
  exact (activeSpokeBasis hX t).equivFun_self i j

private theorem activeSpokeCoord_decomposition (hX : UnitSeparated X) (t : ActualSpokeTriangle X o) (p : Pt) :
    (∑ i : Fin 3, activeSpokeCoord hX t p i • t.ray i) = p := by
  simp_rw [←activeSpokeBasis_ray hX t]
  exact (activeSpokeBasis hX t).sum_equivFun p

def actualSpokeTriangleInterior (hX : UnitSeparated X) (t : ActualSpokeTriangle X o) : Set UnitDirections :=
  {p | ∀ i, 0 < activeSpokeCoord hX t (p:Pt) i}

private theorem active_spoke_closed_of_coords (hX : UnitSeparated X) (t : ActualSpokeTriangle X o)
    (p : UnitDirections) (hp : ∀ i, 0 ≤ activeSpokeCoord hX t (p:Pt) i) :
    p ∈ sphericalMinorTriangle (t.ray 0) (t.ray 1) (t.ray 2) := by
  have H := (activeSpokeCoord_decomposition hX t (p:Pt)).symm
  rw [Fin.sum_univ_three] at H
  exact ⟨_,_,_,hp 0,hp 1,hp 2,H⟩

private theorem active_spoke_index_cases (i k : Fin 3) :
    k = i ∨ k = i+1 ∨ k = i+2 := by revert i k; decide

private theorem active_spoke_incident_edge_clear (hX : UnitSeparated X) (t : ActualSpokeTriangle X o)
    (d : ActualStarDart X o) (i : Fin 3) (hi : d.fst = t.vertex i)
    (hNoVertex : ∀ j : Fin 3, d.snd ≠ t.vertex j)
    (p : UnitDirections) (hp : p ∈ actualSpokeTriangleInterior hX t)
    (he : (p:Pt) ∈ contactShortArc d.fst d.snd) : False := by
  let coord := activeSpokeCoord hX t
  let u := t.ray i
  let v := contactStarRay d.snd
  let z := coord v
  obtain ⟨A,B,hA,hB,hs,hpEq⟩ := he
  have hShort : (1/3:ℝ) ≤ ⟪u,v⟫ := by
    change (1/3:ℝ) ≤ ⟪contactStarRay (t.vertex i),contactStarRay d.snd⟫
    rw [←hi]
    exact d.adj.2.le
  have hPos (j : Fin 3) (hij : i ≠ j) : 0 < z j := by
    by_contra! h
    have H := hp j
    have hEq : (p:Pt) = rayPoint (A • u+B • v) := by
      rw [hi] at hpEq
      exact hpEq
    rw [hEq,rayPoint,map_smul,map_add,map_smul,map_smul] at H
    change 0 < ‖A • u+B • v‖⁻¹*(A*coord u j+B*z j) at H
    rw [show coord u j = 0 by rw [activeSpokeCoord_ray,if_neg hij],mul_zero,zero_add] at H
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos
      (inv_nonneg.mpr (norm_nonneg _)) (mul_nonpos_of_nonneg_of_nonpos hB h))) H
  have h₁ := hPos (i+1) (by fin_cases i <;> decide)
  have h₂ := hPos (i+2) (by fin_cases i <;> decide)
  have hNeg : z i < 0 := by
    by_contra! h
    apply physical_active_spoke_triangle_excludes_other_vertex hX t.a t.b t.c d.snd
      t.base.1 t.ac t.bc ⟨hNoVertex 0,hNoVertex 1,hNoVertex 2⟩
    apply active_spoke_closed_of_coords hX t
    intro j
    rcases active_spoke_index_cases i j with rfl | rfl | rfl
    · exact h
    · exact h₁.le
    · exact h₂.le
  let q₀ := (-z i) • u+v
  have hq₀ : 0 < ‖q₀‖ := by
    have H := short_arc_norm_lower u v (contactStarRay_norm _) (contactStarRay_norm _) hShort
      (-z i) 1 (neg_pos.mpr hNeg).le (by norm_num) (by linarith only [hNeg])
    rw [one_smul] at H
    unfold q₀
    linarith only [H,hNeg]
  let q : UnitDirections := ⟨rayPoint q₀,by
    simpa only [Metric.mem_sphere,dist_zero_right] using PaperB.rayPoint_norm_one _ hq₀⟩
  have hqEdge : (q:Pt) ∈ contactShortArc d.fst d.snd := by
    refine ⟨-z i,1,(neg_pos.mpr hNeg).le,by norm_num,by linarith only [hNeg],?_⟩
    rw [hi,one_smul]; rfl
  have hRaw : q₀ = z (i+1) • t.ray (i+1)+z (i+2) • t.ray (i+2) := by
    have H := (activeSpokeCoord_decomposition hX t v).symm
    rw [Fin.sum_univ_three] at H
    change v = z 0 • t.ray 0+z 1 • t.ray 1+z 2 • t.ray 2 at H
    dsimp only [q₀,u]
    nth_rw 1 [H]
    fin_cases i <;> simp only [Fin.reduceFinMk,Fin.isValue,Fin.zero_eta,Fin.mk_one,Fin.reduceAdd] <;> module
  have hqOpp : (q:Pt) ∈ minorArc (t.ray (i+1)) (t.ray (i+2)) := by
    refine ⟨_,_,h₁.le,h₂.le,add_pos h₁ h₂,?_⟩
    change rayPoint q₀ = _
    rw [hRaw]
  have hNe (j : Fin 3) (hij : i ≠ j) : d.fst ≠ t.vertex j := by
    rw [hi]
    exact fun H => hij (spoke_triangle_vertex_injective t H)
  fin_cases i
  · exact Set.disjoint_left.mp
      (actual_contact_edges_noncrossing hX d.fst d.snd t.b t.c d.adj t.bc
        (hNe 1 (by decide)) (hNe 2 (by decide)) (hNoVertex 1) (hNoVertex 2)) hqEdge hqOpp
  · exact Set.disjoint_left.mp
      (actual_contact_edges_noncrossing hX d.fst d.snd t.c t.a d.adj t.ac.symm
        (hNe 2 (by decide)) (hNe 0 (by decide)) (hNoVertex 2) (hNoVertex 0)) hqEdge hqOpp
  · exact Set.disjoint_left.mp
      (physical_active_diagonal_disjoint_nonincident hX t.a t.b d
        ⟨(hNe 0 (by decide)).symm,(hNoVertex 0).symm⟩
        ⟨(hNe 1 (by decide)).symm,(hNoVertex 1).symm⟩ t.base.1) hqOpp hqEdge

theorem actual_spoke_triangle_interior_subset_complement (hX : UnitSeparated X) (t : ActualSpokeTriangle X o) :
    actualSpokeTriangleInterior hX t ⊆ actualComplement X o := by
  classical
  intro p hp hTrace
  have hClose := active_spoke_closed_of_coords hX t p (fun i => (hp i).le)
  rcases hTrace with hRay | hEdge
  · obtain ⟨u,rfl⟩ := hRay
    by_cases hIn : ∃ i, u = t.vertex i
    · obtain ⟨i,rfl⟩ := hIn
      have H := hp (i+1)
      change 0 < activeSpokeCoord hX t (t.ray i) (i+1) at H
      have hi : i ≠ i+1 := by fin_cases i <;> decide
      rw [activeSpokeCoord_ray,if_neg hi] at H
      exact lt_irrefl _ H
    · push_neg at hIn
      exact physical_active_spoke_triangle_excludes_other_vertex hX t.a t.b t.c u
        t.base.1 t.ac t.bc ⟨hIn 0,hIn 1,hIn 2⟩ hClose
  · obtain ⟨d,hd⟩ := Set.mem_iUnion.mp hEdge
    have hCase (e : ActualStarDart X o) (he : (p:Pt) ∈ contactShortArc e.fst e.snd)
        (i : Fin 3) (hi : e.fst = t.vertex i) : False := by
      by_cases hIn : ∃ j, e.snd = t.vertex j
      · obtain ⟨j,hj⟩ := hIn
        obtain ⟨A,B,_,_,_,hEq⟩ := he
        have hThird (i j : Fin 3) : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by revert i j; decide
        obtain ⟨k,hik,hjk⟩ := hThird i j
        have H := hp k
        rw [hi,hj] at hEq
        change (p:Pt) = rayPoint (A • t.ray i+B • t.ray j) at hEq
        rw [hEq,rayPoint,map_smul,map_add,map_smul,map_smul] at H
        simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,activeSpokeCoord_ray,
          if_neg hik,if_neg hjk,mul_zero,zero_add,lt_irrefl] at H
      · push_neg at hIn
        exact active_spoke_incident_edge_clear hX t e i hi hIn p hp he
    by_cases hF : ∃ i, d.fst = t.vertex i
    · obtain ⟨i,hi⟩ := hF
      exact hCase d hd i hi
    by_cases hS : ∃ i, d.snd = t.vertex i
    · obtain ⟨i,hi⟩ := hS
      apply hCase d.symm _ i hi
      change (p:Pt) ∈ minorArc (contactStarRay d.snd) (contactStarRay d.fst)
      rwa [complementary_minorArc_comm]
    push_neg at hF hS
    exact Set.disjoint_left.mp (physical_active_spoke_triangle_excludes_nonincident_edge hX
      t.a t.b t.c d t.base.1 t.ac t.bc ⟨(hF 0).symm,(hS 0).symm⟩
      ⟨(hF 1).symm,(hS 1).symm⟩ ⟨(hF 2).symm,(hS 2).symm⟩) hClose hd

private def activeSpokeCone (hX : UnitSeparated X) (t : ActualSpokeTriangle X o) : Set Pt :=
  {p | ∀ i, 0 < activeSpokeCoord hX t p i}

theorem actual_spoke_triangle_interior_isPreconnected (hX : UnitSeparated X) (t : ActualSpokeTriangle X o) :
    IsPreconnected (actualSpokeTriangleInterior hX t) := by
  let C := activeSpokeCone hX t
  have hC : Convex ℝ C := by
    intro x hx y hy a b ha hb hab i
    change 0 < activeSpokeCoord hX t (a • x+b • y) i
    rw [map_add,map_smul,map_smul]
    change 0 < a*activeSpokeCoord hX t x i+b*activeSpokeCoord hX t y i
    rcases ha.eq_or_lt with rfl | ha
    · have hb1 : b = 1 := by linarith only [hab]
      simpa only [zero_mul,zero_add,hb1,one_mul] using hy i
    · exact add_pos_of_pos_of_nonneg (mul_pos ha (hx i)) (mul_nonneg hb (hy i).le)
  have hN (q : C) : 0 < ‖(q:Pt)‖ := by
    apply norm_pos_iff.mpr
    intro h
    have H := q.property 0
    change 0 < activeSpokeCoord hX t (q:Pt) 0 at H
    rw [h,map_zero] at H
    exact lt_irrefl _ H
  let f (q : C) : UnitDirections := ⟨rayPoint (q:Pt),by
    simpa only [Metric.mem_sphere,dist_zero_right] using PaperB.rayPoint_norm_one _ (hN q)⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.norm.inv₀ (fun q => (hN q).ne')).smul continuous_subtype_val
  have he : Set.range f = actualSpokeTriangleInterior hX t := by
    ext p
    constructor
    · rintro ⟨q,rfl⟩ i
      change 0 < activeSpokeCoord hX t (‖(q:Pt)‖⁻¹ • (q:Pt)) i
      rw [map_smul]
      exact mul_pos (inv_pos.mpr (hN q)) (q.property i)
    · intro hp
      refine ⟨⟨(p:Pt),hp⟩,Subtype.ext ?_⟩
      change rayPoint (p:Pt) = (p:Pt)
      simp only [rayPoint,direction_norm,inv_one,one_smul]
  letI : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp hC.isPreconnected
  rw [←he]
  exact isPreconnected_range hf

theorem activeSpokeCoord_combo (hX : UnitSeparated X) (t : ActualSpokeTriangle X o) (A B C : ℝ) :
    activeSpokeCoord hX t (A • t.ray 0+B • t.ray 1+C • t.ray 2) = ![A,B,C] := by
  ext i
  rw [map_add,map_add,map_smul,map_smul,map_smul]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,activeSpokeCoord_ray]
  fin_cases i <;> norm_num [Fin.ext_iff]

theorem actual_spoke_triangle_positive_ray_mem (hX : UnitSeparated X) (t : ActualSpokeTriangle X o)
    {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (p : UnitDirections)
    (hp : (p:Pt) = rayPoint (A • t.ray 0+B • t.ray 1+C • t.ray 2)) :
    p ∈ actualSpokeTriangleInterior hX t := by
  let W := A • t.ray 0+B • t.ray 1+C • t.ray 2
  have hW : 0 < ‖W‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have H := activeSpokeCoord_combo hX t A B C
    change activeSpokeCoord hX t W = ![A,B,C] at H
    rw [hz,map_zero] at H
    have H' := congrFun H 0
    exact hA.ne' H'.symm
  intro i
  change 0 < activeSpokeCoord hX t (p:Pt) i
  rw [hp,rayPoint,map_smul,activeSpokeCoord_combo]
  apply mul_pos (inv_pos.mpr hW)
  fin_cases i <;> assumption

theorem actual_spoke_triangle_ray_mem_closure (hX : UnitSeparated X) (t : ActualSpokeTriangle X o)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hSum : 0 < A+B+C)
    (p : UnitDirections) (hp : (p:Pt) = rayPoint (A • t.ray 0+B • t.ray 1+C • t.ray 2)) :
    p ∈ closure (actualSpokeTriangleInterior hX t) := by
  let W (s : ComplementaryArcInterval) :=
    (A+(s:ℝ)) • t.ray 0+(B+(s:ℝ)) • t.ray 1+(C+(s:ℝ)) • t.ray 2
  have hW (s : ComplementaryArcInterval) : 0 < ‖W s‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have H := activeSpokeCoord_combo hX t (A+s.val) (B+s.val) (C+s.val)
    change activeSpokeCoord hX t (W s) = ![A+s.val,B+s.val,C+s.val] at H
    rw [hz,map_zero] at H
    have H₀ : (0:ℝ) = A+s.val := congrFun H 0
    have H₁ : (0:ℝ) = B+s.val := congrFun H 1
    have H₂ : (0:ℝ) = C+s.val := congrFun H 2
    linarith only [H₀,H₁,H₂,s.property.1,hSum]
  let f (s : ComplementaryArcInterval) : UnitDirections := ⟨rayPoint (W s),by
    simpa only [Metric.mem_sphere,dist_zero_right] using PaperB.rayPoint_norm_one _ (hW s)⟩
  have hContW : Continuous W :=
    (((continuous_const.add continuous_subtype_val).smul continuous_const).add
      ((continuous_const.add continuous_subtype_val).smul continuous_const)).add
      ((continuous_const.add continuous_subtype_val).smul continuous_const)
  have hf : Continuous f :=
    ((hContW.norm.inv₀ (fun s => (hW s).ne')).smul hContW).subtype_mk _
  let S : Set ComplementaryArcInterval := {s | 0 < (s:ℝ)}
  have hImage : f '' S ⊆ actualSpokeTriangleInterior hX t := by
    rintro q ⟨s,hs,rfl⟩
    exact actual_spoke_triangle_positive_ray_mem hX t
      (add_pos_of_nonneg_of_pos hA hs) (add_pos_of_nonneg_of_pos hB hs)
      (add_pos_of_nonneg_of_pos hC hs) (f s) rfl
  let zero : ComplementaryArcInterval := ⟨0,by norm_num⟩
  have hZero : zero ∈ closure S := complementary_arc_zero_mem_closure_positive
  have hEq : f zero = p := by
    apply Subtype.ext
    change rayPoint (W zero) = (p:Pt)
    simpa only [W,zero,add_zero] using hp.symm
  have H := closure_mono hImage (mem_closure_image hf.continuousAt hZero)
  rwa [hEq] at H

theorem actual_spoke_interior_off_spoke_plane (hX : UnitSeparated X) (t : ActualSpokeTriangle X o)
    (p : UnitDirections) (hp : p ∈ actualSpokeTriangleInterior hX t)
    (n : Pt) (hn : n ≠ 0)
    (ha : ⟪t.ray 0,n⟫ = 0) (hc : ⟪t.ray 2,n⟫ = 0) : ⟪(p:Pt),n⟫ ≠ 0 := by
  intro hpN
  have H := activeSpokeCoord_decomposition hX t (p:Pt)
  rw [Fin.sum_univ_three] at H
  have H' := congrArg (fun q : Pt => ⟪q,n⟫) H
  rw [inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_left,ha,hc,hpN,mul_zero,mul_zero,zero_add,add_zero] at H'
  have hb : ⟪t.ray 1,n⟫ = 0 := (mul_eq_zero.mp H').resolve_left (hp 1).ne'
  have hnExp := activeSpokeCoord_decomposition hX t n
  rw [Fin.sum_univ_three] at hnExp
  have J := congrArg (fun q : Pt => ⟪q,n⟫) hnExp
  rw [inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_left,ha,hb,hc,mul_zero,mul_zero,mul_zero,add_zero,add_zero,
    real_inner_self_eq_norm_sq] at J
  exact (sq_pos_of_pos (norm_pos_iff.mpr hn)).ne' J.symm

#print axioms actual_spoke_triangle_interior_subset_complement
#print axioms actual_spoke_triangle_interior_isPreconnected
#print axioms actual_spoke_triangle_ray_mem_closure

end
end Erdos1084.PaperBUniform
