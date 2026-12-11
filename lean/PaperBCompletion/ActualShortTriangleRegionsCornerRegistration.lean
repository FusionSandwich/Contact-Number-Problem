import PaperBCompletion.ActualShortTriangleRegionsAngles

/-! Unique original cyclic gap and exact positive-ray wedge correspondence.
The wrapping lift, original contacts and actual region labels are retained. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace BigOperators
noncomputable section

theorem shortTriangle_index_neighbor_injective {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) :
    Function.Injective (fun i : DartAngleIndex t.a=>(shortTriangleIndexNeighbor hX t i).val) := by
  intro i j he
  have H : shortTriangleIndexNeighbor hX t i=shortTriangleIndexNeighbor hX t j := Subtype.ext he
  have HH := congrArg (actualNeighborIndexEquiv hX t.a) H
  change actualNeighborIndexEquiv hX t.a ((actualNeighborIndexEquiv hX t.a).symm i)=
    actualNeighborIndexEquiv hX t.a ((actualNeighborIndexEquiv hX t.a).symm j) at HH
  simpa only [Equiv.apply_symm_apply] using HH

private theorem triangle_two_cyclic_gap_sum {X : Finset Pt} {o : Pt}
    (u : ContactStarVertex X o) (i j : DartAngleIndex u) (hne : i≠j)
    (hij : dartNextAngleIndex i=j) (hji : dartNextAngleIndex j=i) :
    (dartCyclicSectorEnd u i-dartAngleIndexValue u i)+
      (dartCyclicSectorEnd u j-dartAngleIndexValue u j)=2*Real.pi := by
  by_cases hi : i.val+1<(orientedIncidentAngleSet u).card
  · have hj : ¬j.val+1<(orientedIncidentAngleSet u).card := by
      intro hj
      have H := congrArg Fin.val hij
      have K := congrArg Fin.val hji
      simp only [dartNextAngleIndex,dif_pos hi,dif_pos hj] at H K
      omega
    have hei : dartCyclicSectorEnd u i=dartAngleIndexValue u j := by rw [dartCyclicSectorEnd,if_pos hi,hij]
    have hej : dartCyclicSectorEnd u j=dartAngleIndexValue u i+2*Real.pi := by rw [dartCyclicSectorEnd,if_neg hj,hji]
    rw [hei,hej]
    ring
  · have hj : j.val+1<(orientedIncidentAngleSet u).card := by
      by_contra hj
      have H := congrArg Fin.val hij
      have K := congrArg Fin.val hji
      simp only [dartNextAngleIndex,dif_neg hi,dif_neg hj] at H K
      exact hne (Fin.ext (by omega))
    have hei : dartCyclicSectorEnd u i=dartAngleIndexValue u j+2*Real.pi := by rw [dartCyclicSectorEnd,if_neg hi,hij]
    have hej : dartCyclicSectorEnd u j=dartAngleIndexValue u i := by rw [dartCyclicSectorEnd,if_pos hj,hji]
    rw [hei,hej]
    ring

theorem actualShortTriangle_corner_gap_unique {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) (i j : DartAngleIndex t.a)
    (hi : actualCyclicSectorRegion hX t.a i=actualShortTriangleFace hX t)
    (hj : actualCyclicSectorRegion hX t.a j=actualShortTriangleFace hX t) : i=j := by
  by_contra hne
  have hinj := shortTriangle_index_neighbor_injective hX t
  obtain pi|pi := actualShortTriangle_gap_endpoint_pair hX t i hi
  · obtain pj|pj := actualShortTriangle_gap_endpoint_pair hX t j hj
    · exact hne (hinj (pi.1.trans pj.1.symm))
    · have hij : dartNextAngleIndex i=j := hinj (pi.2.trans pj.1.symm)
      have hji : dartNextAngleIndex j=i := hinj (pj.2.trans pi.1.symm)
      have H := triangle_two_cyclic_gap_sum t.a i j hne hij hji
      have A := (actualShortTriangle_cyclic_gap_acute hX t i hi).2
      have B := (actualShortTriangle_cyclic_gap_acute hX t j hj).2
      linarith only [H,A,B,Real.pi_pos]
  · obtain pj|pj := actualShortTriangle_gap_endpoint_pair hX t j hj
    · have hij : dartNextAngleIndex i=j := hinj (pi.2.trans pj.1.symm)
      have hji : dartNextAngleIndex j=i := hinj (pj.2.trans pi.1.symm)
      have H := triangle_two_cyclic_gap_sum t.a i j hne hij hji
      have A := (actualShortTriangle_cyclic_gap_acute hX t i hi).2
      have B := (actualShortTriangle_cyclic_gap_acute hX t j hj).2
      linarith only [H,A,B,Real.pi_pos]
    · exact hne (hinj (pi.1.trans pj.1.symm))

theorem shortTriangleCornerWedge_pos_smul {X : Finset Pt} {o : Pt}
    (t : ActualShortTriangle X o) (r : ℝ) (hr : 0<r) (q : Pt)
    (hq : q∈shortTriangleCornerWedge t) : r • q∈shortTriangleCornerWedge t := by
  obtain ⟨B,C,hB,hC,he⟩ := hq
  refine ⟨r*B,r*C,mul_pos hr hB,mul_pos hr hC,?_⟩
  rw [he]
  module

theorem shortTriangleCornerWedge_pos_smul_iff {X : Finset Pt} {o : Pt}
    (t : ActualShortTriangle X o) (r : ℝ) (hr : 0<r) (q : Pt) :
    r • q∈shortTriangleCornerWedge t ↔ q∈shortTriangleCornerWedge t := by
  constructor
  · intro hp
    have H := shortTriangleCornerWedge_pos_smul t r⁻¹ (inv_pos.mpr hr) (r • q) hp
    simpa only [smul_smul,inv_mul_cancel₀ hr.ne',one_smul] using H
  · exact shortTriangleCornerWedge_pos_smul t r hr q

/-- Literal equality of the intrinsic acute wedge with positive rays in its
UNIQUE original cyclic interval, including the principal-argument wrap. -/
theorem actualShortTriangle_corner_wedge_iff_cyclic {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) (i : DartAngleIndex t.a)
    (hi : actualCyclicSectorRegion hX t.a i=actualShortTriangleFace hX t) (q : Pt) :
    q∈shortTriangleCornerWedge t ↔ ∃r : ℝ,0<r ∧ ∃θ : ℝ,
      θ∈Ioo (dartAngleIndexValue t.a i) (dartCyclicSectorEnd t.a i) ∧
      q=r • dartAngularTangent (contactStarRay t.a) θ := by
  constructor
  · intro hq
    have hcoords := (shortTriangleCornerWedge_coordinates hX t q).mp hq
    have hn : 0<‖q‖ := by
      apply norm_pos_iff.mpr
      intro hz
      have H := hcoords.2.1
      rw [hz,map_zero] at H
      exact lt_irrefl _ H
    let θ := Complex.arg (orientedTangentComplex (contactStarRay t.a) (rayPoint q))
    have hpolar : q=‖q‖ • dartAngularTangent (contactStarRay t.a) θ :=
      rightSurjective_tangent_polar _ _ (contactStarRay_norm t.a) hcoords.1 hn
    have hθ : θ∈Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc _
    have hne (j : DartAngleIndex t.a) : θ≠dartAngleIndexValue t.a j := by
      intro he
      let z := shortTriangleIndexNeighbor hX t j
      have ht := shortTriangle_index_tangent_polar hX t j
      have htn : 0<‖shortTangent (contactStarRay t.a) (contactStarRay z.val)‖ := by
        have H := shortTangent_norm_lower _ _ (contactStarRay_norm t.a) (contactStarRay_norm z.val)
          z.property.2.le (contactStarRay_inner_le_half hX t.a z.val z.property.1)
        linarith only [H]
      let k := ‖q‖/‖shortTangent (contactStarRay t.a) (contactStarRay z.val)‖
      have hk : 0<k := div_pos hn htn
      have hEq : q=k • shortTangent (contactStarRay t.a) (contactStarRay z.val) := by
        rw [ht,smul_smul,show k*‖shortTangent (contactStarRay t.a) (contactStarRay z.val)‖=‖q‖ from
          div_mul_cancel₀ _ htn.ne',←he]
        exact hpolar
      have HW := hq
      rw [hEq] at HW
      exact shortTriangleCornerWedge_no_original_neighbor hX t z.val z.property
        ((shortTriangleCornerWedge_pos_smul_iff t k hk _).mp HW)
    have hN : 0<(orientedIncidentAngleSet t.a).card :=
      lt_of_lt_of_le (by norm_num : 0<2) (actualShortTriangle_corner_card_two_le hX t)
    obtain ⟨j,θ',hgap,hphase⟩ := rightSurjective_cyclic_gap_exhaustive t.a hN θ hθ hne
    have hT : dartAngularTangent (contactStarRay t.a) θ'=dartAngularTangent (contactStarRay t.a) θ := by
      rcases hphase with rfl|rfl
      · rfl
      · exact rightTransportAngular_add_two_pi _ _
    have hpolar' : q=‖q‖ • dartAngularTangent (contactStarRay t.a) θ' := by rw [hT];exact hpolar
    have hunitW : dartAngularTangent (contactStarRay t.a) θ'∈shortTriangleCornerWedge t := by
      have H := hq
      rw [hpolar'] at H
      exact (shortTriangleCornerWedge_pos_smul_iff t ‖q‖ hn _).mp H
    obtain ⟨η,hη,H⟩ := shortTriangleCorner_local_wedge hX t
    let r := min η (1/4:ℝ)/2
    have hm : 0<min η (1/4:ℝ) := lt_min hη (by norm_num)
    have hr : 0<r := half_pos hm
    have hrη : r<η := by have h:=min_le_left η (1/4:ℝ);dsimp [r];linarith only [hm,h]
    have hrhalf : r<(1/2:ℝ) := by have h:=min_le_right η (1/4:ℝ);dsimp [r];linarith only [h]
    let v := r • dartAngularTangent (contactStarRay t.a) θ'
    have hv : ⟪contactStarRay t.a,v⟫=0 := by
      change ⟪contactStarRay t.a,r • dartAngularTangent (contactStarRay t.a) θ'⟫=0
      rw [real_inner_smul_right,dartAngularTangent_orthogonal _ (contactStarRay_norm t.a) θ',mul_zero]
    have hvN : ‖v‖<η := by
      change ‖r • dartAngularTangent (contactStarRay t.a) θ'‖<η
      rwa [norm_smul,Real.norm_eq_abs,abs_of_pos hr,dartAngularTangent_norm,mul_one]
    have hpF : shortTriangleCornerPoint t v hv∈(actualShortTriangleFace hX t).val :=
      (H v hv hvN).mpr (shortTriangleCornerWedge_pos_smul t r hr _ hunitW)
    let s : DartCyclicSectorParameters t.a j := ⟨⟨r,hr,hrhalf⟩,⟨θ',hgap⟩⟩
    have hpS : shortTriangleCornerPoint t v hv∈(actualCyclicSectorRegion hX t.a j).val := by
      have he : shortTriangleCornerPoint t v hv=dartSectorPoint (contactStarRay t.a) (contactStarRay_norm t.a) _ _ s := by
        apply Subtype.ext
        rfl
      rw [he]
      exact actualCyclicSectorRegion_contains hX t.a j s
    have hj : actualCyclicSectorRegion hX t.a j=actualShortTriangleFace hX t := by
      by_contra he
      exact Set.disjoint_left.mp (actualComplementaryFace_pairwiseDisjoint X o he) hpS hpF
    have hji := actualShortTriangle_corner_gap_unique hX t j i hj hi
    subst j
    exact ⟨‖q‖,hn,θ',hgap,hpolar'⟩
  · rintro ⟨r,hr,θ,hgap,rfl⟩
    exact shortTriangleCornerWedge_pos_smul t r hr _
      (actualShortTriangle_cyclic_sector_tangent_wedge hX t i hi θ hgap)

#print axioms actualShortTriangle_corner_gap_unique
#print axioms actualShortTriangle_corner_wedge_iff_cyclic
end
end Erdos1084.PaperBCompletion
