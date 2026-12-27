import PaperBCompletion.ActualShortTriangleRegions
import PaperBCompletion.TriangleExcess

/-! Exact intrinsic acute corner wedge and absence of any other original
incident tangent in it. Literal sorted-gap endpoint registration is separate. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace BigOperators
noncomputable section

def shortTriangleCornerWedge {X : Finset Pt} {o : Pt} (t : ActualShortTriangle X o) : Set Pt :=
  {q|∃B C : ℝ,0<B ∧ 0<C ∧ q=B • shortTangent (contactStarRay t.a) (contactStarRay t.b)+
    C • shortTangent (contactStarRay t.a) (contactStarRay t.c)}

theorem shortTriangleCornerWedge_coordinates {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) (q : Pt) :
    q∈shortTriangleCornerWedge t ↔ ⟪contactStarRay t.a,q⟫=0 ∧
      0<shortTriangleCoord hX t q 1 ∧ 0<shortTriangleCoord hX t q 2 := by
  have haa : ⟪contactStarRay t.a,contactStarRay t.a⟫=1 := by
    rw [real_inner_self_eq_norm_sq,contactStarRay_norm];norm_num
  have hcoord (B C : ℝ) :
      shortTriangleCoord hX t
        (B • shortTangent (contactStarRay t.a) (contactStarRay t.b)+
          C • shortTangent (contactStarRay t.a) (contactStarRay t.c))=
      ![-B*⟪contactStarRay t.a,contactStarRay t.b⟫-C*⟪contactStarRay t.a,contactStarRay t.c⟫,B,C] := by
    have he : B • shortTangent (contactStarRay t.a) (contactStarRay t.b)+
        C • shortTangent (contactStarRay t.a) (contactStarRay t.c)=
      (-B*⟪contactStarRay t.a,contactStarRay t.b⟫-C*⟪contactStarRay t.a,contactStarRay t.c⟫) • contactStarRay t.a+
        B • contactStarRay t.b+C • contactStarRay t.c := by unfold shortTangent;module
    rw [he,shortTriangleCoord_combination]
  constructor
  · rintro ⟨B,C,hB,hC,rfl⟩
    constructor
    · simp only [shortTangent,inner_add_right,real_inner_smul_right,inner_sub_right,haa,mul_one,sub_self,mul_zero,add_zero]
    · rw [hcoord]
      exact ⟨hB,hC⟩
  · rintro ⟨hq,hB,hC⟩
    refine ⟨_,_,hB,hC,?_⟩
    have H := congrArg (fun p : Pt=>⟪contactStarRay t.a,p⟫) (shortTriangleCoord_reconstruct_three hX t q)
    simp only [inner_add_right,real_inner_smul_right,haa,mul_one] at H
    rw [hq] at H
    have h0 : shortTriangleCoord hX t q 0=
        -shortTriangleCoord hX t q 1*⟪contactStarRay t.a,contactStarRay t.b⟫-
        shortTriangleCoord hX t q 2*⟪contactStarRay t.a,contactStarRay t.c⟫ := by linarith only [H]
    calc
      q=shortTriangleCoord hX t q 0 • contactStarRay t.a+
        shortTriangleCoord hX t q 1 • contactStarRay t.b+
        shortTriangleCoord hX t q 2 • contactStarRay t.c := shortTriangleCoord_reconstruct_three hX t q
      _=_ := by rw [h0];unfold shortTangent;module

theorem shortTriangleCornerPoint_norm_pos {X : Finset Pt} {o : Pt}
    (t : ActualShortTriangle X o) (q : Pt) (hq : ⟪contactStarRay t.a,q⟫=0) :
    0<‖contactStarRay t.a+q‖ := by
  apply norm_pos_iff.mpr
  intro hz
  have H := congrArg (fun p : Pt=>⟪contactStarRay t.a,p⟫) hz
  change ⟪contactStarRay t.a,contactStarRay t.a+q⟫=⟪contactStarRay t.a,(0:Pt)⟫ at H
  rw [inner_add_right,real_inner_self_eq_norm_sq,contactStarRay_norm,hq,inner_zero_right] at H
  norm_num at H

def shortTriangleCornerPoint {X : Finset Pt} {o : Pt}
    (t : ActualShortTriangle X o) (q : Pt) (hq : ⟪contactStarRay t.a,q⟫=0) : UnitDirections :=
  ⟨rayPoint (contactStarRay t.a+q),by simpa only [Metric.mem_sphere,dist_zero_right] using
    (rayPoint_norm_one _ (shortTriangleCornerPoint_norm_pos t q hq))⟩

theorem shortTriangleCornerPoint_interior_iff {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) (q : Pt)
    (hq : ⟪contactStarRay t.a,q⟫=0) (hA : 0<1+shortTriangleCoord hX t q 0) :
    shortTriangleCornerPoint t q hq∈actualShortTriangleInterior hX t ↔ q∈shortTriangleCornerWedge t := by
  have hinv : 0<‖contactStarRay t.a+q‖⁻¹ := inv_pos.mpr (shortTriangleCornerPoint_norm_pos t q hq)
  have hc (i : Fin 3) :
      shortTriangleCoord hX t (shortTriangleCornerPoint t q hq:Pt) i=
        ‖contactStarRay t.a+q‖⁻¹*((if (0:Fin 3)=i then 1 else 0)+shortTriangleCoord hX t q i) := by
    change shortTriangleCoord hX t (‖contactStarRay t.a+q‖⁻¹ • (contactStarRay t.a+q)) i=_
    rw [map_smul,map_add]
    change ‖contactStarRay t.a+q‖⁻¹*(shortTriangleCoord hX t (contactStarRay t.a) i+shortTriangleCoord hX t q i)=_
    rw [show shortTriangleCoord hX t (contactStarRay t.a) i=if (0:Fin 3)=i then 1 else 0 from shortTriangleCoord_vertex hX t 0 i]
  rw [shortTriangleCornerWedge_coordinates]
  constructor
  · intro hp
    refine ⟨hq,?_,?_⟩
    · have H := hp 1
      rw [hc] at H
      norm_num only [Fin.zero_ne_one,if_false,zero_add] at H
      exact (mul_pos_iff_of_pos_left hinv).mp H
    · have H := hp 2
      rw [hc] at H
      norm_num [Fin.ext_iff] at H
      exact (mul_pos_iff_of_pos_left hinv).mp H
  · rintro ⟨_,hB,hC⟩ i
    rw [hc]
    apply mul_pos hinv
    fin_cases i
    · simpa using hA
    · simpa using hB
    · simpa [Fin.ext_iff] using hC

/-- An actual open neighbourhood of the corner has exactly this intrinsic
acute wedge; no area, sector placement or neighbour-exclusion is assumed. -/
theorem shortTriangleCorner_local_wedge {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) :
    ∃η : ℝ,0<η ∧ ∀q : Pt,∀hq : ⟪contactStarRay t.a,q⟫=0,‖q‖<η →
      (shortTriangleCornerPoint t q hq∈(actualShortTriangleFace hX t).val ↔ q∈shortTriangleCornerWedge t) := by
  have ho : IsOpen {q : Pt|0<1+shortTriangleCoord hX t q 0} :=
    isOpen_lt continuous_const (continuous_const.add
      ((continuous_apply 0).comp (shortTriangleCoord_continuous hX t)))
  have hz : (0:Pt)∈{q : Pt|0<1+shortTriangleCoord hX t q 0} := by simp
  obtain ⟨η,hη,hball⟩ := Metric.isOpen_iff.mp ho 0 hz
  refine ⟨η,hη,?_⟩
  intro q hq hn
  rw [actualShortTriangleFace_val]
  exact shortTriangleCornerPoint_interior_iff hX t q hq
    (hball (by simpa only [Metric.mem_ball,dist_zero_right] using hn))

/-- No original incident ray lies strictly between the two triangle-side
rays in the intrinsic acute wedge. This includes every original contact. -/
theorem shortTriangleCornerWedge_no_original_neighbor {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) (z : ContactStarVertex X o)
    (haz : (contactShortGraph X o).Adj t.a z) :
    shortTangent (contactStarRay t.a) (contactStarRay z)∉shortTriangleCornerWedge t := by
  rintro ⟨B,C,hB,hC,hq⟩
  let q := shortTangent (contactStarRay t.a) (contactStarRay z)
  have haa : ⟪contactStarRay t.a,contactStarRay t.a⟫=1 := by
    rw [real_inner_self_eq_norm_sq,contactStarRay_norm];norm_num
  have horth : ⟪contactStarRay t.a,q⟫=0 := by
    change ⟪contactStarRay t.a,contactStarRay z-⟪contactStarRay t.a,contactStarRay z⟫ • contactStarRay t.a⟫=0
    rw [inner_sub_right,real_inner_smul_right,haa,mul_one,sub_self]
  let K := B*⟪contactStarRay t.a,contactStarRay t.b⟫+C*⟪contactStarRay t.a,contactStarRay t.c⟫
  have hK : 0<K := add_pos (mul_pos hB (by linarith only [t.ab.2]))
    (mul_pos hC (by linarith only [t.ac.2]))
  let s := 1/(2*(K+1))
  have hden : 0<2*(K+1) := by linarith only [hK]
  have hs : 0<s := one_div_pos.mpr hden
  have hhalf : (1:ℝ)≤(1/2:ℝ)*(2*(K+1)) := by
    calc
      1≤K+1 := by simpa using add_le_add_right hK.le 1
      _=(1/2:ℝ)*(2*(K+1)) := by ring
  have hsle : s≤(1/2:ℝ) := (div_le_iff₀ hden).mpr hhalf
  have hsK : s*K<1 := by
    change (1/(2*(K+1)))*K<1
    rw [one_div,mul_comm,←div_eq_mul_inv]
    exact (div_lt_iff₀ hden).mpr (by linarith only [hK])
  have hsorth : ⟪contactStarRay t.a,s • q⟫=0 := by rw [real_inner_smul_right,horth,mul_zero]
  let p := shortTriangleCornerPoint t (s • q) hsorth
  have hinv : 0<‖contactStarRay t.a+s • q‖⁻¹ :=
    inv_pos.mpr (shortTriangleCornerPoint_norm_pos t (s • q) hsorth)
  have hp : p∈actualShortTriangleInterior hX t := by
    rw [actualShortTriangleInterior_iff]
    refine ⟨‖contactStarRay t.a+s • q‖⁻¹*(1-s*K),
      ‖contactStarRay t.a+s • q‖⁻¹*(s*B),‖contactStarRay t.a+s • q‖⁻¹*(s*C),
      mul_pos hinv (sub_pos.mpr hsK),mul_pos hinv (mul_pos hs hB),mul_pos hinv (mul_pos hs hC),?_⟩
    change rayPoint (contactStarRay t.a+s • q)=_
    change q=B • shortTangent (contactStarRay t.a) (contactStarRay t.b)+
      C • shortTangent (contactStarRay t.a) (contactStarRay t.c) at hq
    have hraw : contactStarRay t.a+s • q=(1-s*K) • contactStarRay t.a+
        (s*B) • contactStarRay t.b+(s*C) • contactStarRay t.c := by
      rw [hq]
      dsimp [K]
      unfold shortTangent
      module
    change ‖contactStarRay t.a+s • q‖⁻¹ • (contactStarRay t.a+s • q)=_
    conv_lhs => arg 2;rw [hraw]
    module
  have huz := contactStarRay_inner_le_half hX t.a z haz.1
  have hA : 0<1-s*⟪contactStarRay t.a,contactStarRay z⟫ := by
    have H := mul_le_mul_of_nonneg_left huz hs.le
    nlinarith only [H,hsle,hs]
  have hpArc : (p:Pt)∈contactShortArc t.a z := by
    refine ⟨1-s*⟪contactStarRay t.a,contactStarRay z⟫,s,hA.le,hs.le,add_pos hA hs,?_⟩
    change rayPoint (contactStarRay t.a+s • q)=rayPoint _
    have hraw : contactStarRay t.a+s • q=
        (1-s*⟪contactStarRay t.a,contactStarRay z⟫) • contactStarRay t.a+s • contactStarRay z := by
      dsimp [q]
      unfold shortTangent
      module
    exact congrArg rayPoint hraw
  exact (actualShortTriangleInterior_subset_complement hX t hp)
    (Or.inr (Set.mem_iUnion.mpr ⟨⟨(t.a,z),haz⟩,hpArc⟩))

#print axioms shortTriangleCornerWedge_coordinates
#print axioms shortTriangleCornerPoint_interior_iff
#print axioms shortTriangleCorner_local_wedge
#print axioms shortTriangleCornerWedge_no_original_neighbor
end
end Erdos1084.PaperBCompletion
