import PaperBCompletion.FiniteProperMeshVertexLinkPatch
import PaperBCompletion.FiniteProperMeshVertexLinkCommon

/-! EVERY incident proper facet meets the derived punctured patch, via a
true short positive combination on one of its own literal edges. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section

theorem finiteVertexLink_first_facet_meets {a b c : Pt} (h : ActualProperConeTriangle a b c)
    (δ : ℝ) (hδ0 : 0<δ) (hδhalf : δ≤(1/2:ℝ)) :
    (meshVertexLinkPatch a h.norm_a δ hδhalf∩sphericalMinorTriangle a b c).Nonempty := by
  have hab := (actual_proper_triangle_cosine_bounds h).1
  let q0 := shortTangent a b
  have hn0 : 0<‖q0‖ := by
    have H := shortTangent_norm_sq a b h.norm_a h.norm_b
    have hs : 0<1-⟪a,b⟫^2 := by nlinarith only [hab.1,hab.2]
    change ‖q0‖^2=1-⟪a,b⟫^2 at H
    nlinarith only [H,hs,norm_nonneg q0]
  let ε := δ/(2*(‖q0‖+1))
  have hden : 0<2*(‖q0‖+1) := by linarith only [norm_nonneg q0]
  have he0 : 0<ε := div_pos hδ0 hden
  have heDen : ε*(2*(‖q0‖+1))=δ := div_mul_cancel₀ _ hden.ne'
  have heN : ε*‖q0‖<δ := by
    have H := mul_lt_mul_of_pos_left (show ‖q0‖<2*(‖q0‖+1) by linarith only [norm_nonneg q0]) he0
    rwa [heDen] at H
  have hehalf : ε<(1/2:ℝ) := by
    have H := mul_le_mul_of_nonneg_left (show (2:ℝ)≤2*(‖q0‖+1) by linarith only [norm_nonneg q0]) he0.le
    rw [heDen] at H
    nlinarith only [H,hδhalf]
  let q := ε • q0
  have hqnorm : ‖q‖=ε*‖q0‖ := by rw [show q=ε • q0 from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos he0]
  have hn : 0<‖q‖ := by rw [hqnorm];exact mul_pos he0 hn0
  have hqδ : ‖q‖<δ := by rwa [hqnorm]
  have haa : ⟪a,a⟫=1 := by rw [real_inner_self_eq_norm_sq,h.norm_a];norm_num
  have horth : ⟪a,q⟫=0 := by
    change ⟪a,ε • (b-⟪a,b⟫ • a)⟫=0
    rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right,haa,mul_one,sub_self,mul_zero]
  let θ := Complex.arg (orientedTangentComplex a (rayPoint q))
  have Hpolar : q=‖q‖ • dartAngularTangent a θ :=
    rightSurjective_tangent_polar a q h.norm_a horth hn
  let s : MeshVertexLinkParameters δ := ⟨⟨‖q‖,hn,hqδ⟩,θ⟩
  let p := meshVertexLinkPoint a h.norm_a δ hδhalf s
  have hvec : (meshVertexLinkTangent a h.norm_a δ hδhalf s:Pt)=q := Hpolar.symm
  have hpval : (p:Pt)=rayPoint (a+q) := by
    change rayPoint (a+(meshVertexLinkTangent a h.norm_a δ hδhalf s:Pt))=_
    rw [hvec]
  have hA : 0<1-ε*⟪a,b⟫ := by
    have H := mul_le_mul_of_nonneg_left hab.2.le he0.le
    nlinarith only [H,hehalf]
  have hcone : a+q∈nonnegativeThreeCone a b c := by
    refine ⟨1-ε*⟪a,b⟫,ε,0,hA.le,he0.le,le_refl _,?_⟩
    dsimp [q,q0]
    unfold shortTangent
    module
  refine ⟨p,⟨s,rfl⟩,?_⟩
  change (p:Pt)∈nonnegativeThreeCone a b c
  rw [hpval]
  exact properSplit_rayPoint_cone a b c (a+q) hcone

theorem finiteVertexLink_incident_facet_meets (t : Pt×Pt×Pt)
    (h : ActualProperConeTriangle t.1 t.2.1 t.2.2) (u : Pt) (hu : ‖u‖=1)
    (hut : u∈finiteMeshTripleVertices t) (δ : ℝ) (hδ0 : 0<δ) (hδhalf : δ≤(1/2:ℝ)) :
    (meshVertexLinkPatch u hu δ hδhalf∩sphericalMinorTriangle t.1 t.2.1 t.2.2).Nonempty := by
  rcases t with ⟨a,b,c⟩
  change u∈({a,b,c}:Set Pt) at hut
  rcases hut with hut|hut|hut
  · subst u
    exact finiteVertexLink_first_facet_meets h δ hδ0 hδhalf
  · subst u
    obtain ⟨p,hpK,hpT⟩ := finiteVertexLink_first_facet_meets (properSplit_triangle_swap_first h) δ hδ0 hδhalf
    refine ⟨p,hpK,?_⟩
    change (p:Pt)∈nonnegativeThreeCone a b c
    change (p:Pt)∈nonnegativeThreeCone b a c at hpT
    rwa [nonnegativeThreeCone_swap_first b a c] at hpT
  · subst u
    obtain ⟨p,hpK,hpT⟩ := finiteVertexLink_first_facet_meets
      (properSplit_triangle_swap_first (properSplit_triangle_swap_last h)) δ hδ0 hδhalf
    refine ⟨p,hpK,?_⟩
    change (p:Pt)∈nonnegativeThreeCone a b c
    change (p:Pt)∈nonnegativeThreeCone c a b at hpT
    rwa [←nonnegativeThreeCone_rotate a b c] at hpT

#print axioms finiteVertexLink_first_facet_meets
#print axioms finiteVertexLink_incident_facet_meets
end
end Erdos1084.PaperBCompletion
