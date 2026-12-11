import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.Quotient
import Mathlib.Logic.Relation

/-! Pure finite dual-component linear algebra, over ANY field, allowing
parallel edges and loops. Actual star-cycle construction remains separate. -/
namespace Erdos1084.PaperBCompletion
open Module Classical
noncomputable section
set_option maxHeartbeats 500000
variable {K E F : Type*} [Field K] [Fintype E] [Fintype F]

def finiteEdgeComponentSetoid (s t : E→F) : Setoid F :=
  Relation.EqvGen.setoid (fun a b=>∃e,s e=a ∧ t e=b)

abbrev FiniteEdgeComponent (s t : E→F) := Quotient (finiteEdgeComponentSetoid s t)

instance finiteEdgeComponentFintype (s t : E→F) : Fintype (FiniteEdgeComponent s t) := Fintype.ofFinite _

def finiteEdgeCoboundary (s t : E→F) : (F→K) →ₗ[K] (E→K) where
  toFun f e := f (t e)-f (s e)
  map_add' f g := by ext e;simp only [Pi.add_apply];ring
  map_smul' c f := by ext e;simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply];ring

theorem finiteEdgeCoboundary_mem_ker (s t : E→F) (f : F→K) :
    f∈LinearMap.ker (finiteEdgeCoboundary (K:=K) s t) ↔ ∀e,f (s e)=f (t e) := by
  change (fun e=>f (t e)-f (s e))=0 ↔ _
  simp only [funext_iff,Pi.zero_apply,sub_eq_zero,eq_comm]

theorem finiteEdgeInvariant_same_component (s t : E→F) (f : F→K)
    (hf : ∀e,f (s e)=f (t e)) {a b : F}
    (h : Relation.EqvGen (fun a b=>∃e,s e=a ∧ t e=b) a b) : f a=f b := by
  induction h with
  | rel a b h=>obtain ⟨e,rfl,rfl⟩ := h;exact hf e
  | refl=>rfl
  | symm a b h ih=>exact ih.symm
  | trans a b c h1 h2 ih1 ih2=>exact ih1.trans ih2

def finiteEdgeKernelComponentEquiv (s t : E→F) :
    LinearMap.ker (finiteEdgeCoboundary (K:=K) s t) ≃ₗ[K] (FiniteEdgeComponent s t→K) where
  toFun f := Quotient.lift (fun a=>f.val a)
    (fun _ _ h=>finiteEdgeInvariant_same_component s t f.val
      ((finiteEdgeCoboundary_mem_ker s t f.val).mp f.property) h)
  invFun g := by
    refine ⟨fun a=>g (Quotient.mk _ a),?_⟩
    apply (finiteEdgeCoboundary_mem_ker s t _).mpr
    intro e
    apply congrArg g
    exact Quotient.sound (Relation.EqvGen.rel (s e) (t e) ⟨e,rfl,rfl⟩)
  left_inv f := by apply Subtype.ext;funext a;rfl
  right_inv g := by funext q;exact Quotient.inductionOn q (fun _=>rfl)
  map_add' f g := by funext q;exact Quotient.inductionOn q (fun _=>rfl)
  map_smul' c f := by funext q;exact Quotient.inductionOn q (fun _=>rfl)

theorem finiteEdge_component_kernel_finrank (s t : E→F) :
    finrank K (LinearMap.ker (finiteEdgeCoboundary (K:=K) s t))=
      Fintype.card (FiniteEdgeComponent s t) := by
  rw [(finiteEdgeKernelComponentEquiv (K:=K) s t).finrank_eq]
  simp

/-- Independent auxiliary-vertex star cycles give a dual component lower
bound. This is linear algebra only: actual independence and cycle identities
must be DERIVED by the mesh implementation before this can be applied. -/
theorem finiteEdge_component_rank_lower_bound {A : Type*} [Fintype A]
    (s t : E→F) (S : (A→K) →ₗ[K] Module.Dual K (E→K))
    (hS : Function.Injective S)
    (hcycle : (finiteEdgeCoboundary (K:=K) s t).dualMap.comp S=0) :
    Fintype.card F+Fintype.card A≤Fintype.card E+Fintype.card (FiniteEdgeComponent s t) := by
  let d := finiteEdgeCoboundary (K:=K) s t
  have hsub : LinearMap.range S≤LinearMap.ker d.dualMap := by
    rintro q ⟨x,rfl⟩
    change d.dualMap (S x)=0
    exact LinearMap.congr_fun hcycle x
  have hdim := Submodule.finrank_mono hsub
  have hSdim : finrank K (LinearMap.range S)=Fintype.card A := by
    rw [LinearMap.finrank_range_of_inj hS]
    simp
  rw [hSdim] at hdim
  have Hd := d.finrank_range_add_finrank_ker
  have Hdual := d.dualMap.finrank_range_add_finrank_ker
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range] at Hdual
  have hEdim : finrank K (Module.Dual K (E→K))=Fintype.card E := by simp
  have hFdim : finrank K (F→K)=Fintype.card F := by simp
  rw [hEdim] at Hdual
  rw [hFdim] at Hd
  have HC := finiteEdge_component_kernel_finrank (K:=K) s t
  change finrank K (LinearMap.ker d)=_ at HC
  omega

#print axioms finiteEdgeKernelComponentEquiv
#print axioms finiteEdge_component_kernel_finrank
#print axioms finiteEdge_component_rank_lower_bound
end
end Erdos1084.PaperBCompletion
