import PaperBCompletion.ActualComplementaryRegions
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Analysis.Convex.Topology

/-! Finite actual-plane arrangements: density off equators and connected strict
sign chambers, proved on the original Euclidean unit sphere. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section

private theorem finite_direction_norm (p : UnitDirections) : ‖(p:Pt)‖=1 := by
  simpa only [Metric.mem_sphere,dist_zero_right] using p.property

def complementaryOffPlane (n : Pt) : Set UnitDirections := {p|⟪n,(p:Pt)⟫≠0}

theorem complementaryOffPlane_isOpen (n : Pt) : IsOpen (complementaryOffPlane n) :=
  isOpen_ne.preimage (continuous_const.inner continuous_subtype_val)

/-- Explicit normal perturbation, not an assumed nowhere-density fact. -/
theorem complementaryOffPlane_dense (n : Pt) (hn : n≠0) : Dense (complementaryOffPlane n) := by
  intro p
  by_cases hp : ⟪n,(p:Pt)⟫=0
  · have hpp : ⟪(p:Pt),(p:Pt)⟫=(1:ℝ) := by
      rw [real_inner_self_eq_norm_sq,finite_direction_norm];norm_num
    have hpn : ⟪(p:Pt),n⟫=0 := by rw [real_inner_comm];exact hp
    have hq (t : ℝ) : 0<‖(p:Pt)+t • n‖ := by
      apply norm_pos_iff.mpr
      intro he
      have H := congrArg (fun q:Pt=>⟪(p:Pt),q⟫) he
      simp only [inner_add_right,real_inner_smul_right,hpp,hpn,mul_zero,add_zero,inner_zero_right] at H
      norm_num at H
    let f : ℝ→UnitDirections := fun t=>⟨rayPoint ((p:Pt)+t • n),by
      simpa only [Metric.mem_sphere,dist_zero_right] using rayPoint_norm_one _ (hq t)⟩
    have hc : Continuous f := by
      apply Continuous.subtype_mk
      have H : Continuous (fun t:ℝ=>(p:Pt)+t • n) := continuous_const.add (continuous_id.smul continuous_const)
      exact (H.norm.inv₀ (fun t=>(hq t).ne')).smul H
    have hf0 : f 0=p := by
      apply Subtype.ext
      simp [f,rayPoint,finite_direction_norm]
    have hi : f '' Ioi (0:ℝ)⊆complementaryOffPlane n := by
      rintro q ⟨t,ht,rfl⟩
      change ⟪n,rayPoint ((p:Pt)+t • n)⟫≠0
      rw [rayPoint_inner,inner_add_right,real_inner_smul_right,hp,zero_add]
      exact div_ne_zero (mul_ne_zero ht.ne' (by rw [real_inner_self_eq_norm_sq];exact pow_ne_zero _ (norm_ne_zero_iff.mpr hn))) (hq t).ne'
    have h0 : (0:ℝ)∈closure (Ioi (0:ℝ)) := by rw [closure_Ioi];exact Set.mem_Ici.mpr (le_refl _)
    have H := closure_mono hi (mem_closure_image hc.continuousAt h0)
    rwa [hf0] at H
  · exact subset_closure hp

theorem complementaryOffPlanes_dense {ι : Type*} [Finite ι] (N : ι→Pt)
    (hN : ∀i,N i≠0) : Dense (⋂i,complementaryOffPlane (N i)) := by
  exact dense_iInter_of_isOpen (fun i=>complementaryOffPlane_isOpen (N i))
    (fun i=>complementaryOffPlane_dense (N i) (hN i))

def complementarySignedNormal {ι : Type*} (N : ι→Pt) (σ : ι→Bool) (i : ι) : Pt :=
  if σ i then N i else -(N i)

def complementaryChamberCone {ι : Type*} (N : ι→Pt) (σ : ι→Bool) : Set Pt :=
  {q|∀i,0<⟪complementarySignedNormal N σ i,q⟫}

def complementaryStrictChamber {ι : Type*} (N : ι→Pt) (σ : ι→Bool) : Set UnitDirections :=
  {p|(p:Pt)∈complementaryChamberCone N σ}

theorem complementaryChamberCone_convex {ι : Type*} (N : ι→Pt) (σ : ι→Bool) :
    Convex ℝ (complementaryChamberCone N σ) := by
  intro x hx y hy a b ha hb hab i
  change 0<⟪complementarySignedNormal N σ i,a • x+b • y⟫
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  rcases ha.eq_or_lt with rfl|ha
  · have hb1 : b=1 := by linarith
    simpa only [zero_mul,zero_add,hb1,one_mul] using hy i
  · exact add_pos_of_pos_of_nonneg (mul_pos ha (hx i)) (mul_nonneg hb (hy i).le)

theorem complementaryChamberCone_norm_pos {ι : Type*} [Nonempty ι] (N : ι→Pt) (σ : ι→Bool)
    (q : complementaryChamberCone N σ) : 0<‖(q:Pt)‖ := by
  apply norm_pos_iff.mpr
  intro hq
  have H := q.property (Classical.choice (inferInstance:Nonempty ι))
  rw [hq,inner_zero_right] at H
  exact lt_irrefl _ H

def complementaryChamberProjection {ι : Type*} [Nonempty ι] (N : ι→Pt) (σ : ι→Bool)
    (q : complementaryChamberCone N σ) : UnitDirections :=
  ⟨rayPoint (q:Pt),by
    simpa only [Metric.mem_sphere,dist_zero_right] using
      rayPoint_norm_one _ (complementaryChamberCone_norm_pos N σ q)⟩

theorem complementaryChamberProjection_continuous {ι : Type*} [Nonempty ι] (N : ι→Pt) (σ : ι→Bool) :
    Continuous (complementaryChamberProjection N σ) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.norm.inv₀ (fun q=>(complementaryChamberCone_norm_pos N σ q).ne')).smul
    continuous_subtype_val

theorem complementaryChamberProjection_range {ι : Type*} [Nonempty ι] (N : ι→Pt) (σ : ι→Bool) :
    Set.range (complementaryChamberProjection N σ)=complementaryStrictChamber N σ := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩ i
    change 0<⟪complementarySignedNormal N σ i,rayPoint (q:Pt)⟫
    rw [rayPoint_inner]
    exact div_pos (q.property i) (complementaryChamberCone_norm_pos N σ q)
  · intro hp
    refine ⟨⟨(p:Pt),hp⟩,?_⟩
    apply Subtype.ext
    change rayPoint (p:Pt)=(p:Pt)
    simp only [rayPoint,finite_direction_norm,inv_one,one_smul]

theorem complementaryStrictChamber_isPreconnected {ι : Type*} [Nonempty ι]
    (N : ι→Pt) (σ : ι→Bool) : IsPreconnected (complementaryStrictChamber N σ) := by
  letI : PreconnectedSpace (complementaryChamberCone N σ) :=
    isPreconnected_iff_preconnectedSpace.mp (complementaryChamberCone_convex N σ).isPreconnected
  rw [←complementaryChamberProjection_range N σ]
  exact isPreconnected_range (complementaryChamberProjection_continuous N σ)

#print axioms complementaryOffPlane_dense
#print axioms complementaryOffPlanes_dense
#print axioms complementaryStrictChamber_isPreconnected
end
end Erdos1084.PaperBCompletion
