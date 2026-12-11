import PaperBCompletion.ActualDartRegionInjectivePlanes

/-! Every ACTUAL closed arrangement chamber is homeomorphic to its actual
compact convex affine halfspace slice. Coordinate planes provide a derived
uniform hemisphere margin; no polygon, mesh or Euler premise is supplied. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section

theorem injectiveClosedCone_norm_le_height {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (σ : InjectivePlaneIndex X o→Bool) (q : Pt) (hq : q∈injectiveClosedCone hX σ) :
    ‖q‖≤⟪injectiveOctantAxis σ,q⟫ := by
  rw [injectiveClosedCone_height_abs hX σ q hq]
  have hn : ‖q‖^2=(q 0)^2+(q 1)^2+(q 2)^2 := by
    rw [←real_inner_self_eq_norm_sq,rightTransport_inner_coords]
    ring
  have h0 := sq_abs (q 0)
  have h1 := sq_abs (q 1)
  have h2 := sq_abs (q 2)
  have h01 := mul_nonneg (abs_nonneg (q 0)) (abs_nonneg (q 1))
  have h02 := mul_nonneg (abs_nonneg (q 0)) (abs_nonneg (q 2))
  have h12 := mul_nonneg (abs_nonneg (q 1)) (abs_nonneg (q 2))
  have hs : 0≤|q 0|+|q 1|+|q 2| := by positivity
  nlinarith [norm_nonneg q]

theorem injectiveClosedCone_smul {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (σ : InjectivePlaneIndex X o→Bool) {q : Pt} (hq : q∈injectiveClosedCone hX σ)
    {a : ℝ} (ha : 0≤a) : a • q∈injectiveClosedCone hX σ := by
  intro i
  rw [real_inner_smul_right]
  exact mul_nonneg ha (hq i)

theorem injectiveClosedCone_isClosed {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (σ : InjectivePlaneIndex X o→Bool) : IsClosed (injectiveClosedCone hX σ) := by
  have he : injectiveClosedCone hX σ=⋂i,{q:Pt|0≤⟪complementarySignedNormal (injectivePlaneNormal hX) σ i,q⟫} := by
    ext q;simp only [injectiveClosedCone,mem_setOf_eq,mem_iInter]
  rw [he]
  exact isClosed_iInter (fun i=>isClosed_le continuous_const (continuous_const.inner continuous_id))

def injectiveAffineSlice {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (σ : InjectivePlaneIndex X o→Bool) : Set Pt :=
  {q|q∈injectiveClosedCone hX σ ∧ ⟪injectiveOctantAxis σ,q⟫=1}

theorem injectiveAffineSlice_isClosed {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (σ : InjectivePlaneIndex X o→Bool) : IsClosed (injectiveAffineSlice hX σ) :=
  (injectiveClosedCone_isClosed hX σ).inter
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const)

theorem injectiveAffineSlice_convex {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (σ : InjectivePlaneIndex X o→Bool) : Convex ℝ (injectiveAffineSlice hX σ) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_,?_⟩
  · intro i
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hx.2,hy.2,mul_one,mul_one,hab]

theorem injectiveAffineSlice_isCompact {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (σ : InjectivePlaneIndex X o→Bool) : IsCompact (injectiveAffineSlice hX σ) := by
  apply (isCompact_closedBall (0:Pt) 1).of_isClosed_subset (injectiveAffineSlice_isClosed hX σ)
  intro q hq
  have H := injectiveClosedCone_norm_le_height hX σ q hq.1
  rw [hq.2] at H
  simpa only [Metric.mem_closedBall,dist_zero_right] using H

abbrev InjectiveClosedChamber {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (σ : InjectivePlaneIndex X o→Bool) := {p:UnitDirections //(p:Pt)∈injectiveClosedCone hX σ}

abbrev InjectiveAffinePolygon {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (σ : InjectivePlaneIndex X o→Bool) := {q:Pt //q∈injectiveAffineSlice hX σ}

private theorem injective_chamber_norm {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (σ : InjectivePlaneIndex X o→Bool) (p : InjectiveClosedChamber hX σ) : ‖(p.val:Pt)‖=1 := by
  simpa only [Metric.mem_sphere,dist_zero_right] using p.val.property

theorem injectiveClosedChamber_height_ge_one {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (σ : InjectivePlaneIndex X o→Bool) (p : InjectiveClosedChamber hX σ) :
    1≤⟪injectiveOctantAxis σ,(p.val:Pt)⟫ := by
  have H := injectiveClosedCone_norm_le_height hX σ (p.val:Pt) p.property
  rwa [injective_chamber_norm] at H

def injectiveChamberToAffine {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (σ : InjectivePlaneIndex X o→Bool) (p : InjectiveClosedChamber hX σ) : InjectiveAffinePolygon hX σ :=
  ⟨⟪injectiveOctantAxis σ,(p.val:Pt)⟫⁻¹ • (p.val:Pt),by
    have hp : 0<⟪injectiveOctantAxis σ,(p.val:Pt)⟫ := lt_of_lt_of_le zero_lt_one (injectiveClosedChamber_height_ge_one hX σ p)
    refine ⟨injectiveClosedCone_smul hX σ p.property (inv_nonneg.mpr hp.le),?_⟩
    rw [real_inner_smul_right,inv_mul_cancel₀ hp.ne']⟩

theorem injectiveAffinePolygon_norm_pos {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (σ : InjectivePlaneIndex X o→Bool) (q : InjectiveAffinePolygon hX σ) : 0<‖(q:Pt)‖ := by
  apply norm_pos_iff.mpr
  intro he
  have H := q.property.2
  rw [he,inner_zero_right] at H
  norm_num at H

def injectiveAffineToChamber {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (σ : InjectivePlaneIndex X o→Bool) (q : InjectiveAffinePolygon hX σ) : InjectiveClosedChamber hX σ :=
  ⟨⟨rayPoint (q:Pt),by
      simpa only [Metric.mem_sphere,dist_zero_right] using rayPoint_norm_one _ (injectiveAffinePolygon_norm_pos hX σ q)⟩,
    injectiveClosedCone_smul hX σ q.property.1 (inv_nonneg.mpr (norm_nonneg _))⟩

theorem injectiveChamberToAffine_continuous {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (σ : InjectivePlaneIndex X o→Bool) : Continuous (injectiveChamberToAffine hX σ) := by
  apply Continuous.subtype_mk
  have H : Continuous (fun p:InjectiveClosedChamber hX σ=>(p.val:Pt)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hp (p:InjectiveClosedChamber hX σ) : ⟪injectiveOctantAxis σ,(p.val:Pt)⟫≠0 :=
    (lt_of_lt_of_le zero_lt_one (injectiveClosedChamber_height_ge_one hX σ p)).ne'
  exact ((continuous_const.inner H).inv₀ hp).smul H

theorem injectiveAffineToChamber_continuous {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (σ : InjectivePlaneIndex X o→Bool) : Continuous (injectiveAffineToChamber hX σ) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.norm.inv₀ (fun q=>(injectiveAffinePolygon_norm_pos hX σ q).ne')).smul
    continuous_subtype_val

def injectiveChamberAffineHomeomorph {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (σ : InjectivePlaneIndex X o→Bool) : InjectiveClosedChamber hX σ ≃ₜ InjectiveAffinePolygon hX σ where
  toFun := injectiveChamberToAffine hX σ
  invFun := injectiveAffineToChamber hX σ
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    change rayPoint (⟪injectiveOctantAxis σ,(p.val:Pt)⟫⁻¹ • (p.val:Pt))=(p.val:Pt)
    rw [rayPoint_pos_smul _ (inv_pos.mpr (lt_of_lt_of_le zero_lt_one (injectiveClosedChamber_height_ge_one hX σ p))) _,
      rayPoint,injective_chamber_norm,inv_one,one_smul]
  right_inv q := by
    apply Subtype.ext
    change ⟪injectiveOctantAxis σ,rayPoint (q:Pt)⟫⁻¹ • rayPoint (q:Pt)=(q:Pt)
    rw [rayPoint_inner,q.property.2,one_div,inv_inv,rayPoint,smul_smul,
      mul_inv_cancel₀ (injectiveAffinePolygon_norm_pos hX σ q).ne',one_smul]
  continuous_toFun := injectiveChamberToAffine_continuous hX σ
  continuous_invFun := injectiveAffineToChamber_continuous hX σ

#print axioms injectiveAffineSlice_isCompact
#print axioms injectiveChamberAffineHomeomorph
end
end Erdos1084.PaperBCompletion
