import PaperBCompletion.ActualDartRegionInjectiveChamberChart

/-! Actual octant invariants for plane refinement: nonnegative pair products
and a uniform positive hemisphere margin, both derived from original planes. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section

theorem injectiveClosedCone_coordinate_product {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (σ : InjectivePlaneIndex X o→Bool) (p q : Pt)
    (hp : p∈injectiveClosedCone hX σ) (hq : q∈injectiveClosedCone hX σ) (i : Fin 3) : 0≤p i*q i := by
  have Hp := hp (.inl i)
  have Hq := hq (.inl i)
  cases hs : σ (.inl i)
  · have hp0 : p i≤0 := by simpa [injectivePlaneNormal,complementarySignedNormal,hs,EuclideanSpace.inner_single_left] using Hp
    have hq0 : q i≤0 := by simpa [injectivePlaneNormal,complementarySignedNormal,hs,EuclideanSpace.inner_single_left] using Hq
    exact mul_nonneg_of_nonpos_of_nonpos hp0 hq0
  · have hp0 : 0≤p i := by simpa [injectivePlaneNormal,complementarySignedNormal,hs,EuclideanSpace.inner_single_left] using Hp
    have hq0 : 0≤q i := by simpa [injectivePlaneNormal,complementarySignedNormal,hs,EuclideanSpace.inner_single_left] using Hq
    exact mul_nonneg hp0 hq0

theorem injectiveClosedCone_pair_inner_nonneg {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (σ : InjectivePlaneIndex X o→Bool) (p q : Pt)
    (hp : p∈injectiveClosedCone hX σ) (hq : q∈injectiveClosedCone hX σ) : 0≤⟪p,q⟫ := by
  rw [rightTransport_inner_coords]
  exact add_nonneg (add_nonneg (injectiveClosedCone_coordinate_product hX σ p q hp hq 0)
    (injectiveClosedCone_coordinate_product hX σ p q hp hq 1))
      (injectiveClosedCone_coordinate_product hX σ p q hp hq 2)

theorem injectiveOctantSign_sq {X : Finset Pt} {o : Pt} (σ : InjectivePlaneIndex X o→Bool)
    (i : Fin 3) : (injectiveOctantSign σ i)^2=1 := by
  cases hs : σ (.inl i) <;> simp [injectiveOctantSign,hs]

theorem injectiveOctantAxis_norm_sq {X : Finset Pt} {o : Pt} (σ : InjectivePlaneIndex X o→Bool) :
    ‖injectiveOctantAxis σ‖^2=3 := by
  have h0 : injectiveOctantAxis σ 0=injectiveOctantSign σ 0 := by simp [injectiveOctantAxis,quadCoord,PiLp.single_apply]
  have h1 : injectiveOctantAxis σ 1=injectiveOctantSign σ 1 := by simp [injectiveOctantAxis,quadCoord,PiLp.single_apply]
  have h2 : injectiveOctantAxis σ 2=injectiveOctantSign σ 2 := by simp [injectiveOctantAxis,quadCoord,PiLp.single_apply]
  rw [←real_inner_self_eq_norm_sq,rightTransport_inner_coords,h0,h1,h2]
  nlinarith [injectiveOctantSign_sq σ 0,injectiveOctantSign_sq σ 1,injectiveOctantSign_sq σ 2]

theorem injectiveClosedChamber_uniform_hemisphere {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (σ : InjectivePlaneIndex X o→Bool) (p : InjectiveClosedChamber hX σ) :
    1/Real.sqrt 3≤⟪rayPoint (injectiveOctantAxis σ),(p.val:Pt)⟫ := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have hsn := Real.sqrt_nonneg (3:ℝ)
  have hn : ‖injectiveOctantAxis σ‖=Real.sqrt 3 := by
    nlinarith [injectiveOctantAxis_norm_sq σ,norm_nonneg (injectiveOctantAxis σ)]
  have hp := injectiveClosedChamber_height_ge_one hX σ p
  rw [rayPoint,real_inner_smul_left,hn]
  have hr : 0<Real.sqrt (3:ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have H := mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr hr.le)
  simpa only [one_div,mul_one] using H

/-- Every actual nonnegative cone combination stays in the same refinement
chamber; normalization preserves it as well. -/
theorem injectiveClosedCone_nonnegative_combination {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (σ : InjectivePlaneIndex X o→Bool) (p q : Pt)
    (hp : p∈injectiveClosedCone hX σ) (hq : q∈injectiveClosedCone hX σ)
    (a b : ℝ) (ha : 0≤a) (hb : 0≤b) : a • p+b • q∈injectiveClosedCone hX σ := by
  intro i
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  exact add_nonneg (mul_nonneg ha (hp i)) (mul_nonneg hb (hq i))

#print axioms injectiveClosedCone_pair_inner_nonneg
#print axioms injectiveClosedChamber_uniform_hemisphere
end
end Erdos1084.PaperBCompletion
