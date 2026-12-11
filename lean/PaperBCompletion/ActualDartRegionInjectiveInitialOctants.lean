import PaperBCompletion.ActualDartRegionInjectiveVertexPlanes

/-! The actual eight initial spherical octant triangles, with exact cone
coverage and null pair overlaps. This constructs the refinement base. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section

def injectiveInitialSign (τ : Fin 3→Bool) (i : Fin 3) : ℝ := if τ i then 1 else -1

def injectiveInitialVertex (τ : Fin 3→Bool) (i : Fin 3) : Pt :=
  injectiveInitialSign τ i • EuclideanSpace.single i 1

theorem injectiveInitialSign_sq (τ : Fin 3→Bool) (i : Fin 3) : (injectiveInitialSign τ i)^2=1 := by
  cases hi : τ i <;> simp [injectiveInitialSign,hi]

private theorem initial_sign_cancel (τ : Fin 3→Bool) (i : Fin 3) (a : ℝ) :
    injectiveInitialSign τ i*(a*injectiveInitialSign τ i)=a := by
  calc
    _ = a*(injectiveInitialSign τ i)^2 := by ring
    _ = a := by rw [injectiveInitialSign_sq,mul_one]

private theorem initial_combination_coordinates (τ : Fin 3→Bool) (A B C : ℝ) :
    (A • injectiveInitialVertex τ 0+B • injectiveInitialVertex τ 1+C • injectiveInitialVertex τ 2) 0=A*injectiveInitialSign τ 0 ∧
    (A • injectiveInitialVertex τ 0+B • injectiveInitialVertex τ 1+C • injectiveInitialVertex τ 2) 1=B*injectiveInitialSign τ 1 ∧
    (A • injectiveInitialVertex τ 0+B • injectiveInitialVertex τ 1+C • injectiveInitialVertex τ 2) 2=C*injectiveInitialSign τ 2 := by
  simp [injectiveInitialVertex,PiLp.single_apply]

theorem injectiveInitialCone_iff (τ : Fin 3→Bool) (p : Pt) :
    p∈triangleRayCone (injectiveInitialVertex τ 0) (injectiveInitialVertex τ 1) (injectiveInitialVertex τ 2) ↔
      ∀i : Fin 3,0≤ injectiveInitialSign τ i*p i := by
  constructor
  · rintro ⟨A,B,C,hA,hB,hC,rfl⟩ i
    fin_cases i
    all_goals dsimp only
    · change 0≤ injectiveInitialSign τ 0*(A • injectiveInitialVertex τ 0+B • injectiveInitialVertex τ 1+C • injectiveInitialVertex τ 2) 0
      rw [(initial_combination_coordinates τ A B C).1,initial_sign_cancel];exact hA
    · change 0≤ injectiveInitialSign τ 1*(A • injectiveInitialVertex τ 0+B • injectiveInitialVertex τ 1+C • injectiveInitialVertex τ 2) 1
      rw [(initial_combination_coordinates τ A B C).2.1,initial_sign_cancel];exact hB
    · change 0≤ injectiveInitialSign τ 2*(A • injectiveInitialVertex τ 0+B • injectiveInitialVertex τ 1+C • injectiveInitialVertex τ 2) 2
      rw [(initial_combination_coordinates τ A B C).2.2,initial_sign_cancel];exact hC
  · intro hp
    refine ⟨injectiveInitialSign τ 0*p 0,injectiveInitialSign τ 1*p 1,injectiveInitialSign τ 2*p 2,
      hp 0,hp 1,hp 2,?_⟩
    have H := initial_combination_coordinates τ (injectiveInitialSign τ 0*p 0)
      (injectiveInitialSign τ 1*p 1) (injectiveInitialSign τ 2*p 2)
    ext i
    fin_cases i
    all_goals dsimp only
    · change p 0=((injectiveInitialSign τ 0*p 0) • injectiveInitialVertex τ 0+(injectiveInitialSign τ 1*p 1) • injectiveInitialVertex τ 1+(injectiveInitialSign τ 2*p 2) • injectiveInitialVertex τ 2) 0
      rw [H.1]
      calc
        p 0 = injectiveInitialSign τ 0*(p 0*injectiveInitialSign τ 0) := (initial_sign_cancel τ 0 (p 0)).symm
        _ = (injectiveInitialSign τ 0*p 0)*injectiveInitialSign τ 0 := by ring
    · change p 1=((injectiveInitialSign τ 0*p 0) • injectiveInitialVertex τ 0+(injectiveInitialSign τ 1*p 1) • injectiveInitialVertex τ 1+(injectiveInitialSign τ 2*p 2) • injectiveInitialVertex τ 2) 1
      rw [H.2.1]
      calc
        p 1 = injectiveInitialSign τ 1*(p 1*injectiveInitialSign τ 1) := (initial_sign_cancel τ 1 (p 1)).symm
        _ = (injectiveInitialSign τ 1*p 1)*injectiveInitialSign τ 1 := by ring
    · change p 2=((injectiveInitialSign τ 0*p 0) • injectiveInitialVertex τ 0+(injectiveInitialSign τ 1*p 1) • injectiveInitialVertex τ 1+(injectiveInitialSign τ 2*p 2) • injectiveInitialVertex τ 2) 2
      rw [H.2.2]
      calc
        p 2 = injectiveInitialSign τ 2*(p 2*injectiveInitialSign τ 2) := (initial_sign_cancel τ 2 (p 2)).symm
        _ = (injectiveInitialSign τ 2*p 2)*injectiveInitialSign τ 2 := by ring

def injectiveInitialOctant (τ : Fin 3→Bool) : Set UnitDirections :=
  {p|(p:Pt)∈triangleRayCone (injectiveInitialVertex τ 0) (injectiveInitialVertex τ 1) (injectiveInitialVertex τ 2)}

theorem injectiveInitialOctants_cover : (⋃τ : Fin 3→Bool,injectiveInitialOctant τ)=Set.univ := by
  classical
  apply Set.eq_univ_of_forall
  intro p
  let τ : Fin 3→Bool := fun i=>if 0≤(p:Pt) i then true else false
  refine Set.mem_iUnion.mpr ⟨τ,?_⟩
  apply (injectiveInitialCone_iff τ (p:Pt)).mpr
  intro i
  by_cases hi : 0≤(p:Pt) i
  · simpa [injectiveInitialSign,τ,hi] using hi
  · have hn : (p:Pt) i≤0 := le_of_not_ge hi
    simpa [injectiveInitialSign,τ,hi] using hn

theorem injectiveInitialVertex_norm (τ : Fin 3→Bool) (i : Fin 3) : ‖injectiveInitialVertex τ i‖=1 := by
  cases hi : τ i <;> simp [injectiveInitialVertex,injectiveInitialSign,hi]

theorem injectiveInitialVertex_pair_inner (τ : Fin 3→Bool) (i j : Fin 3) (hij : i≠j) :
    ⟪injectiveInitialVertex τ i,injectiveInitialVertex τ j⟫=0 := by
  simp [injectiveInitialVertex,real_inner_smul_left,real_inner_smul_right,EuclideanSpace.inner_single_left,
    PiLp.single_apply,hij,Ne.symm hij]

#print axioms injectiveInitialCone_iff
#print axioms injectiveInitialOctants_cover
#print axioms injectiveInitialVertex_pair_inner
end
end Erdos1084.PaperBCompletion
