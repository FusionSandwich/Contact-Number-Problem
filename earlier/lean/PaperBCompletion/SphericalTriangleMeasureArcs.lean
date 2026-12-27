import PaperBCompletion.SphericalTriangleMeasureNormals

/-! Actual short geodesic arcs are null for the original angular measure.
The containing nonzero-normal equator is constructed, not assumed. -/

namespace Erdos1084.PaperBCompletion

open Set MeasureTheory Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace

def sphericalMinorArc (v w : QuadPt) : Set TriangleMeasureDirections :=
  {p | (p : QuadPt) ∈ minorArc v w}

theorem actual_short_arc_equator (v w : QuadPt) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw0 : (1/3 : ℝ) ≤ ⟪v,w⟫) (hvw1 : ⟪v,w⟫ ≤ 1/2) :
    ∃ n : QuadPt, n ≠ 0 ∧ sphericalMinorArc v w ⊆ triangleEquator n := by
  obtain ⟨e,he0,he1⟩ := exists_quad_pair_isometry v w hv hw ⟪v,w⟫
    (by linarith only [hvw0]) (by linarith only [hvw1]) rfl
  let n := e triangleConeNormal3
  have hn3 : ‖triangleConeNormal3‖ = 1 :=
    (triangle_support_norms (1/2) (1/2) (1/2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2
  have hnn : ‖n‖ = 1 := by change ‖e triangleConeNormal3‖ = 1; rw [e.norm_map,hn3]
  have hn : n ≠ 0 := norm_pos_iff.mp (by rw [hnn]; norm_num)
  have hb := triangleConeNormal3_basis 0 0 ⟪v,w⟫
  have hnv : ⟪n,v⟫ = 0 := by
    have hh := e.inner_map_map triangleConeNormal3 (quadCoord 1 0 0)
    rw [he0,hb.1] at hh
    exact hh
  have hnw : ⟪n,w⟫ = 0 := by
    have hh := e.inner_map_map triangleConeNormal3 (quadDiagonal ⟪v,w⟫)
    rw [he1,hb.2.1] at hh
    exact hh
  refine ⟨n,hn,?_⟩
  intro p hp
  obtain ⟨A,B,hA,hB,hs,hp⟩ := hp
  change ⟪(p : QuadPt),n⟫ = 0
  rw [hp,real_inner_comm n _,rayPoint_inner,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,hnv,hnw]
  simp only [mul_zero,zero_add,zero_div]

theorem actual_short_arc_solidAngle_zero (v w : QuadPt) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw0 : (1/3 : ℝ) ≤ ⟪v,w⟫) (hvw1 : ⟪v,w⟫ ≤ 1/2) :
    solidAngle (sphericalMinorArc v w) = 0 := by
  obtain ⟨n,hn,hs⟩ := actual_short_arc_equator v w hv hw hvw0 hvw1
  exact measure_mono_null hs (solidAngle_equator_zero n hn)

#print axioms actual_short_arc_equator
#print axioms actual_short_arc_solidAngle_zero

end Erdos1084.PaperBCompletion
