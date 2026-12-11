import Mathlib.Algebra.BigOperators.Field
import PaperBUniform.OpenWheelGapGeometry
import PaperBUniform.OpenWheelPanelTransfer
import PaperBUniform.CompleteWheelPanelCertificate
import PaperBUniform.SixDistortionPrices
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! The nine-edge wheel with a single distorted spoke. Rotate the missing
rim slot to the closing position, enclose the four occupied gaps, and
use their sum for the upper bound on the closing gap. -/
namespace Erdos1084.PaperBUniform

open Set Chain3D Chain3D.PaperB PaperBCompletion OpenWheelGrid
open scoped BigOperators RealInnerProductSpace
open Classical

noncomputable section

def closingRotation (m : Fin 5) : Fin 5 ≃ Fin 5 where
  toFun i := i+(m+1)
  invFun i := i+((4 : Fin 5)-m)
  left_inv := by intro i; fin_cases m <;> fin_cases i <;> decide
  right_inv := by intro i; fin_cases m <;> fin_cases i <;> decide

theorem closingRotation_succ (m i : Fin 5) :
    closingRotation m (i+1) = closingRotation m i+1 := by
  fin_cases m <;> fin_cases i <;> decide

theorem closingRotation_last (m : Fin 5) : closingRotation m 4 = m := by
  fin_cases m <;> decide

/-- A six-site star with five short spokes and nine short edges has one
missing consecutive rim slot. The diagonal exclusion makes the list
of rim slots exhaustive. -/
theorem actual_nine_edge_wheel_missing_rim {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u : ContactStarVertex X o) (d : Fintype.card (ActualShortNeighbor u) = 5)
    (hd : contactDeg X o = 6) (he : (contactShortGraph X o).edgeFinset.card = 9) :
    ∃ m : Fin 5, ∀ j : Fin 5,
      (contactShortGraph X o).Adj (actualSortedWheelSites hX u d j.succ)
        (actualSortedWheelSites hX u d (j+1).succ) ↔ j ≠ m := by
  classical
  let G := contactShortGraph X o
  let V (i : Fin 5) := actualSortedWheelSites hX u d i.succ
  let A (x y : ContactStarVertex X o) : ℕ := if G.Adj x y then 1 else 0
  let B (i j : Fin 5) := A (V i) (V j)
  have hCard : Fintype.card (ContactStarVertex X o) = 6 := (contactStarVertex_card X o).trans hd
  let E := Equiv.ofBijective (actualSortedWheelSites hX u d)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨actualSortedWheelSites_injective hX u d,(Fintype.card_fin 6).trans hCard.symm⟩)
  have hE₀ : E 0 = u := rfl
  have hES (j : Fin 5) : E j.succ = V j := rfl
  have hHub (j : Fin 5) : G.Adj u (V j) := (actualFiveNeighborEquiv hX u d j).2
  have hDiag (j : Fin 5) : ¬G.Adj (V j) (V (j+2)) := by
    intro H
    have H' : (1/3:ℝ) < ⟪sortedWheelRay hX u d j,sortedWheelRay hX u d (j+2)⟫ := H.2
    linarith only [H',sorted_wheel_diagonal_dot_le hX u d j]
  have hDeg (w : ContactStarVertex X o) : (∑ j : Fin 6, A w (E j)) = G.degree w := by
    rw [Equiv.sum_comp E (A w)]
    unfold A
    rw [Finset.sum_boole,←G.card_neighborFinset_eq_degree]
    refine congrArg Finset.card ?_
    ext t
    simp
  have hTotal : (∑ i : Fin 6, ∑ j : Fin 6, A (E i) (E j)) = 18 := by
    simp_rw [hDeg]
    rw [Equiv.sum_comp E (fun x => G.degree x),G.sum_degrees_eq_twice_card_edges]
    change 2*(contactShortGraph X o).edgeFinset.card = 18
    rw [he]
  have hCenter : (∑ j : Fin 6, A (E 0) (E j)) = 5 := by
    rw [Fin.sum_univ_succ,hE₀]
    simp only [hES,A,G.irrefl,hHub,if_false,if_true,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one,zero_add]
    rfl
  have hSpoke (i : Fin 5) : (∑ j : Fin 6, A (E i.succ) (E j)) = 1+∑ j : Fin 5, B i j := by
    rw [Fin.sum_univ_succ,hE₀,hES]
    simp only [hES,B,show A (V i) u = 1 by simp [A,(hHub i).symm]]
  have hTurn (i : Fin 5) : (i+4)+1 = i := by fin_cases i <;> decide
  have hRow (i : Fin 5) : (∑ j : Fin 5, B i j) = B i (i+1)+B (i+4) ((i+4)+1) := by
    let F := closingRotation (i+4)
    have hF (j : Fin 5) : F j = i+j := by fin_cases i <;> fin_cases j <;> decide
    rw [←Equiv.sum_comp F (B i)]
    simp only [hF,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    change B i i + (B i (i+1) + (B i (i+2) + (B i (i+3) + B i (i+4)))) = _
    have h3 : (i+3)+2 = i := by fin_cases i <;> decide
    have hD₃ : ¬G.Adj (V i) (V (i+3)) := by
      intro H
      have h := hDiag (i+3)
      rw [h3] at h
      exact h H.symm
    rw [hTurn]
    simp only [B,A,G.irrefl,hDiag i,hD₃,if_false,zero_add,add_zero,
      show G.Adj (V i) (V (i+4)) ↔ G.Adj (V (i+4)) (V i) from ⟨fun h => h.symm,fun h => h.symm⟩]
  have hShift : (∑ i : Fin 5, B (i+4) ((i+4)+1)) = ∑ i : Fin 5, B i (i+1) := by
    exact Equiv.sum_comp (closingRotation 3) (fun i => B i (i+1))
  rw [Fin.sum_univ_succ,hCenter] at hTotal
  simp_rw [hSpoke,hRow,Finset.sum_add_distrib,hShift] at hTotal
  have hFive : (∑ _i : Fin 5, (1:ℕ)) = 5 := by simp
  rw [hFive] at hTotal
  have hRim : (∑ i : Fin 5, B i (i+1)) = 4 := by omega
  let N := (Finset.univ : Finset (Fin 5)).filter (fun i => ¬G.Adj (V i) (V (i+1)))
  have hComplement : (∑ i : Fin 5,
      (B i (i+1)+(if ¬G.Adj (V i) (V (i+1)) then (1:ℕ) else 0))) = 5 := by
    refine Eq.trans ?_ hFive
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : G.Adj (V i) (V (i+1)) <;> simp [A,B,h]
  rw [Finset.sum_add_distrib,hRim,Finset.sum_boole] at hComplement
  have hN : N.card = 1 := by change 4+N.card = 5 at hComplement; omega
  obtain ⟨m,hm⟩ := Finset.card_eq_one.mp hN
  refine ⟨m,?_⟩
  intro j
  have H : ¬G.Adj (V j) (V (j+1)) ↔ j = m := by
    simpa [N] using (show j ∈ N ↔ j = m by simp [hm])
  exact ⟨fun h hj => (H.mpr hj) h,fun hj => by_contra fun h => hj (H.mp h)⟩

private theorem real_gap_bracket_nat (H : ℕ) (h₀ : 6 ≤ H) (h₁ : H ≤ 9) (missing : Bool) :
    let q : ℝ := if missing then 1/3 else 1/2
    let a := Real.arccos (triangleAngleCos q ((H:ℝ)/18) (1/2))
    (gapLower H missing:ℝ)/1000000 ≤ a ∧ a ≤ (gapUpper H missing:ℝ)/1000000 := by
  let j : Fin 4 := ⟨H-6,by omega⟩
  have hj : 6+j.val = H := by dsimp [j]; omega
  simpa only [hj] using real_gap_bracket j missing

/-- If the four occupied rim slots are contacts and all spokes other
than the specified one are contacts, then the open wheel already pays
the degree-six budget from physical exposure alone. -/
theorem open_wheel_single_spoke_area {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u : ContactStarVertex X o) (d : Fintype.card (ActualShortNeighbor u) = 5)
    (missing varying : Fin 5)
    (hMissing : ⟪sortedWheelRay hX u d missing,sortedWheelRay hX u d (missing+1)⟫ ≤ (1/3:ℝ))
    (hRim : ∀ j : Fin 5, j ≠ missing →
      ⟪sortedWheelRay hX u d j,sortedWheelRay hX u d (j+1)⟫ = (1/2:ℝ))
    (hSpoke : ∀ j : Fin 5, j ≠ varying →
      ⟪contactStarRay u,sortedWheelRay hX u d j⟫ = (1/2:ℝ)) :
    actualContactArea X o ≤ 6*(1.884:ℝ) := by
  let e := closingRotation missing
  let k := e.symm varying
  let v (j : Fin 5) := sortedWheelRay hX u d (e j)
  let s (j : Fin 5) := ⟪contactStarRay u,v j⟫
  let x := s k
  let q (j : Fin 5) := ⟪v j,v (j+1)⟫
  let g (j : Fin 5) := fivePositiveGap (sortedWheelBearing hX u d) (e j)
  have he (j : Fin 5) : e (j+1) = e j+1 := closingRotation_succ _ _
  have hm : e 4 = missing := closingRotation_last missing
  have hv : e k = varying := e.apply_symm_apply _
  have hs (j : Fin 5) : s j ∈ Icc (1/3:ℝ) (1/2) := by
    let a := actualFiveNeighborEquiv hX u d (e j)
    exact ⟨a.2.2.le,contactStarRay_inner_le_half hX u a.val a.2.1⟩
  have hx : x ∈ Icc (1/3:ℝ) (1/2) := hs k
  have hExact (j : Fin 5) (hj : j ≠ k) : s j = (1/2:ℝ) :=
    hSpoke (e j) (fun h => hj (e.injective (h.trans hv.symm)))
  have hqMissing : q 4 ≤ (1/3:ℝ) := by
    unfold q v
    rw [he,hm]
    exact hMissing
  have hqRim (j : Fin 5) (hj : j ≠ 4) : q j = (1/2:ℝ) := by
    unfold q v
    rw [he]
    apply hRim
    intro hn
    exact hj (e.injective (hn.trans hm.symm))
  let y (j : Fin 5) := if k = j ∨ k = j+1 then x else (1/2:ℝ)
  have hY (j : Fin 5) : y j ∈ Icc (1/3:ℝ) (1/2) := by
    unfold y
    split_ifs
    · exact hx
    · norm_num
  have hAngle (j : Fin 5) : g j = Real.arccos (triangleAngleCos (q j) (y j) (1/2)) := by
    have H : g j = Real.arccos (triangleAngleCos (q j) (s j) (s (j+1))) := by
      unfold g
      rw [sorted_wheel_gap_eq_actual_angle hX u d (e j),←he j]
      change actualTriangleAngle (contactStarRay u) (v j) (v (j+1)) = _
      unfold q s
      have hvNorm (i : Fin 5) : ‖v i‖ = 1 := contactStarRay_norm _
      rw [←actualTriangleAngle_cos _ _ _ (contactStarRay_norm u) (hvNorm j) (hvNorm (j+1))]
      exact (Real.arccos_cos (InnerProductGeometry.angle_nonneg _ _)
        (InnerProductGeometry.angle_le_pi _ _)).symm
    rw [H]
    by_cases hk : k = j
    · have hj : j+1 ≠ k := by rw [hk]; fin_cases j <;> decide
      have hsj : s j = x := congrArg s hk.symm
      rw [hExact (j+1) hj,hsj]
      simp [y,hk]
    · by_cases hk' : k = j+1
      · rw [hExact j (Ne.symm hk),←hk']
        have hSym : triangleAngleCos (q j) (1/2) (s k) = triangleAngleCos (q j) (s k) (1/2) := by
          simp only [triangleAngleCos,triangleAngleDen,mul_comm]
        rw [hSym]
        simp [y,hk']
        rw [←hk']
      · rw [hExact j (Ne.symm hk),hExact (j+1) (Ne.symm hk')]
        simp [y,hk,hk']
  obtain ⟨b,hband⟩ : ∃ b : Fin 3,
      x ∈ Icc (((6+b.val:ℕ):ℝ)/18) (((7+b.val:ℕ):ℝ)/18) := by
    by_cases hb : x ≤ (7/18:ℝ)
    · refine ⟨0,?_⟩
      change x ∈ Icc (6/18:ℝ) (7/18)
      exact ⟨by linarith only [hx.1],hb⟩
    · by_cases hc : x ≤ (8/18:ℝ)
      · refine ⟨1,?_⟩
        change x ∈ Icc (7/18:ℝ) (8/18)
        exact ⟨(not_le.mp hb).le,hc⟩
      · refine ⟨2,?_⟩
        change x ∈ Icc (8/18:ℝ) (9/18)
        exact ⟨(not_le.mp hc).le,by linarith only [hx.2]⟩
  let L (j : Fin 5) := rimHeight k.val j.val (6+b.val)
  let U (j : Fin 5) := rimHeight k.val j.val (7+b.val)
  have hVal (j : Fin 5) : (j+1).val = (j.val+1)%5 := by
    rfl
  have hWhen (j : Fin 5) :
      (k.val = j.val ∨ k.val = (j.val+1)%5) ↔ (k = j ∨ k = j+1) := by
    rw [←hVal]
    simp only [Fin.ext_iff]
  have hLU (j : Fin 5) : 6 ≤ L j ∧ U j ≤ 9 ∧ (L j:ℝ)/18 ≤ y j ∧ y j ≤ (U j:ℝ)/18 := by
    unfold L U rimHeight y
    simp only [hWhen j]
    split_ifs
    · exact ⟨by omega,by have := b.isLt; omega,hband.1,hband.2⟩
    · norm_num
  have hLₘ (j : Fin 5) : (L j:ℝ)/18 ∈ Icc (1/3:ℝ) (1/2) := by
    have h : (6:ℝ) ≤ L j := by exact_mod_cast (hLU j).1
    exact ⟨by linarith only [h],((hLU j).2.2.1.trans (hY j).2)⟩
  have hUₘ (j : Fin 5) : (U j:ℝ)/18 ∈ Icc (1/3:ℝ) (1/2) := by
    have h : (U j:ℝ) ≤ 9 := by exact_mod_cast (hLU j).2.1
    exact ⟨(hY j).1.trans (hLU j).2.2.2,by linarith only [h]⟩
  have hLmax (j : Fin 5) : L j ≤ 9 := by
    have h : (L j:ℝ) ≤ 9 := by linarith only [(hLₘ j).2]
    exact_mod_cast h
  have hUmin (j : Fin 5) : 6 ≤ U j := by
    have h : (6:ℝ) ≤ U j := by linarith only [(hUₘ j).1]
    exact_mod_cast h
  have hLower (j : Fin 5) (m : Bool) (hq : q j ≤ (if m then (1/3:ℝ) else 1/2)) :
      (gapLower (L j) m:ℝ)/1000000 ≤ g j := by
    let p : ℝ := if m then 1/3 else 1/2
    have hp : p ∈ Icc (1/3:ℝ) (1/2) := by cases m <;> norm_num [p]
    have hd := triangle_angle_den_pos (y j) (1/2) (hY j).1 (hY j).2 (by norm_num) le_rfl
    have hcomp : triangleAngleCos (q j) (y j) (1/2) ≤ triangleAngleCos p (y j) (1/2) := by
      unfold triangleAngleCos
      exact div_le_div_of_nonneg_right (sub_le_sub_right hq _) hd.le
    rw [hAngle]
    exact (real_gap_bracket_nat (L j) (hLU j).1 (hLmax j) m).1.trans
      ((bearing_angle_mono_at_exact_spoke hp (hLₘ j) (hY j) (hLU j).2.2.1).trans
        (Real.arccos_le_arccos hcomp))
  have hUpper (j : Fin 5) (hj : j ≠ 4) : g j ≤ (gapUpper (U j) false:ℝ)/1000000 := by
    rw [hAngle,hqRim j hj]
    exact (bearing_angle_mono_at_exact_spoke (by norm_num) (hY j) (hUₘ j) (hLU j).2.2.2).trans
      (real_gap_bracket_nat (U j) (hUmin j) (hLU j).2.1 false).2
  have hTotal : (∑ j : Fin 5, g j) = 2*Real.pi := by
    exact (Equiv.sum_comp e (fivePositiveGap (sortedWheelBearing hX u d))).trans
      (five_positive_gap_sum _)
  have hOccupied (j : Fin 4) : j.castSucc ≠ (4:Fin 5) := by
    intro H
    have h := congrArg Fin.val H
    have := j.isLt
    change j.val = 4 at h
    omega
  have hSum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) (fun j _ =>
    hLower j.castSucc false (by simpa [hqRim _ (hOccupied j)]))
  rw [←Finset.sum_div,←Nat.cast_sum] at hSum
  rw [Fin.sum_univ_castSucc] at hTotal
  change (∑ j : Fin 4, g j.castSucc) + g 4 = 2*Real.pi at hTotal
  have hπ : Real.pi ≤ (piUpper:ℝ)/1000000 := by
    norm_num [piUpper]
    linarith only [Real.pi_lt_d20]
  have hClosing : g 4 ≤ (closingUpper k.val (6+b.val):ℝ)/1000000 := by
    unfold closingUpper
    rw [Nat.cast_sub (closing_subtraction k b),Nat.cast_mul,Nat.cast_ofNat,
      occupied_indices,List.map_ofFn,panel_sum_ofFn_eq_finset_sum]
    change g 4 ≤ (2*(piUpper:ℝ) - ((∑ j : Fin 4, gapLower (L j.castSucc) false : ℕ):ℝ))/1000000
    linarith only [hTotal,hSum,hπ]
  have hb2 : b ≠ 2 := by
    intro hb
    have hEx : (closingUpper k.val 8:ℝ) < (gapLower (rimHeight k.val 4 8) true:ℝ) := by
      exact_mod_cast last_band_excluded k
    have hBelow := hLower 4 true hqMissing
    subst hb
    change g 4 ≤ (closingUpper k.val 8:ℝ)/1000000 at hClosing
    change (gapLower (rimHeight k.val 4 8) true:ℝ)/1000000 ≤ g 4 at hBelow
    linarith only [hClosing,hBelow,hEx]
  have hbLt : b.val < 2 := by
    have := b.isLt
    have hne : b.val ≠ 2 := fun h => hb2 (Fin.ext h)
    omega
  let band : Fin 2 := ⟨b.val,hbLt⟩
  apply open_wheel_area_of_certified_gaps hX u d e he k band
  · intro j
    change s j ∈ Icc _ _
    by_cases hj : j = k
    · subst j
      have hw : widthClass k band k.val = ⟨b.val+1,Nat.succ_lt_succ band.isLt⟩ := if_pos rfl
      rw [hw]
      have hne : (⟨b.val+1,Nat.succ_lt_succ band.isLt⟩ : Fin 3) ≠ 0 := by
        intro h
        have := congrArg Fin.val h
        simp at this
      have h1 : heightLo ⟨b.val+1,Nat.succ_lt_succ band.isLt⟩ = 6+b.val := by
        unfold heightLo
        rw [if_neg hne]
        show 5+(b.val+1) = _
        omega
      have h2 : heightHi ⟨b.val+1,Nat.succ_lt_succ band.isLt⟩ = 7+b.val := by
        unfold heightHi
        rw [if_neg hne]
        show 6+(b.val+1) = _
        omega
      rw [h1,h2]
      exact hband
    · have hval : j.val ≠ k.val := fun h => hj (Fin.ext h)
      simp [widthClass,hval,heightLo,heightHi,hExact j hj] <;> norm_num
  · intro j
    by_cases hj : j = 4
    · subst j
      simpa [rimUpper,band] using hClosing
    · have hval : j.val ≠ 4 := fun h => hj (Fin.ext h)
      simpa [rimUpper,U,band,hval] using hUpper j hj

theorem star_distorted_pair_representation {X : Finset Pt} {o : Pt}
    (x y : ContactStarVertex X o) (hxy : (contactShortGraph X o).Adj x y)
    (hDot : ⟪contactStarRay x,contactStarRay y⟫ < (1/2:ℝ)) :
    let E := actualRCapEnumeration X o
    ∃ p ∈ starDistortedShortPairs X o,
      (E p.1 = x ∧ E p.2 = y) ∨ (E p.1 = y ∧ E p.2 = x) := by
  classical
  let E := actualRCapEnumeration X o
  have hForward (x y : ContactStarVertex X o) (hxy : (contactShortGraph X o).Adj x y)
      (hDot : ⟪contactStarRay x,contactStarRay y⟫ < (1/2:ℝ)) (hord : E.symm x < E.symm y) :
      (E.symm x,E.symm y) ∈ starDistortedShortPairs X o := by
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,hord,?_⟩
      simpa only [E,Equiv.apply_symm_apply] using hxy
    · unfold starShortDistortion starPairDot
      change 0 < (1/2:ℝ)-⟪contactStarRay (E (E.symm x)),contactStarRay (E (E.symm y))⟫
      rw [E.apply_symm_apply,E.apply_symm_apply]
      linarith only [hDot]
  dsimp only
  have hne : E.symm x ≠ E.symm y := fun h => hxy.ne (E.symm.injective h)
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨_,hForward x y hxy hDot h,Or.inl ⟨E.apply_symm_apply _,E.apply_symm_apply _⟩⟩
  · have hDot' : ⟪contactStarRay y,contactStarRay x⟫ < (1/2:ℝ) := by
      rwa [real_inner_comm]
    exact ⟨_,hForward y x hxy.symm hDot' h,Or.inr ⟨E.apply_symm_apply _,E.apply_symm_apply _⟩⟩

private theorem only_one_distorted_pair {X : Finset Pt} {o : Pt}
    (hone : (starDistortedShortPairs X o).card = 1)
    (a b c d : ContactStarVertex X o)
    (hab : (contactShortGraph X o).Adj a b) (hcd : (contactShortGraph X o).Adj c d)
    (h₁ : ⟪contactStarRay a,contactStarRay b⟫ < (1/2:ℝ))
    (h₂ : ⟪contactStarRay c,contactStarRay d⟫ < (1/2:ℝ)) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  classical
  obtain ⟨p,hp,hp'⟩ := star_distorted_pair_representation a b hab h₁
  obtain ⟨q,hq,hq'⟩ := star_distorted_pair_representation c d hcd h₂
  have hpq := Finset.card_le_one.mp hone.le p hp q hq
  subst q
  rcases hp' with ⟨ha,hb⟩ | ⟨hb,ha⟩ <;> rcases hq' with ⟨hc,hd⟩ | ⟨hd,hc⟩
  · exact Or.inl ⟨ha.symm.trans hc,hb.symm.trans hd⟩
  · exact Or.inr ⟨ha.symm.trans hd,hb.symm.trans hc⟩
  · exact Or.inr ⟨ha.symm.trans hd,hb.symm.trans hc⟩
  · exact Or.inl ⟨ha.symm.trans hc,hb.symm.trans hd⟩

/-- The single-distortion branch of the nine-edge price closes at every
six-contact star with a degree-five short-edge hub. -/
theorem uniform_paid_open_wheel_one_distortion {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (ho : o ∈ X) (hd : contactDeg X o = 6)
    (he : (contactShortGraph X o).edgeFinset.card = 9)
    (u : ContactStarVertex X o) (d : Fintype.card (ActualShortNeighbor u) = 5)
    (hone : (starDistortedShortPairs X o).card = 1) :
    actualContactArea X o ≤ degreePriceBill X o+commonContactIncome X o := by
  let V (i : Fin 5) := actualSortedWheelSites hX u d i.succ
  let G := contactShortGraph X o
  obtain ⟨m,hm⟩ := actual_nine_edge_wheel_missing_rim hX u d hd he
  have hmissing : ¬G.Adj (V m) (V (m+1)) := fun H => (hm m).mp H rfl
  obtain ⟨k,hk⟩ := open_wheel_has_distorted_spoke hX u d m hmissing
  have hsp (j : Fin 5) : G.Adj u (V j) := (actualFiveNeighborEquiv hX u d j).2
  have hdiff (j : Fin 5) : u ≠ V j := (hsp j).ne
  have hInj : Function.Injective V := by
    intro i j h
    exact Fin.succ_injective _ (actualSortedWheelSites_injective hX u d h)
  have hR : ∀ j : Fin 5, j ≠ m →
      ⟪sortedWheelRay hX u d j,sortedWheelRay hX u d (j+1)⟫ = (1/2:ℝ) := by
    intro j hj
    have hAdj : G.Adj (V j) (V (j+1)) := (hm j).mpr hj
    apply le_antisymm (contactStarRay_inner_le_half hX _ _ hAdj.ne)
    by_contra! hLt
    rcases only_one_distorted_pair hone u (V k) (V j) (V (j+1)) (hsp k) hAdj hk hLt with h | h
    · exact hdiff j h.1
    · exact hdiff (j+1) h.1
  have hS : ∀ j : Fin 5, j ≠ k →
      ⟪contactStarRay u,sortedWheelRay hX u d j⟫ = (1/2:ℝ) := by
    intro j hj
    apply le_antisymm (contactStarRay_inner_le_half hX u _ (hdiff j))
    by_contra! hLt
    rcases only_one_distorted_pair hone u (V k) u (V j) (hsp k) (hsp j) hk hLt with h | h
    · exact hj (hInj h.2.symm)
    · exact hdiff j h.1
  have hmNe : V m ≠ V (m+1) := fun h => (show m ≠ m+1 by fin_cases m <;> decide) (hInj h)
  have hMissing : ⟪sortedWheelRay hX u d m,sortedWheelRay hX u d (m+1)⟫ ≤ (1/3:ℝ) :=
    le_of_not_gt (fun h => hmissing ⟨hmNe,h⟩)
  have hArea := open_wheel_single_spoke_area hX u d m k hMissing hR hS
  have hIncome := star_distorted_short_income X hX o ho
  rw [hone] at hIncome
  rw [degreePriceBill_at_degree X o (0 : DegreeIndex) hd]
  rw [show (0 : DegreeIndex) = ⟨0,by decide⟩ from rfl]
  norm_num [missing,price]
  linarith only [hArea,hIncome]

#print axioms open_wheel_single_spoke_area
#print axioms actual_nine_edge_wheel_missing_rim
#print axioms uniform_paid_open_wheel_one_distortion

end
end Erdos1084.PaperBUniform
