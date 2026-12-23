import PaperBUniform.SixQuadPentagonWindowCredit

/-! Exact outward certificates for the low-distortion quadrilateral and
pentagon cases. Two selected pairs suffice through 0.185, and three
selected pairs suffice through 0.35. -/
namespace Erdos1084.PaperBUniform

open Set Chain3D Chain3D.PaperB PaperBCompletion
open Classical

noncomputable section

local notation "πl" => (3.14159265358979323846:ℝ)
local notation "πu" => (3.14159265358979323847:ℝ)
local notation "R₀" => (158731/100000:ℝ)

private def quadPentagonWindowBounds (n : ℕ) (lo hi : ℝ) : Prop :=
  hi/(n:ℝ) ∈ Icc (0:ℝ) (1/6) ∧
    ∃ exposure diskLower : ℝ,
      (∀ w ∈ Icc (0:ℝ) hi, 0 ≤ quadRFreeUpper w →
        holePhi paperBFaceEpsilon (quadRFreeUpper w) ≤ exposure) ∧
      diskLower ≤ shortDistortionDiskArea (hi/(n:ℝ)) ∧
      R₀^2*(exposure+4.536000-(100000/158731)*lo/3)/6 -
        (n:ℝ)*diskLower/15 ≤ 1.89035

private theorem quad_pentagon_window_certified
    {n : ℕ} {lo hi angle ar G hr exposure s t diskLower : ℝ}
    (hu₀ : 0 ≤ hi/(n:ℝ)) (hu₁ : hi/(n:ℝ) ≤ 1/6) (hhi : hi ≤ 7/20)
    (ha : 0 ≤ angle) (ha₃ : angle ≤ 3)
    (hCos : 1-angle^2/2+angle^4/24-angle^6/720+angle^8/40320-angle^10/3628800+
      angle^12/479001600-angle^14/87178291200+angle^16/20922789888000 ≤ 1/2-hi/4)
    (hAr : ar^2 ≤ 4*πl^2-(4*angle)^2) (hArea₀ : 0 ≤ 2*πu-ar)
    (hG : (816496580927727/10^15:ℝ)*(2*πu-ar)-1152985986532/10^12+
      (2-3*hi)*(84246791357/10^12) ≤ G)
    (hG₁₂ : G ≤ 12) (hHr₀ : 0 ≤ hr) (hE₀ : 0 ≤ exposure)
    (hHr : hr^2 ≤ G*(4*πl-G))
    (hE : 2*πu*(1-(96275909244/10^11 : ℝ))+
      G*(96275909245/10^11 : ℝ)-hr*(27036074034/10^11 : ℝ) ≤ exposure)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hS : 1+2*(hi/(n:ℝ)) ≤ s^2)
    (hT : (3-2*(hi/(n:ℝ)))*(R₀^2-1) ≤ t^2)
    (hMargin : 0 ≤ 1-(s+t)/(2*R₀))
    (hD : diskLower ≤ 2*πl*R₀^2*(1-(s+t)/(2*R₀)))
    (hPrice : R₀^2*(exposure+4.536000-(100000/158731)*lo/3)/6 -
      (n:ℝ)*diskLower/15 ≤ 1.89035) : quadPentagonWindowBounds n lo hi := by
  refine ⟨⟨hu₀,hu₁⟩, exposure,diskLower,?_,?_,hPrice⟩
  · intro w hw hG₀
    have hCos' := (faceEnvelope_cos_upper_sixteen angle ha).trans hCos
    have hRw := quad_Rfree_upper_of_endpoint hw hhi ha (ha₃.trans Real.pi_gt_three.le)
      hCos' hAr hArea₀ hG
    exact quad_physical_free_upper_of_Rfree_bound hG₀ hRw hG₁₂ hHr₀ hE₀ hHr hE
  · exact short_distortion_disk_area_rational_lower hu₀ hs ht hS hT hMargin hD

private theorem quad_pentagon_two_window (W : ℝ) (hW : W ∈ Icc (0:ℝ) 0.185) :
    ∃ lo hi, W ∈ Icc lo hi ∧ quadPentagonWindowBounds 2 lo hi := by
  rcases le_or_gt W 0.065 with h | h0
  · refine ⟨0,0.065,⟨hW.1,h⟩,?_⟩
    apply quad_pentagon_window_certified (angle:=1.06586196) (ar:=4.615347236) (G:=0.360863556)
      (hr:=2.098695469) (exposure:=0.014011334) (s:=1.031988374) (t:=2.111844731) (diskLower:=0.153524436) <;> norm_num
  rcases le_or_gt W 0.105 with h | h1
  · refine ⟨0.065,0.105,⟨h0.le,h⟩,?_⟩
    apply quad_pentagon_window_certified (angle:=1.07725223) (ar:=4.57283935) (G:=0.385461485)
      (hr:=2.166857475) (exposure:=0.019264883) (s:=1.051189804) (t:=2.097404598) (diskLower:=0.129781365) <;> norm_num
  rcases le_or_gt W 0.13 with h | h2
  · refine ⟨0.105,0.13,⟨h1.le,h⟩,?_⟩
    apply quad_pentagon_window_certified (angle:=1.084335749) (ar:=4.545973309) (G:=0.401079006)
      (hr:=2.208900871) (exposure:=0.02293391) (s:=1.063014583) (t:=2.08832881) (diskLower:=0.116073022) <;> norm_num
  rcases le_or_gt W 0.15 with h | h3
  · refine ⟨0.13,0.15,⟨h2.le,h⟩,?_⟩
    apply quad_pentagon_window_certified (angle:=1.089983497) (ar:=4.524311352) (G:=0.413711112)
      (hr:=2.242251161) (exposure:=0.026078976) (s:=1.072380531) (t:=2.081039682) (diskLower:=0.105716583) <;> norm_num
  rcases le_or_gt W 0.16 with h | h4
  · refine ⟨0.15,0.16,⟨h3.le,h⟩,?_⟩
    apply quad_pentagon_window_certified (angle:=1.09280113) (ar:=4.513423162) (G:=0.420073878)
      (hr:=2.258836419) (exposure:=0.027720784) (s:=1.077032963) (t:=2.077385527) (diskLower:=0.100738493) <;> norm_num
  rcases le_or_gt W 0.17 with h | h5
  · refine ⟨0.16,0.17,⟨h4.le,h⟩,?_⟩
    apply quad_pentagon_window_certified (angle:=1.095614655) (ar:=4.502496423) (G:=0.42646812)
      (hr:=2.275364012) (exposure:=0.029408486) (s:=1.081665384) (t:=2.073724933) (diskLower:=0.095892302) <;> norm_num
  rcases le_or_gt W 0.175 with h | h6
  · refine ⟨0.17,0.175,⟨h5.le,h⟩,?_⟩
    apply quad_pentagon_window_certified (angle:=1.097019891) (ar:=4.497018493) (G:=0.429677129)
      (hr:=2.28360671) (exposure:=0.030269487) (s:=1.083974171) (t:=2.071892211) (diskLower:=0.093518317) <;> norm_num
  rcases le_or_gt W 0.18 with h | h7
  · refine ⟨0.175,0.18,⟨h6.le,h⟩,?_⟩
    apply quad_pentagon_window_certified (angle:=1.098424114) (ar:=4.491530813) (G:=0.432894099)
      (hr:=2.291835591) (exposure:=0.031141887) (s:=1.086278051) (t:=2.070057866) (diskLower:=0.091176896) <;> norm_num
  rcases le_or_gt W 0.183 with h | h8
  · refine ⟨0.18,0.183,⟨h7.le,h⟩,?_⟩
    apply quad_pentagon_window_certified (angle:=1.099266165) (ar:=4.488233502) (G:=0.434828121)
      (hr:=2.296766383) (exposure:=0.031670792) (s:=1.087658036) (t:=2.068956478) (diskLower:=0.089787621) <;> norm_num
  refine ⟨0.183,0.185,⟨h8.le,hW.2⟩,?_⟩
  apply quad_pentagon_window_certified (angle:=1.099827331) (ar:=4.486033333) (G:=0.436119071)
    (hr:=2.300050875) (exposure:=0.032025668) (s:=1.088577054) (t:=2.068221894) (diskLower:=0.088867908) <;> norm_num

private theorem quad_pentagon_three_window (W : ℝ) (hW : W ∈ Icc (0:ℝ) 0.35) :
    ∃ lo hi, W ∈ Icc lo hi ∧ quadPentagonWindowBounds 3 lo hi := by
  rcases le_or_gt W 0.155 with h | h0
  · refine ⟨0,0.155,⟨hW.1,h⟩,?_⟩
    apply quad_pentagon_window_certified (angle:=1.091392829) (ar:=4.518872058) (G:=0.416888575)
      (hr:=2.250551099) (exposure:=0.02689413) (s:=1.050396752) (t:=2.098008254) (diskLower:=0.130725822) <;> norm_num
  rcases le_or_gt W 0.25 with h | h1
  · refine ⟨0.155,0.25,⟨h0.le,h⟩,?_⟩
    apply quad_pentagon_window_certified (angle:=1.117979734) (ar:=4.413655925) (G:=0.478786853)
      (hr:=2.405696611) (exposure:=0.044542004) (s:=1.080123451) (t:=2.074945849) (diskLower:=0.097493111) <;> norm_num
  rcases le_or_gt W 0.3 with h | h2
  · refine ⟨0.25,0.3,⟨h1.le,h⟩,?_⟩
    apply quad_pentagon_window_certified (angle:=1.131834443) (ar:=4.356791284) (G:=0.512579619)
      (hr:=2.485664416) (exposure:=0.055456142) (s:=1.095445117) (t:=2.062704173) (diskLower:=0.082134182) <;> norm_num
  rcases le_or_gt W 0.33 with h | h3
  · refine ⟨0.3,0.33,⟨h2.le,h⟩,?_⟩
    apply quad_pentagon_window_certified (angle:=1.140104006) (ar:=4.322154935) (G:=0.533277868)
      (hr:=2.533176274) (exposure:=0.062538228) (s:=1.104536103) (t:=2.055324171) (diskLower:=0.07360205) <;> norm_num
  rcases le_or_gt W 0.345 with h | h4
  · refine ⟨0.33,0.345,⟨h3.le,h⟩,?_⟩
    apply quad_pentagon_window_certified (angle:=1.144226992) (ar:=4.304687102) (G:=0.543749189)
      (hr:=2.556812594) (exposure:=0.066229255) (s:=1.109053652) (t:=2.051624214) (diskLower:=0.069524979) <;> norm_num
  refine ⟨0.345,0.35,⟨h4.le,hW.2⟩,?_⟩
  apply quad_pentagon_window_certified (angle:=1.145599601) (ar:=4.29884199) (G:=0.547258001)
    (hr:=2.564674548) (exposure:=0.067481832) (s:=1.110555418) (t:=2.050389412) (diskLower:=0.068193715) <;> norm_num

theorem uniform_paid_six_nine_quad_pentagon_of_low_distortion
    {X : Finset Pt} {o : Pt} (hOuter : GeneralSphericalOuterIsoperimetry)
    (hInner : GeneralSphericalInnerIsoperimetry)
    (hX : UnitSeparated X) (ho : o ∈ X) (hd : contactDegree X o = 6)
    (he : (contactShortGraph X o).edgeFinset.card = 9)
    (hMax : ∀ v : ContactStarVertex X o, Fintype.card (ActualShortNeighbor v) ≤ 4)
    (hShape : actualNontriangularLengths (o:=o) hX = [4,5])
    (hSmall : (2 ≤ (starDistortedShortPairs X o).card ∧ starTotalShortDistortion X o ≤ 0.185) ∨
      (3 ≤ (starDistortedShortPairs X o).card ∧ starTotalShortDistortion X o ≤ 0.35)) :
    actualContactArea X o ≤ degreePriceBill X o+commonContactIncome X o := by
  have hW₀ : 0 ≤ starTotalShortDistortion X o := by
    unfold starTotalShortDistortion
    exact Finset.sum_nonneg (fun p hp => (star_short_distortion_bounds hX p hp).1)
  obtain ⟨n,hn,hnCard,lo,hi,hW,hBounds⟩ :
      ∃ n : ℕ, 0 < n ∧ n ≤ (starDistortedShortPairs X o).card ∧
        ∃ lo hi, starTotalShortDistortion X o ∈ Icc lo hi ∧ quadPentagonWindowBounds n lo hi := by
    rcases hSmall with h | h
    · exact ⟨2,by decide,h.1,quad_pentagon_two_window _ ⟨hW₀,h.2⟩⟩
    · exact ⟨3,by decide,h.1,quad_pentagon_three_window _ ⟨hW₀,h.2⟩⟩
  obtain ⟨hu,E,d,hE,hD,hCert⟩ := hBounds
  have hn₀ : (n:ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hn)
  have hMean : (n:ℝ)*(hi/(n:ℝ)) = hi := by field_simp [hn₀] <;> ring
  exact uniform_paid_six_nine_quad_pentagon_of_window
    hOuter hInner hX ho hd he hMax hShape hn hnCard hW hu hMean.ge hE hD hCert

#print axioms uniform_paid_six_nine_quad_pentagon_of_low_distortion

end
end Erdos1084.PaperBUniform
