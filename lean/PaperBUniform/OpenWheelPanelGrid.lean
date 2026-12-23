import PaperBUniform.CompleteWheelPanelGrid
import Init.Data.List.OfFn

/-! Rational panel certificate for an open wheel with one varying spoke.
The open rim slot is 4. The spoke is allowed to vary in either of the
first two height bands; the last height band fails the angle sum.
The integer checks are independent of the spherical measure theory. -/
namespace Erdos1084.PaperBUniform.OpenWheelGrid

open CompleteWheelGrid (cosineDenominator cosineNumerator)

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def heightDenominator : Nat := 12800
def angleDenominator : Nat := 1000000
def piUpper : Nat := 3141593

def south (i : Nat) : Bool := i < 32
def panelStep (i : Nat) : Nat := if south i then 150 else 252

def lo (i : Nat) : Nat :=
  if i % 32 = 0 then 1 else panelStep i * (i % 32)

def hi (i : Nat) : Nat := panelStep i * (i % 32 + 1)

def signedLo (i : Nat) : Int :=
  if south i then -(hi i : Int) else lo i

def signedHi (i : Nat) : Int :=
  if south i then -(lo i : Int) else hi i

theorem panel_bounds : ∀ i : Fin 64,
    0 < lo i.val ∧ lo i.val ≤ hi i.val ∧ hi i.val ≤ 8064 ∧
    -(heightDenominator:Int) ≤ signedLo i.val ∧ signedLo i.val ≤ (heightDenominator:Int) ∧
    -(heightDenominator:Int) ≤ signedHi i.val ∧ signedHi i.val ≤ (heightDenominator:Int) := by
  decide

def fixedWidths : List Nat := [
  746194, 735945, 725419, 714600, 703472, 692014, 680207, 668026,
  655447, 642440, 628973, 615010, 600510, 585426, 569704, 553283,
  536088, 518033, 499016, 478909, 457557, 434763, 410271, 383740,
  354691, 322423, 285821, 242898, 189362, 110681, 0, 0,
  756247, 772406, 787985, 802968, 817400, 831319, 844760, 857755,
  870330, 882512, 894321, 905778, 916902, 927709, 938212, 948426,
  958361, 968028, 977436, 986592, 995501, 1004170, 1012601, 1020797,
  1028758, 1036483, 1043968, 1051208, 1058197, 1064922, 1071370, 1077522]

def firstBandWidths : List Nat := [
  810933, 803888, 796658, 789234, 781609, 773774, 765719, 757434,
  748907, 740128, 731082, 721755, 712132, 702196, 691927, 681306,
  670310, 658913, 647088, 634802, 622022, 608707, 594812, 580286,
  565068, 549091, 532271, 514513, 495701, 475691, 454308, 431324,
  817845, 828952, 839648, 849912, 859768, 869236, 878332, 887075,
  895476, 903549, 911304, 918750, 925140, 930250, 935063, 939580,
  943799, 947716, 951325, 954618, 957588, 960221, 962503, 964417,
  965941, 967052, 967719, 967575, 966671, 965136, 962897, 959867]

def secondBandWidths : List Nat := [
  782518, 774026, 765313, 756368, 747180, 737736, 728022, 718024,
  707726, 697109, 686155, 674842, 663146, 651041, 638497, 625482,
  611958, 597884, 583210, 567883, 551837, 534998, 517278, 498569,
  478741, 457636, 435050, 410719, 384292, 355277, 322949, 286153,
  790854, 804261, 817191, 829625, 841593, 853124, 864243, 874970,
  885327, 895330, 904996, 914337, 923367, 932096, 939305, 945577,
  951565, 957268, 962686, 967816, 972653, 977191, 981421, 985333,
  988912, 992143, 995004, 997471, 999514, 1001097, 1002177, 1002601]

def widths (c : Fin 3) : List Nat :=
  if c = 0 then fixedWidths else if c = 1 then firstBandWidths else secondBandWidths

def heightLo (c : Fin 3) : Nat := if c = 0 then 9 else 5+c.val
def heightHi (c : Fin 3) : Nat := if c = 0 then 9 else 6+c.val

theorem height_bounds : ∀ c : Fin 3, heightLo c ≤ heightHi c ∧ heightHi c ≤ 9 := by decide

theorem widths_length : ∀ c : Fin 3, (widths c).length = 64 := by decide

def width (c : Fin 3) (i : Nat) : Nat := (widths c)[i]!

/-- Integer gate for a positive width at a height and latitude endpoint.
The cosine numerator is a lower bound on the cosine at the width. -/
abbrev EndpointGate (z : Int) (h w : Nat) : Prop :=
  0 ≤ cosineNumerator w ∧
    (63*(heightDenominator:Int)*18 - 100*z*h)^2*cosineDenominator^2 ≤
      10000*((heightDenominator:Int)^2-z^2)*(18^2-(h:Int)^2)*cosineNumerator w^2

abbrev WidthGate (c : Fin 3) (i w : Nat) : Prop :=
  w ≤ 1400000 ∧ (w = 0 ∨
    EndpointGate (signedLo i) (heightLo c) w ∧ EndpointGate (signedLo i) (heightHi c) w ∧
    EndpointGate (signedHi i) (heightLo c) w ∧ EndpointGate (signedHi i) (heightHi c) w)

private theorem widths_checked : ∀ c : Fin 3,
    ((widths c).zipIdx.all (fun p => decide (WidthGate c p.2 p.1))) = true := by
  decide

theorem width_gate (c : Fin 3) (i : Fin 64) : WidthGate c i.val (width c i.val) := by
  have h : i.val < (widths c).zipIdx.length := by simp [widths_length, i.isLt]
  have hm : (widths c).zipIdx[i.val] ∈ (widths c).zipIdx := List.getElem_mem h
  have H := List.all_eq_true.mp (widths_checked c) _ hm
  have He : (widths c).zipIdx[i.val] = (width c i.val,i.val) := by
    simp [width, getElem!_pos, widths_length, i.isLt]
  rw [He] at H
  exact of_decide_eq_true H

def gapLower (h : Nat) (missing : Bool) : Nat :=
  if missing then
    match h with
    | 6 => 1365227 | 7 => 1395827 | 8 => 1427079 | _ => 1459455
  else
    match h with
    | 6 => 1150261 | 7 => 1177786 | 8 => 1204609 | _ => 1230959

def gapUpper (h : Nat) (missing : Bool) : Nat := gapLower h missing + 1

def upperCosineDenominator : Int := 240*1000000^2*cosineDenominator

def upperCosineNumerator (m : Int) : Int := 240*1000000^2*cosineNumerator m + m^16

/-- At rim dot 1/2 or 1/3 and endpoint heights h/18, 1/2, the bearing
cosine is (18-h) or (12-h) divided by sqrt(3*(324-h^2)). -/
abbrev GapGate (h : Nat) (missing : Bool) : Prop :=
  let l := gapLower h missing
  let u := gapUpper h missing
  let p : Int := (if missing then 12 else 18) - (h:Int)
  let d : Int := 3*(324-(h:Int)^2)
  u ≤ 1500000 ∧ 0 ≤ cosineNumerator l ∧ 0 ≤ upperCosineNumerator u ∧
    p^2*cosineDenominator^2 ≤ d*cosineNumerator l^2 ∧
    d*upperCosineNumerator u^2 ≤ p^2*upperCosineDenominator^2

theorem gap_gate : ∀ (h : Fin 4) (missing : Bool), GapGate (6+h.val) missing := by
  decide

def rimHeight (varying k h : Nat) : Nat :=
  if varying = k ∨ varying = (k+1)%5 then h else 9

def closingUpper (varying h : Nat) : Nat :=
  2*piUpper - ((List.range 4).map fun k => gapLower (rimHeight varying k h) false).sum

theorem closing_subtraction : ∀ (varying : Fin 5) (band : Fin 3),
    ((List.range 4).map fun k => gapLower (rimHeight varying.val k (6+band.val)) false).sum
      ≤ 2*piUpper := by decide

theorem last_band_excluded : ∀ varying : Fin 5,
    closingUpper varying.val 8 < gapLower (rimHeight varying.val 4 8) true := by
  decide

def rimUpper (varying band k : Nat) : Nat :=
  if k = 4 then closingUpper varying (6+band)
  else gapUpper (rimHeight varying k (7+band)) false

def widthClass (varying : Fin 5) (band : Fin 2) (k : Nat) : Fin 3 :=
  if k = varying.val then ⟨band.val+1, Nat.succ_lt_succ band.isLt⟩ else 0

def panelSurplus (varying : Fin 5) (band : Fin 2) (i : Nat) : Nat :=
  ((List.range 5).map fun k =>
    rimUpper varying.val band.val k - width (widthClass varying band k) i
      - width (widthClass varying band ((k+1)%5)) i).sum

def weight (i : Nat) : Nat := hi i - lo i

theorem weights_sum : ((List.range 64).map weight).sum = 12862 := by decide

theorem panel_indices : List.range 64 = List.ofFn (fun i : Fin 64 => i.val) := by decide

theorem gap_indices : List.range 5 = List.ofFn (fun i : Fin 5 => i.val) := by decide

theorem occupied_indices : List.range 4 = List.ofFn (fun i : Fin 4 => i.val) := by decide

def freeNumerator (varying : Fin 5) (band : Fin 2) : Nat :=
  2*piUpper*(12800+8064-12862) +
    ((List.range 64).map fun i => weight i * panelSurplus varying band i).sum

theorem exposure_budget : ∀ (varying : Fin 5) (band : Fin 2),
    freeNumerator varying band * 158731^2 * 1000 ≤
      6*1884*100000^2*heightDenominator*angleDenominator := by
  decide

#print axioms width_gate
#print axioms gap_gate
#print axioms last_band_excluded
#print axioms exposure_budget

end Erdos1084.PaperBUniform.OpenWheelGrid
