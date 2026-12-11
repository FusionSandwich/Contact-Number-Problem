import PaperBUniform.CompleteWheelPanelGrid
import Init.Data.List.OfFn

/-! Exact scalar certificate for an open wheel with arbitrary spoke
heights. The same five lower bounds on the gaps are used at every
latitude. The integral is convex in the gaps, so the budget checks
put the remaining turn in one gap at a time. -/
namespace Erdos1084.PaperBUniform.OpenWheelManyGrid

open CompleteWheelGrid (cosineDenominator cosineNumerator)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def heightDenominator : Nat := 12800
def spokeDenominator : Nat := 120
def angleDenominator : Nat := 1000000
def piUpper : Nat := 3141593

def south (i : Nat) : Bool := i < 48
def step (i : Nat) : Nat := if south i then 120 else 168
def lo (i : Nat) : Nat := if i % 48 = 0 then 1 else step i * (i % 48)
def hi (i : Nat) : Nat := step i * (i % 48 + 1)
def signedLo (i : Nat) : Int := if south i then -(hi i : Int) else lo i
def signedHi (i : Nat) : Int := if south i then -(lo i : Int) else hi i
def weight (i : Nat) : Nat := hi i - lo i

def heightLo (b : Fin 3) : Nat :=
  match b.val with | 0 => 40 | 1 => 50 | _ => 58
def heightHi (b : Fin 3) : Nat :=
  match b.val with | 0 => 50 | 1 => 58 | _ => 60

def widths : List (Nat × Nat × Nat) := [
  (799100,759981,748212), (792957,752296,740077), (786687,744451,731768), (780286,736437,723279), (773749,728248,714600), (767071,719876,705723),
  (760247,711312,696638), (753271,702547,687335), (746138,693572,677801), (738840,684376,668026), (731371,674947,657996), (723723,665274,647696),
  (715889,655342,637110), (707860,645137,626221), (699627,634643,615010), (691180,623842,603455), (682509,612715,591533), (673602,601239,579217),
  (664447,589391,566478), (655030,577145,553283), (645337,564470,539593), (635350,551331,525364), (625053,537691,510548), (614426,523505,495086),
  (603447,508722,478909), (592093,493283,461936), (580336,477117,444069), (568146,460142,425187), (555491,442256,405141), (542330,423337,383740),
  (528621,403230,360732), (514313,381739,335775), (499347,358603,308386), (483654,333469,277830), (467154,305830,242898), (449748,274916,201303),
  (431316,239444,147481), (411710,196940,51696), (390740,141157,0), (368162,27248,0), (343643,0,0), (316714,0,0),
  (286679,0,0), (252406,0,0), (211820,0,0), (160148,0,0), (77680,0,0), (0,0,0),
  (805170,767573,756247), (813351,777804,767072), (821358,787821,777668), (829153,797575,787985), (836743,807081,798037), (844136,816349,807838),
  (851340,825391,817400), (858362,834217,826734), (865207,842836,835851), (871883,851257,844760), (878393,859489,853471), (884744,867538,861992),
  (890940,875411,870330), (896986,883116,878494), (902884,890658,886488), (908639,898043,894321), (914254,905277,901997), (919732,912363,909523),
  (925076,919307,916902), (928579,926112,924141), (931887,932784,931243), (935063,939324,938212), (938108,945150,945053), (941020,949853,951768),
  (943799,954431,958192), (946444,958886,964239), (948953,963217,970168), (951325,967426,975983), (953556,971512,981684), (955645,975475,987273),
  (957588,979313,992750), (959381,983025,998118), (961021,986611,1003375), (962503,990067,1008523), (963821,993393,1013562), (964969,996583,1018490),
  (965941,999637,1023308), (966730,1002548,1028014), (967325,1005314,1032607), (967719,1007928,1037083), (967857,1010384,1041442), (967575,1012676,1045680),
  (967039,1014796,1049793), (966232,1016734,1053777), (965136,1018480,1057626), (963726,1020024,1061334), (961980,1021350,1064894), (959867,1022445,1068299)]

def widthAt (r : Nat × Nat × Nat) (b : Fin 3) : Nat :=
  match b.val with | 0 => r.1 | 1 => r.2.1 | _ => r.2.2

def width (b : Fin 3) (i : Nat) : Nat := widthAt widths[i]! b

theorem widths_length : widths.length = 96 := by decide

abbrev EndpointGate (z : Int) (h w : Nat) : Prop :=
  let D := (heightDenominator:Int)
  let H := (spokeDenominator:Int)
  0 ≤ cosineNumerator w ∧
    (63*D*H-100*z*h)^2*cosineDenominator^2 ≤
      10000*(D^2-z^2)*(H^2-(h:Int)^2)*cosineNumerator w^2

abbrev WidthGate (b : Fin 3) (i w : Nat) : Prop :=
  w ≤ 1400000 ∧ (w = 0 ∨
    EndpointGate (signedLo i) (heightLo b) w ∧ EndpointGate (signedLo i) (heightHi b) w ∧
    EndpointGate (signedHi i) (heightLo b) w ∧ EndpointGate (signedHi i) (heightHi b) w)

private theorem widths_checked : ∀ b : Fin 3,
    (widths.zipIdx.all fun p => decide (WidthGate b p.2 (widthAt p.1 b))) = true := by decide

theorem width_gate (b : Fin 3) (i : Fin 96) : WidthGate b i.val (width b i.val) := by
  have h : i.val < widths.zipIdx.length := by simp [widths_length,i.isLt]
  have hm : widths.zipIdx[i.val] ∈ widths.zipIdx := List.getElem_mem h
  have hc := List.all_eq_true.mp (widths_checked b) _ hm
  have he : widths.zipIdx[i.val] = (widths[i.val]!,i.val) := by
    simp [getElem!_pos,widths_length,i.isLt]
  rw [he] at hc
  exact of_decide_eq_true hc

private def occupiedLower : List (List Nat) := [[1117979,1135882,1147694],[1135882,1164774,1186159],[1147694,1186159,1215797]]
private def missingLower : List (List Nat) := [[1318116,1341932,1360590],[1341932,1376294,1404231],[1360590,1404231,1440306]]

def gapLower (b c : Fin 3) (missing : Bool) : Nat :=
  ((if missing then missingLower else occupiedLower)[b.val]!)[c.val]!

abbrev GapGate (b c : Fin 3) (missing : Bool) : Prop :=
  let H := (spokeDenominator:Int)
  let a := (heightLo b:Int)
  let b' := (heightLo c:Int)
  let p := (if missing then (2:Int) else 3)*H^2-6*a*b'
  let n := cosineNumerator (gapLower b c missing)
  gapLower b c missing ≤ 1500000 ∧ 0 ≤ p ∧ 0 ≤ n ∧
    p^2*cosineDenominator^2 ≤ 36*(H^2-a^2)*(H^2-b'^2)*n^2

theorem gap_gate : ∀ (b c : Fin 3) (missing : Bool), GapGate b c missing := by decide

theorem panel_bounds : ∀ i : Fin 96,
    0 < lo i.val ∧ lo i.val ≤ hi i.val ∧ hi i.val ≤ 8064 ∧
    -(heightDenominator:Int) ≤ signedLo i.val ∧ signedLo i.val ≤ (heightDenominator:Int) ∧
    -(heightDenominator:Int) ≤ signedHi i.val ∧ signedHi i.val ≤ (heightDenominator:Int) := by
  decide

theorem weights_sum : ((List.range 96).map weight).sum = 13822 := by decide

theorem panel_indices : List.range 96 = List.ofFn (fun i : Fin 96 => i.val) := by decide

def lower (box : Fin 5 → Fin 3) (j : Fin 5) : Nat :=
  gapLower (box j) (box (j+1)) (j = 4)

def lowerSum (box : Fin 5 → Fin 3) : Nat := (List.ofFn (lower box)).sum
def slack (box : Fin 5 → Fin 3) : Nat := 2*piUpper-lowerSum box

def costStep : Nat := 120000
def firstKnot : Nat := 1100000

def knot (n : Nat) : Nat := firstKnot+costStep*n

def exactCost (a b : Fin 3) (g : Nat) : Nat :=
  (widths.zipIdx.map fun (r,i) => weight i * (g-widthAt r a-widthAt r b)).sum

def costs : List (List (List Nat)) := [
  [[891315600,1201032480,1589918160,2073664560,2671826160,3410370924,4319939916],
   [1357084560,1723164720,2166520320,2701925880,3347193120,4125398712,5060369472],
   [1468706280,1850417880,2308681200,2858031480,3515881073,4304755337,5247440825]],
  [[1357084560,1723164720,2166520320,2701925880,3347193120,4125398712,5060369472],
   [1865129040,2279470800,2769802080,3349431360,4035332340,4846093476,5802228372],
   [1987675080,2415467400,2918666640,3510294240,4207528973,5027292725,5989299725]],
  [[1468706280,1850417880,2308681200,2858031480,3515881073,4304755337,5247440825],
   [1987675080,2415467400,2918666640,3510294240,4207528973,5027292725,5989299725],
   [2113038240,2553686400,3069192240,3672702000,4380402646,5208914326,6176531350]]]

def costAt (a b : Fin 3) (n : Nat) : Nat := ((costs[a.val]!)[b.val]!)[n]!

theorem knot_gates :
    ∀ (a b : Fin 3) (n : Fin 7), exactCost a b (knot n.val) = costAt a b n.val := by
  decide

def costUpper (a b : Fin 3) (g : Nat) : Nat :=
  let k := (g-firstKnot)/costStep
  let r := (g-firstKnot)%costStep
  if r = 0 then costAt a b k
  else (costAt a b k*(costStep-r)+costAt a b (k+1)*r+costStep-1)/costStep

def concentratedGap (box : Fin 5 → Fin 3) (tip j : Fin 5) : Nat :=
  lower box j + (if j = tip then slack box else 0)

def concentratedCost (box : Fin 5 → Fin 3) (tip : Fin 5) : Nat :=
  (List.ofFn fun j => costUpper (box j) (box (j+1)) (concentratedGap box tip j)).sum

def freeNumerator (box : Fin 5 → Fin 3) : Nat :=
  2*piUpper*(12800+8064-13822) +
    ((List.ofFn (concentratedCost box)).foldl max 0)

abbrev BudgetGate (box : Fin 5 → Fin 3) : Prop :=
  2*piUpper < lowerSum box ∨
    ((List.ofFn fun j : Fin 5 =>
      decide (firstKnot ≤ lower box j ∧ lower box j + slack box ≤ knot 6)).all id) = true ∧
      freeNumerator box * 158731^2 * 1000 ≤ 6*1893*100000^2*heightDenominator*angleDenominator

private def boxOf (a b c d e : Fin 3) (j : Fin 5) : Fin 3 :=
  match j.val with | 0 => a | 1 => b | 2 => c | 3 => d | _ => e

private theorem boxes_00 : ∀ (c d e : Fin 3), BudgetGate (boxOf 0 0 c d e) := by decide
private theorem boxes_01 : ∀ (c d e : Fin 3), BudgetGate (boxOf 0 1 c d e) := by decide
private theorem boxes_02 : ∀ (c d e : Fin 3), BudgetGate (boxOf 0 2 c d e) := by decide
private theorem boxes_10 : ∀ (c d e : Fin 3), BudgetGate (boxOf 1 0 c d e) := by decide
private theorem boxes_11 : ∀ (c d e : Fin 3), BudgetGate (boxOf 1 1 c d e) := by decide
private theorem boxes_12 : ∀ (c d e : Fin 3), BudgetGate (boxOf 1 2 c d e) := by decide
private theorem boxes_20 : ∀ (c d e : Fin 3), BudgetGate (boxOf 2 0 c d e) := by decide
private theorem boxes_21 : ∀ (c d e : Fin 3), BudgetGate (boxOf 2 1 c d e) := by decide
private theorem boxes_22 : ∀ (c d e : Fin 3), BudgetGate (boxOf 2 2 c d e) := by decide

private theorem band_cases : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide

private theorem boxes_checked (a b c d e : Fin 3) : BudgetGate (boxOf a b c d e) := by
  rcases band_cases a with ha | ha | ha <;> rcases band_cases b with hb | hb | hb <;>
    subst a <;> subst b
  · exact boxes_00 c d e
  · exact boxes_01 c d e
  · exact boxes_02 c d e
  · exact boxes_10 c d e
  · exact boxes_11 c d e
  · exact boxes_12 c d e
  · exact boxes_20 c d e
  · exact boxes_21 c d e
  · exact boxes_22 c d e

theorem budget_gate (box : Fin 5 → Fin 3) : BudgetGate box := by
  have h : boxOf (box 0) (box 1) (box 2) (box 3) (box 4) = box := by
    funext j
    have hl : ∀ j : Fin 5, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by decide
    rcases hl j with h | h | h | h | h <;> subst j <;> rfl
  rw [←h]
  exact boxes_checked _ _ _ _ _

#print axioms width_gate
#print axioms gap_gate
#print axioms knot_gates
#print axioms budget_gate

end Erdos1084.PaperBUniform.OpenWheelManyGrid
