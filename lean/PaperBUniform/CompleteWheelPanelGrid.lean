import Init.Data.List.Nat.Range
import Init.Data.Int.Pow

/-! Integer certificate for the complete wheel's southern panels.
Cosine and solid-angle theorems are supplied by the geometric consumer.
The calculation here uses only the Lean kernel and needs no Mathlib. -/
namespace Erdos1084.PaperBUniform.CompleteWheelGrid

set_option maxRecDepth 4096

def widths : List Nat := [
  754534, 752880, 751219, 749551, 747876, 746194, 744504, 742807, 741103, 739391, 737672, 735945,
  734210, 732468, 730717, 728959, 727193, 725419, 723636, 721846, 720047, 718240, 716424, 714600,
  712768, 710926, 709076, 707217, 705349, 703472, 701586, 699690, 697785, 695871, 693948, 692014,
  690071, 688119, 686156, 684183, 682200, 680207, 678203, 676189, 674165, 672130, 670083, 668026,
  665958, 663879, 661788, 659686, 657572, 655447, 653309, 651160, 648999, 646825, 644639, 642440,
  640228, 638003, 635766, 633515, 631251, 628973, 626681, 624375, 622056, 619722, 617373, 615010,
  612632, 610238, 607830, 605406, 602966, 600510, 598038, 595549, 593044, 590522, 587983, 585426,
  582852, 580259, 577649, 575019, 572371, 569704, 567018, 564312, 561585, 558839, 556071, 553283,
  550473, 547641, 544787, 541910, 539011, 536088, 533141, 530170, 527174, 524153, 521106, 518033,
  514934, 511807, 508652, 505469, 502257, 499016, 495744, 492442, 489107, 485741, 482342, 478909,
  475442, 471939, 468400, 464824, 461210, 457557, 453864, 450131, 446355, 442536, 438672, 434763,
  430807, 426803, 422748, 418643, 414484, 410271, 406002, 401674, 397286, 392836, 388321, 383740,
  379089, 374365, 369567, 364691, 359733, 354691, 349560, 344337, 339016, 333594, 328065, 322423,
  316663, 310777, 304759, 298599, 292290, 285821, 279180, 272355, 265333, 258095, 250624, 242898,
  234892, 226575, 217913, 208861, 199366, 189362, 178763, 167456, 155286, 142030, 127350, 110681,
  90934, 65377, 16301, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem widths_length : widths.length = 192 := by decide

def width (i : Fin 192) : Nat :=
  widths[i.val]'(by rw [widths_length]; exact i.isLt)

def cosineDenominator : Int := 87178291200 * 1000000^14

/-- Cosine Taylor polynomial through degree 14, at m/1000000, after
multiplying by the common denominator. -/
def cosineNumerator (m : Int) : Int :=
  cosineDenominator - 43589145600*m^2*1000000^12
    + 3632428800*m^4*1000000^10 - 121080960*m^6*1000000^8
    + 2162160*m^8*1000000^6 - 24024*m^10*1000000^4
    + 182*m^12*1000000^2 - m^14

/-- The right endpoint is i/512. A zero width claims no covered interval.
For a positive width the squared cap gate is cleared of denominators. -/
abbrev WidthGate (i w : Nat) : Prop :=
  w ≤ 800000 ∧ (w = 0 ∨
    0 ≤ cosineNumerator w ∧
      (63*1024+100*(i:Int))^2*cosineDenominator^2 ≤
        30000*(512^2-(i:Int)^2)*(cosineNumerator w)^2)

private theorem widths_checked :
    (widths.zipIdx.all (fun p => decide (WidthGate (p.2+1) p.1))) = true := by
  decide

theorem width_gate (i : Fin 192) : WidthGate (i.val+1) (width i) := by
  have h : i.val < widths.zipIdx.length := by simp [widths_length]
  have hm : widths.zipIdx[i.val] ∈ widths.zipIdx := List.getElem_mem h
  have H := List.all_eq_true.mp widths_checked _ hm
  have He : widths.zipIdx[i.val] = (width i,i.val) := by simp [width]
  rw [He] at H
  exact of_decide_eq_true H

def oneGaps : List Nat := [123095942,123095942,123095942,123095942,135934768]
def manyGaps : List Nat := [111797974,111797974,112831524,145945532,145945532]

def panelWeight (i : Nat) : Nat := if i = 0 then 1023 else 1024

def gapSurplus (gaps : List Nat) (m : Nat) : Nat :=
  (gaps.map fun gap => gap - 200*m).sum

def surplusNumerator (gaps : List Nat) : Nat :=
  (widths.zipIdx.map fun p => panelWeight p.2 * gapSurplus gaps p.1).sum

def freeNumerator (gaps : List Nat) : Nat :=
  2*314159266*(524288+2-192*1024) + surplusNumerator gaps

def freeDenominator : Nat := 524288 * 100000000

theorem one_exposure_budget :
    freeNumerator oneGaps * 158731^2 * 1000 ≤ 6 * 1887 * 100000^2 * freeDenominator := by
  decide

theorem many_exposure_budget :
    freeNumerator manyGaps * 158731^2 * 1000 ≤ 6 * 1898 * 100000^2 * freeDenominator := by
  decide

#print axioms width_gate
#print axioms one_exposure_budget
#print axioms many_exposure_budget

end Erdos1084.PaperBUniform.CompleteWheelGrid
