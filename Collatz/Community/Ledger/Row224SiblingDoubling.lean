import Collatz.Community.Ledger.Row224CoarseFamilies
import Collatz.Community.Ledger.Row224NewWholeClassIntegration
import Collatz.Community.Ledger.Row224OffsetCoverage21A

/-! Doubling row-224 cofactor progressions at the original Three rank.
The height-21 sibling is discharged on its entire infinite tail. -/

namespace CollatzConjecture.Row224SiblingDoubling
open Function TriplingNineStackedThree Row224OffsetWalks Row224OffsetCoverTree
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

open private row20 from Collatz.Community.Ledger.Row224OffsetCoverage21A
private def forms21_19009264390 : Array (GateForm) := #[
  ⟨-43,26,2541865828329,8796093022208,140872315175372⟩, ⟨-50,31,617673396283947,1125899906842624,34882883471258788⟩, ⟨-22,11,177147,4194304,-37097372⟩, ⟨-43,27,7625597484987,8796093022208,405024759481700⟩,
  ⟨-14,8,6561,16384,-999572⟩, ⟨-22,11,177147,4194304,651364⟩, ⟨-32,19,1162261467,4294967296,20534915812⟩, ⟨-35,22,31381059609,34359738368,240910114316⟩,
  ⟨-49,29,68630377364883,562949953421312,-2441673536032636⟩, ⟨-21,12,531441,2097152,-46280404⟩]

private def forms21_1900926439 (index : ℕ) : GateForm :=
  match index / 48 with
  | 0 => forms21_19009264390[index % 48]?.getD default
  | _ => default

private def recipes21_19009264390 : Array (Recipe) := #[
  ⟨false,[],[0,1,2]⟩, ⟨false,[],[0,3,4]⟩, ⟨false,[],[5,6]⟩, ⟨false,[],[5,7,8,9]⟩]

private def recipes21_1900926439 (index : ℕ) : Recipe :=
  match index / 48 with
  | 0 => recipes21_19009264390[index % 48]?.getD default
  | _ => default

private def tree21_1900926439_1 : Tree := .three .leaf .leaf .leaf
private def tree21_1900926439_2 : Tree := .two .leaf .leaf
private def tree21_1900926439_3 : Tree := .two tree21_1900926439_2 tree21_1900926439_2
private def tree21_1900926439_4 : Tree := .two tree21_1900926439_3 tree21_1900926439_2
private def tree21_1900926439_5 : Tree := .two tree21_1900926439_1 tree21_1900926439_4
private def tree21_1900926439_6 : Tree := .three tree21_1900926439_3 .leaf tree21_1900926439_3
private def tree21_1900926439_7 : Tree := .three .leaf tree21_1900926439_6 .leaf
private def tree21_1900926439_8 : Tree := .three tree21_1900926439_1 tree21_1900926439_1 tree21_1900926439_1
private def tree21_1900926439_9 : Tree := .two tree21_1900926439_8 tree21_1900926439_8
private def tree21_1900926439_10 : Tree := .two tree21_1900926439_9 tree21_1900926439_9
private def tree21_1900926439_11 : Tree := .two tree21_1900926439_1 tree21_1900926439_1
private def tree21_1900926439_12 : Tree := .two tree21_1900926439_11 tree21_1900926439_11
private def tree21_1900926439_13 : Tree := .three .leaf tree21_1900926439_12 tree21_1900926439_12
private def tree21_1900926439_14 : Tree := .three tree21_1900926439_7 tree21_1900926439_10 tree21_1900926439_13
private def tree21_1900926439_15 : Tree := .three tree21_1900926439_3 tree21_1900926439_3 .leaf
private def tree21_1900926439_16 : Tree := .three tree21_1900926439_15 .leaf tree21_1900926439_12
private def tree21_1900926439_17 : Tree := .three tree21_1900926439_16 .leaf .leaf
private def tree21_1900926439_18 : Tree := .three .leaf .leaf tree21_1900926439_12
private def tree21_1900926439_19 : Tree := .three .leaf tree21_1900926439_18 .leaf
private def tree21_1900926439_20 : Tree := .three tree21_1900926439_14 tree21_1900926439_17 tree21_1900926439_19
private def tree21_1900926439_21 : Tree := .two tree21_1900926439_20 .leaf
private def tree21_1900926439_22 : Tree := .two tree21_1900926439_2 .leaf
private def tree21_1900926439_23 : Tree := .two .leaf tree21_1900926439_2
private def tree21_1900926439_24 : Tree := .two tree21_1900926439_22 tree21_1900926439_23
private def tree21_1900926439_25 : Tree := .two tree21_1900926439_21 tree21_1900926439_24
private def tree21_1900926439_26 : Tree := .two tree21_1900926439_2 tree21_1900926439_25
private def tree21_1900926439_27 : Tree := .three .leaf tree21_1900926439_1 tree21_1900926439_1
private def tree21_1900926439_28 : Tree := .two tree21_1900926439_27 .leaf
private def tree21_1900926439_29 : Tree := .two tree21_1900926439_28 tree21_1900926439_2
private def tree21_1900926439_30 : Tree := .two .leaf tree21_1900926439_29
private def tree21_1900926439_31 : Tree := .two tree21_1900926439_2 tree21_1900926439_28
private def tree21_1900926439_32 : Tree := .three tree21_1900926439_1 tree21_1900926439_1 .leaf
private def tree21_1900926439_33 : Tree := .two tree21_1900926439_32 .leaf
private def tree21_1900926439_34 : Tree := .two .leaf tree21_1900926439_32
private def tree21_1900926439_35 : Tree := .two tree21_1900926439_33 tree21_1900926439_34
private def tree21_1900926439_36 : Tree := .two tree21_1900926439_31 tree21_1900926439_35
private def tree21_1900926439_37 : Tree := .two tree21_1900926439_30 tree21_1900926439_36
private def tree21_1900926439_38 : Tree := .three tree21_1900926439_37 .leaf .leaf
private def tree21_1900926439_39 : Tree := .three .leaf .leaf tree21_1900926439_38
private def tree21_1900926439_40 : Tree := .two tree21_1900926439_39 .leaf
private def tree21_1900926439_41 : Tree := .two tree21_1900926439_26 tree21_1900926439_40
private def tree21_1900926439_42 : Tree := .two tree21_1900926439_5 tree21_1900926439_41
private def tree21_1900926439_43 : Tree := .three tree21_1900926439_1 tree21_1900926439_42 .leaf
private def whole21_1900926439 : Row :=
  ⟨1900926439, 31104, true, [1816,1175234,36506,56235,110657,359178,1012219,848958,1501999,522439,1828518,740117,1393156,413596,1719677,1229897,1882936,1668660,199320,3138000,90459,3029139,4498479,3410080,4879420,1940740,30673,248353,466033],
    row20.fresh ++ [(7,5,112,0),(7,5,304,0),(7,5,706,1),(7,5,880,0),(7,5,1168,0),(7,5,1456,0),(7,5,1840,0),(7,5,2032,0),(7,5,2224,0),(7,5,2320,0),(7,5,2704,0),(7,5,2896,0),(7,5,3298,2),(7,5,3760,0),(7,5,3946,1),(7,5,4048,0),(7,5,4162,1),(7,5,4432,0),(7,5,4594,3),(7,5,4624,0),(7,5,4816,0),(7,5,4912,0),(7,5,5488,0),(7,5,6064,0),(7,5,6352,0),(7,5,6640,0),(7,5,7024,0),(7,5,7216,0),(7,5,7402,1),(7,5,7408,0),(7,5,7504,0),(7,5,7888,0),(7,5,8050,3),(7,5,8080,0),(7,5,8656,0),(7,5,8944,0),(7,5,9232,0),(7,5,9616,0),(7,5,9808,0),(7,5,10000,0),(7,5,10096,0),(7,5,10480,0),(7,5,10672,0),(7,5,11074,1),(7,5,11536,0),(7,5,11824,0),(7,5,12208,0),(7,5,12400,0),(7,5,12592,0),(7,5,12688,0),(7,5,13264,0),(7,5,13666,2),(7,5,13840,0),(7,5,14128,0),(7,5,14314,1),(7,5,14416,0),(7,5,14800,0),(7,5,14962,3),(7,5,14992,0),(7,5,15184,0),(7,5,15280,0),(7,5,15664,0),(7,5,15856,0),(7,5,16432,0),(7,5,16720,0),(7,5,17008,0),(7,5,17122,2),(7,5,17392,0),(7,5,17584,0),(7,5,17770,1),(7,5,17776,0),(7,5,17872,0),(7,5,18256,0),(7,5,18448,0),(7,5,19312,0),(7,5,19600,0),(7,5,19984,0),(7,5,20176,0),(7,5,20368,0),(7,5,20464,0),(7,5,21040,0),(7,5,21442,1),(7,5,21616,0),(7,5,21904,0),(7,5,22192,0),(7,5,22576,0),(7,5,22768,0),(7,5,22960,0),(7,5,23056,0),(7,5,23440,0),(7,5,23632,0),(7,5,24034,2),(7,5,24208,0),(7,5,24496,0),(7,5,24682,1),(7,5,24784,0),(7,5,24898,1),(7,5,25168,0),(7,5,25330,3),(7,5,25360,0),(7,5,25552,0),(7,5,25648,0),(7,5,26032,0),(7,5,26224,0),(7,5,27088,0),(7,5,27376,0),(7,5,27490,2),(7,5,27760,0),(7,5,27952,0),(7,5,28144,0),(7,5,28240,0),(7,5,28786,3),(7,5,28816,0),(7,5,29392,0),(7,5,29680,0),(7,5,29968,0),(7,5,30352,0),(7,5,30544,0),(7,5,30736,0),(7,5,30832,0)].map (decode forms21_1900926439 recipes21_1900926439 21 30 1900926439)⟩

private theorem whole21_1900926439_checked : whole21_1900926439.check 21 30 = true :=
  check_of_tree 21 30 whole21_1900926439 tree21_1900926439_43 (by decide +kernel)

private theorem callback21_1900926439 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k n : ℕ) (height : 56+72*k = 2^21*n) (cofactor : n % 9663676416 = 1900926439)
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) := by
  apply whole21_1900926439.sound hp 21 30 whole21_1900926439_checked k n height _ below
  simpa [Row.paid, whole21_1900926439] using cofactor

/-- A physical callback throughout one odd cofactor progression, at the original rank. -/
def Family (j modulus residue : ℕ) : Prop :=
  ∀ {P : ℕ → Prop}, (∀ x, P x ↔ P (shortcutStep x)) →
    ∀ k n : ℕ, 56 + 72*k = 2^j*n → n % modulus = residue →
      TriplingAgreementBelowWith rank P (244 + 288*k) →
      (P (244 + 288*k) ↔ P (9*(244 + 288*k)-1))

theorem double19_of_sibling (sibling : Family 19 75497472 36418357) :
    Family 19 18874368 17543989 := by
  intro P hp k n height cofactor below
  have odd : n % 2 = 1 := by omega
  have cases : n % 37748736 = 17543989 ∨ n % 75497472 = 36418357 ∨
      n % 75497472 = 74167093 := by omega
  rcases cases with prior | fresh | prior
  · exact Row224CoarseFamilies.callback19_17543989 hp k n height odd prior below
  · exact sibling hp k n height fresh below
  · exact Row224CoarseFamilies.callback19 hp k n 75497472 74167093 height odd
      (dvd_refl _) prior (by decide +kernel) below

theorem double21_of_sibling (sibling : Family 21 9663676416 1900926439) :
    Family 21 1207959552 692966887 := by
  intro P hp k n height cofactor below
  have odd : n % 2 = 1 := by omega
  have cases : n % 2415919104 = 692966887 ∨ n % 9663676416 = 1900926439 ∨
      n % 9663676416 = 4316845543 ∨ n % 9663676416 = 6732764647 ∨
      n % 9663676416 = 9148683751 := by omega
  rcases cases with prior | fresh | prior | prior | prior
  · exact Row224CoarseFamilies.callback21_692966887 hp k n height odd prior below
  · exact sibling hp k n height fresh below
  all_goals
    apply Row224CoarseFamilies.callback21 hp k n 9663676416 _ height odd (dvd_refl _) prior
        (by decide +kernel) below

theorem sibling21 : Family 21 9663676416 1900926439 :=
  fun hp k n height residue below => callback21_1900926439 hp k n height residue below

theorem doubled21 : Family 21 1207959552 692966887 :=
  double21_of_sibling sibling21

abbrev Selected21 := Row224NewWholeClassIntegration.Selected 21 1207959552 [692966887]

def Remaining (extra : List ℕ) (b : ℕ) : Prop :=
  Row224NewWholeClassIntegration.Remaining extra b ∧ ¬Selected21 b

instance (extra : List ℕ) (b : ℕ) : Decidable (Remaining extra b) := by
  unfold Remaining
  infer_instance

def remainingRoots21 : List ℕ :=
  Row224NewWholeClassIntegration.remainingRoots21.filter (fun r => r % 1207959552 != 692966887)

theorem counts21 :
    (Row224NewWholeClassIntegration.remainingRoots21.length, remainingRoots21.length) = (56, 55) := by
  decide +kernel

theorem strict21 : Row224NewWholeClassIntegration.Remaining [] 9095202975512526868 ∧
    Selected21 9095202975512526868 ∧ 1084232685031 % 9663676416 = 1900926439 ∧
    9095202975512526868 = 20 + 2^23 * 1084232685031 := by decide +kernel

theorem collatz_of_remaining (extra : List ℕ)
    (cb : ∀ b, Remaining extra b → TriplingAgreementBelowWith rank ReachesOne b →
      (ReachesOne b ↔ ReachesOne (9*b-1))) :
    ∀ n > 0, ∃ m : ℕ, collatzStep^[m] n = 1 := by
  apply Row224NewWholeClassIntegration.collatz_of_remaining extra
  intro b prior below
  by_cases hit : Selected21 b
  · obtain ⟨row, fac, _, root⟩ := hit
    have form := Nat.mod_add_div b 288
    rw [row] at form
    have height := Nat.mod_add_div (56+72*(b/288)) (2^21)
    rw [fac, Nat.zero_add] at height
    have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) :=
      (reachesOne_iff_shortcut x).trans
        ((shortcutReachesOne_step_iff x).symm.trans (reachesOne_iff_shortcut (shortcutStep x)).symm)
    have pay := doubled21 hp (b/288) _ height.symm (List.mem_singleton.mp root)
    rw [form] at pay
    exact pay below
  · exact cb b ⟨prior, hit⟩ below

#print axioms doubled21
#print axioms collatz_of_remaining
#print axioms strict21
#print axioms counts21

end CollatzConjecture.Row224SiblingDoubling
