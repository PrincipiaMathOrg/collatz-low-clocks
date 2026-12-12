import Collatz.Community.Ledger.Row314ExceptionalBatchTernary

/-! # Block-extension Floor helper pays the exceptional class `w ≡ 207408273 (mod 3^19)`
(part lean-1fb1a97fef62)

This file pays one more Batch exceptional source class, `B w = 16126576134864274 + 16231265527136256 w`
with `w = 207408273 + 3^19 v`, using the `Row314ExceptionalBatchRefined` receipt format.

* The helper is `h = 377877269049762761381255986 + 2117524921331676009197469696 v`. It satisfies
  `h = Row314Floor127PromotionAudit.caller t` with `t = 4555811982177888230387 + 25529573222073640157184 v`,
  and the Foot buyer `65170 + 147456 t` lies on gate `b729_54[16] = (14031830674, 13060694016)`.
  So `h` is a Floor `LowDonors` caller with fee 1: companion five, not Raised, and `h % 9 = 1`.
* The crossed contacts are `T^30 (9 B - 1) = T^59 h` and `T^8 B = T^37 (9 h - 1)`. Both are affine in
  `v` and are checked as receipt endpoints by `decide +kernel`.
* The helper satisfies `h < 2^30 B` (ratio about 112), so the purchase is strictly cheaper at both
  `Row314BatchPointed.weight` and the joint weight `Row314MiddleFootprints.weight scale`.

The class lies outside all 135 earlier receipts (`Row314ExceptionalBatchFloor`, `Refined`, `Ternary`).
`open_steps_iff` and `joint_open_steps_iff` remove it from both residual callbacks. -/

namespace CollatzConjecture.Row314ExceptionalBatchBlock207408273
open Function
open Row314CommonRank (parent Below Guard Paid)
open Row314BatchPointed (Callback weight)
open Row314BatchCrossedShield (buyer)
open Row314CrossedFamilyPurchases (index)
open Row314ExceptionalBatchFloor (u)
open ThreeLowPairRank (Q)
open Row314ExceptionalBatchRefined (Receipt rim)
open Row314ExceptionalBatchTernary (joint)
open private Valid from Collatz.Community.Ledger.Row314ExceptionalBatchRefined
open private both from Collatz.Community.Ledger.Row314ExceptionalBatchTernary
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

/-- The block-extension receipt: source class `w = 207408273 + 3^19 v`, Floor donor `h`, clocks
`(high, lowMate, low, highMate) = (30, 59, 8, 37)`, gate `b729_54[16]` (index 4). -/
def receipt : Receipt :=
  ⟨207408273,1162261467,4555811982177888230387,25529573222073640157184,
    ⟨377877269049762761381255986,2117524921331676009197469696⟩,30,59,8,37⟩

private instance : Decidable (Valid receipt 4) := by
  unfold Valid
  infer_instance

private theorem valid : Valid receipt 4 := by decide +kernel

theorem purchase (v : ℕ) : Original54CrossedRank.Swapped weight (buyer (u (rim receipt v))) :=
  (both receipt 4 v valid).1

theorem joint_purchase (v : ℕ) : Original54CrossedRank.Swapped joint (buyer (u (rim receipt v))) :=
  (both receipt 4 v valid).2

theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (v : ℕ)
    (below : Below weight P (parent (index (u (rim receipt v))))) :
    Q P (parent (index (u (rim receipt v)))) := by
  rw [Row314CrossedFamilyPurchases.physical] at below ⊢
  exact Original54CrossedRank.buy inv (purchase v) below

def Covered (h : ℕ) : Prop := ∃ v : ℕ, h=index (u (rim receipt v))

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Guard h → Callback h → ¬Paid weight h → ¬Row314BatchSeedCriterion.Covered h →
    ¬Row314WideBatchFrontier.Covered h → ¬Row314ExceptionalBatchFloor.Covered h →
    ¬Row314ExceptionalBatchRefined.Covered h → ¬Row314ExceptionalBatchTernary.Covered h →
    ¬Covered h → Below weight P (parent h) → Q P (parent h)

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314ExceptionalBatchTernary.Remaining P ↔ Remaining P := by
  constructor
  · intro prev h guard cb unpaid seed wide first refined ternary _ below
    exact prev h guard cb unpaid seed wide first refined ternary below
  · intro rest h guard cb unpaid seed wide first refined ternary below
    by_cases hit : Covered h
    · obtain ⟨v,rfl⟩ := hit
      exact paid inv v below
    · exact rest h guard cb unpaid seed wide first refined ternary hit below

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314ExceptionalBatchTernary.open_steps_iff.trans (remaining_iff invariant)

def JointRemaining (P : ℕ → Prop) : Prop :=
  ∀ h, Row314TariffBottom.Tight Row314TwoFamilyIndependentFootprints.Shield Row314MiddleFootprints.Kept h →
    h%32768≠20871 → ¬Row314CompSixCuts.Six h → ¬Paid joint h →
    ¬Row314TwoFamilyIndependentFootprints.Checked h → ¬Row314ExceptionalBatchTernary.Covered h →
    ¬Covered h → Below joint P (parent h) → Q P (parent h)

theorem joint_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314ExceptionalBatchTernary.JointRemaining P ↔ JointRemaining P := by
  constructor
  · intro prev h tight ns six unpaid extra ternary _ below
    exact prev h tight ns six unpaid extra ternary below
  · intro rest h tight ns six unpaid extra ternary below
    by_cases hit : Covered h
    · obtain ⟨v,rfl⟩ := hit
      change Below joint P (parent (index (u (rim receipt v)))) at below
      change Q P (parent (index (u (rim receipt v))))
      rw [Row314CrossedFamilyPurchases.physical] at below ⊢
      exact Original54CrossedRank.buy inv (joint_purchase v) below
    · exact rest h tight ns six unpaid extra ternary hit below

theorem joint_open_steps_iff :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ JointRemaining ReachesOne :=
  Row314ExceptionalBatchTernary.joint_open_steps_iff.trans (joint_iff invariant)

#print axioms purchase
#print axioms open_steps_iff
#print axioms joint_open_steps_iff
end CollatzConjecture.Row314ExceptionalBatchBlock207408273
