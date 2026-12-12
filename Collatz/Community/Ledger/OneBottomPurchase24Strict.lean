import Collatz.Community.Ledger.OneBottomPurchase24

namespace CollatzConjecture.OneBottomPurchase24Strict
open Function Finset TriplingNineStackedThree EvenCoverActualParent
open OneBottomTransport (d G)
open EvenCoverParentDensity (Accepted Ready contact test)
open OneBottomPurchase24 (hit24 frontier)
open private cap_rank from Collatz.Community.Ledger.ThreeLow224RankWindow

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

-- Lift q = 26 modulo 2^17 so that the lower arm is odd for 744 steps after step 24.
private def q : ℕ := 5620986529614087197121516197849948683043596338612662994860318400113676810734558386196841176607238506850249705825775387642552344471773206015884789421772434407271748355251948834703610330126029722645177116244389811641860922445660186
def removed : ℕ := d q

private def scan (p : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n+1, x, y => p x y || scan p n (shortcutStep x) (shortcutStep y)

private theorem scan_eq_any (p : ℕ → ℕ → Bool) (n x y : ℕ) :
    scan p n x y =
      (List.range n).any (fun j => p (shortcutStep^[j] x) (shortcutStep^[j] y)) := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [scan, ih, List.range_succ_eq_map]
    simp [List.any_map, Function.comp_def, iterate_succ_apply]

private theorem trace :
    scan (fun x y => decide
      (ExactEvenGatePrice.last x < removed ∨ CommonRankParentTail.budget * x < removed ∨
       x = y ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)))
      (max 768 removed.log2+1) removed (9*removed-1) = false := by decide +kernel

private theorem test_ne (j : ℕ) (hj : j ∈ List.range (max 768 removed.log2+1)) :
    ¬(ExactEvenGatePrice.last (shortcutStep^[j] removed) < removed ∨
      CommonRankParentTail.budget * shortcutStep^[j] removed < removed ∨
      shortcutStep^[j] removed = shortcutStep^[j] (9*removed-1) ∨
      (shortcutStep^[j] removed = 1 ∧ shortcutStep^[j] (9*removed-1) = 2) ∨
      (shortcutStep^[j] removed = 2 ∧ shortcutStep^[j] (9*removed-1) = 1)) := by
  intro found
  have t := trace
  rw [scan_eq_any] at t
  apply Bool.false_ne_true
  rw [← t]
  exact List.any_eq_true.mpr ⟨j, hj, decide_eq_true found⟩

private theorem not_old : Accepted removed ≠ true := by
  intro yes
  rcases Bool.or_eq_true_iff.mp yes with ready | contacted
  · obtain ⟨j, mem, ok⟩ := List.any_eq_true.mp ready
    exact test_ne j mem (Or.inr (Or.inl (of_decide_eq_true ok).2.2.1))
  · obtain ⟨j, mem, ok⟩ := List.any_eq_true.mp contacted
    exact test_ne j mem (Or.inr (Or.inr (of_decide_eq_true ok)))

private theorem not_smaller : ScaledResidualRecursion.smaller removed = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨j, mem, ok⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp yes).1
  exact test_ne j mem (Or.inl (of_decide_eq_true ok).2)

theorem strip {B : ℕ} (bot : Bottom B) (lo : 2048 * removed ≤ B) (hi : B ≤ 2049 * removed) :
    removed ∈ SingleBottomPrice.frontier B ∧ removed ∉ frontier B := by
  have dPhase : removed % 3456 = 298 := by decide +kernel
  have qEq : removed / 3456 = q := by decide +kernel
  have oldMiss : ¬ OneBottomTransport.hit q := by decide +kernel
  have hit : hit24 q := by decide +kernel
  have fee : 81000 * G q < W B := calc
    81000 * G q < 60831 * (2048 * removed) := by decide +kernel
    _ ≤ 60831 * B := Nat.mul_le_mul_left _ lo
    _ ≤ W B := ScaledOuterWallet.floor bot
  have cap := cap_rank 1 B (by decide)
  rw [ThreeOriginalPrices.rank_bottom B bot] at cap
  change W B ≤ 2097152000 * B at cap
  have dear : 5120 * W B < W removed := by
    have cheap := Nat.mul_le_mul_left 5120
      (cap.trans (Nat.mul_le_mul_left 2097152000 hi))
    apply cheap.trans_lt
    change 5120 * (2097152000 * (2049 * removed)) < W (d q)
    rw [SingleBottomPrice.current_price]
    decide +kernel
  have phys : removed < B := by
    have pos : 0 < removed := by decide +kernel
    omega
  have top := (ScaledOuterTrajectories.compact bot).2.1
  have base : removed ∈ ScaledResidualRecursion.frontier B :=
    mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr (by omega), by omega, by omega, not_old⟩, not_smaller⟩
  have eight : removed ∈ EightGateOuterPurchase.frontier B :=
    mem_filter.mpr ⟨base, by rintro ⟨_, bad⟩; omega⟩
  have deep : removed ∈ DeepTypedPurchase.frontier B := mem_filter.mpr
    ⟨eight, by rintro ⟨_, bad⟩; unfold DeepTypedWords.gain at bad; split at bad <;> omega⟩
  have third : removed ∈ ThirdTypedPurchase.frontier B := mem_filter.mpr
    ⟨deep, by rintro ⟨_, bad⟩; unfold ThirdTypedWords.gain at bad; split at bad <;> omega⟩
  have prior : removed ∈ SingleBottomPrice.frontier B := by
    apply mem_filter.mpr
    refine ⟨third, ?_⟩
    intro h
    exact oldMiss (qEq ▸ h.2.1)
  refine ⟨prior, ?_⟩
  intro mem
  exact (mem_filter.mp mem).2 ⟨dPhase, qEq.symm ▸ hit, qEq.symm ▸ fee⟩

theorem witness :
    ∃ B, Bottom B ∧ ∃ x ∈ SingleBottomPrice.frontier B, x ∉ frontier B := by
  let B := 1152 * (2048 * removed / 1152 + 1) + 244
  have bot : Bottom B := by decide +kernel
  have mem := strip bot (by decide +kernel) (by decide +kernel)
  exact ⟨B, bot, removed, mem.1, mem.2⟩

#print axioms strip
#print axioms witness
end CollatzConjecture.OneBottomPurchase24Strict
