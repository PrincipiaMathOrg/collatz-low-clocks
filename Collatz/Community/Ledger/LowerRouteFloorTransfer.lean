import Collatz.Community.Ledger.OriginalInverseCandidateIntervals
import Collatz.Community.Ledger.TriplingResistantTwoBlockNative

/-! # Floor transfer for paid lower routes with `forwardCheck = false` (n-459339084c §1)

If a positive parent `B` has a paid short ancestor (`TriplingShortAncestorResidual.search B (B.log2+1) B = true`)
and no short forward payment (`ResistantTwoBlockNative.forwardCheck B B = false`), then taking the last
affordable point `y` along the arriving orbit produces a start `y` in `(B / (2 * 196609), B / 196609]`
hitting `B` at clock `0 < j ≤ B.log2 + 1` whose shortcut orbit never drops below `y` through step
`j + (B.log2 + 1)`.
-/

namespace CollatzConjecture.LowerRouteFloorTransfer

open Function
open TowerJumpIsCollatz (ss_even ss_odd)
open TriplingShortAncestorResidual (search_iff)
open ResistantTwoBlockNative (forwardCheck_true)

private theorem step_le_double (x : ℕ) : shortcutStep x ≤ 2 * x := by
  by_cases even : x % 2 = 0
  · rw [ss_even _ even]
    omega
  · rw [ss_odd _ (by omega)]
    omega

private theorem iterate_positive {x : ℕ} (hx : 0 < x) (i : ℕ) : 0 < shortcutStep^[i] x := by
  have sl : 0 < shortcutSlope i x := by rw [shortcutSlope_eq_three_pow]; positivity
  have bound := shortcutSlope_mul_le_shortcutIterate i x
  have pos := Nat.lt_of_lt_of_le (Nat.mul_pos sl hx) bound
  by_contra! zero
  rw [Nat.eq_zero_of_le_zero zero, Nat.mul_zero] at pos
  exact Nat.not_lt_zero _ pos

theorem floor_transfer {B : ℕ} (large : 0 < B)
    (paid : TriplingShortAncestorResidual.search B (B.log2+1) B = true)
    (noFwd : ResistantTwoBlockNative.forwardCheck B B = false) :
    ∃ y j, 0 < j ∧ j ≤ B.log2+1 ∧ 196609*y ≤ B ∧ B < 2*196609*y ∧ shortcutStep^[j] y = B ∧
      ∀ i ≤ j + (B.log2+1), y ≤ shortcutStep^[i] y := by
  rw [search_iff] at paid
  obtain ⟨x, k, _, fee, k_le, arrives⟩ := paid
  let available (i : ℕ) := 196609 * shortcutStep^[i] x ≤ B
  let t := Nat.findGreatest available k
  let y := shortcutStep^[t] x
  let j := k - t
  have t_le : t ≤ k := Nat.findGreatest_le k
  have last : available t := Nat.findGreatest_spec (Nat.zero_le k) (show available 0 from fee)
  have bound {i : ℕ} (before : t < i) (small : i ≤ k) : ¬available i :=
    (Nat.findGreatest_eq_iff.mp (rfl : Nat.findGreatest available k = t)).2.2 before small
  have terminal : ¬available k := by
    dsimp [available]
    rw [arrives]
    omega
  have earlier : t < k := by
    by_contra! eq
    have eq' : t = k := t_le.antisymm eq
    exact terminal (eq' ▸ last)
  have yp : 196609 * y ≤ B := last
  have next : B < 196609 * shortcutStep y := by
    have fail := bound (Nat.lt_succ_self t) (by omega : t + 1 ≤ k)
    change ¬(196609 * shortcutStep^[t + 1] x ≤ B) at fail
    rw [iterate_succ_apply'] at fail
    exact Nat.lt_of_not_ge fail
  have double : B < 2 * 196609 * y := by
    have h := Nat.mul_le_mul_left 196609 (step_le_double y)
    omega
  have add (i : ℕ) : shortcutStep^[i] y = shortcutStep^[i + t] x := by
    dsimp [y]
    rw [iterate_add_apply]
  have arr : shortcutStep^[j] y = B := by
    simpa only [add, Nat.sub_add_cancel t_le, j] using arrives
  refine ⟨y, j, by dsimp [j]; omega, by dsimp [j]; omega, yp, double, arr, ?_⟩
  intro i hi
  by_cases hij : i ≤ j
  · by_cases zero : i = 0
    · subst zero
      exact le_rfl
    · have fail := bound (show t < i + t by omega) (show i + t ≤ k by dsimp [j] at hij; omega)
      change ¬(196609 * shortcutStep^[i + t] x ≤ B) at fail
      rw [← add] at fail
      omega
  · have hshift : shortcutStep^[i] y = shortcutStep^[i - j] B := by
      calc shortcutStep^[i] y
          = shortcutStep^[(i - j) + j] y := by rw [Nat.sub_add_cancel (by omega : j ≤ i)]
        _ = shortcutStep^[i - j] (shortcutStep^[j] y) := iterate_add_apply _ _ _ _
        _ = shortcutStep^[i - j] B := by rw [arr]
    have hpos : 0 < shortcutStep^[i - j] B := iterate_positive large (i - j)
    have hnot : ¬(196609 * shortcutStep^[i - j] B ≤ B) := by
      intro hle
      have htrue : ResistantTwoBlockNative.forwardCheck B B = true :=
        (forwardCheck_true B B).mpr ⟨i - j, by omega, hpos, hle⟩
      rw [noFwd] at htrue
      contradiction
    rw [hshift]
    omega

#print axioms floor_transfer

end CollatzConjecture.LowerRouteFloorTransfer
