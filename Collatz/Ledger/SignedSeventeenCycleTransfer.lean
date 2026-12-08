import Collatz.Ledger.NegativeCycleMerger
import Collatz.Ledger.SignedFiveAdaptive

/-! A shorter minus-five lift reaches the exit of a minus-seventeen lift. -/

namespace CollatzConjecture

open Function

/-- This switch meets the old path before its first odd step whenever the
old exit is divisible by eight. -/
theorem shortcut_signedSeventeen_cycleTransfer_checkpoints (k : ℕ) :
    shortcutStep^[3] (64 + 72 * k) = 8 + 9 * k ∧
      shortcutStep^[4] (13 + 16 * k) = 8 + 9 * k := by
  refine ⟨?_, ?_⟩
  · rw [show 64 + 72 * k = 64 + 2 ^ 3 * (9 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[3] 64 = 8 by decide,
      show shortcutSlope 3 64 = 1 by decide]
    ring
  · rw [show 13 + 16 * k = 13 + 2 ^ 4 * k by norm_num,
      shortcutIterate_add_pow, show shortcutStep^[4] 13 = 8 by decide,
      show shortcutSlope 4 13 = 9 by decide]

/-- The minus-five history supplies a smaller positive unit independently
of the parity pattern after the old signed replay. -/
theorem signedSeventeen_minusFiveCheckpoint {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    ∃ x t, 0 < x ∧ Odd x ∧ ¬ 3 ∣ x ∧ x < 2 ^ (11 * n) * m - 17 ∧
      shortcutStep^[t] x = 2 * (3 ^ (7 * n - 2) * m) - 5 := by
  let j := (7 * n - 3) / 2
  let r := 7 * n - 2 - 2 * j
  let B := 3 ^ r
  let M := 2 ^ (3 * j) * m
  let V := 3 ^ (7 * n - 2) * m
  let x := 2 ^ (3 * j) * (2 * B * m) - 5
  have hj : 0 < j := by dsimp [j]; omega
  have hr : 1 ≤ r ∧ r ≤ 2 := by dsimp [r, j]; omega
  have hgrade : 2 * j + r = 7 * n - 2 := by dsimp [r, j]; omega
  have hclock : 3 * j + 5 ≤ 11 * n := by dsimp [j]; omega
  have hBlo : 3 ≤ B := by
    change (3 : ℕ) ^ 1 ≤ 3 ^ r
    exact Nat.pow_le_pow_right (by decide) hr.1
  have hBhi : B ≤ 9 := by
    change (3 : ℕ) ^ r ≤ 3 ^ 2
    exact Nat.pow_le_pow_right (by decide) hr.2
  have hBform : B = 3 * 3 ^ (r - 1) := by
    calc
      B = 3 ^ ((r - 1) + 1) := by dsimp [B]; rw [show (r - 1) + 1 = r by omega]
      _ = _ := by rw [pow_succ]; ring
  have hM : 0 < M := by dsimp [M]; positivity
  have hXprod : 2 ^ (3 * j) * (2 * B * m) = 2 * (B * M) := by dsimp [M]; ring
  have hXshape : x = 2 * (B * M) - 5 := by dsimp [x]; rw [hXprod]
  have hXlo : 3 * M ≤ B * M := Nat.mul_le_mul_right M hBlo
  have hXhi : B * M ≤ 9 * M := Nat.mul_le_mul_right M hBhi
  have hx : 0 < x := by rw [hXshape]; omega
  have hxodd : Odd x := by rw [hXshape, Nat.odd_iff]; omega
  have hxunit : ¬ 3 ∣ x := by
    have hform : x + 5 = 2 * (B * M) := by rw [hXshape]; omega
    rw [hBform, show 2 * ((3 * 3 ^ (r - 1)) * M) = 3 * (2 * (3 ^ (r - 1) * M)) by ring] at hform
    rintro ⟨q, hq⟩
    omega
  have hOldSize : 32 * M ≤ 2 ^ (11 * n) * m := by
    calc
      _ = 2 ^ (3 * j + 5) * m := by dsimp [M]; rw [pow_add]; norm_num; ring
      _ ≤ _ := Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by decide) hclock)
  have hsize : x < 2 ^ (11 * n) * m - 17 := by rw [hXshape]; omega
  have hpSide : 3 ^ (2 * j) * (2 * B * m) = 2 * V := by
    change 3 ^ (2 * j) * (2 * 3 ^ r * m) = 2 * (3 ^ (7 * n - 2) * m)
    calc
      _ = 2 * (3 ^ (2 * j + r) * m) := by rw [pow_add]; ring
      _ = _ := by rw [hgrade]
  have hs := shortcut_signedFive_periods_of_positive hj (by positivity : 0 < 2 * B * m)
  refine ⟨x, 3 * j, hx, hxodd, hxunit, hsize, ?_⟩
  change shortcutStep^[3 * j] (2 ^ (3 * j) * (2 * B * m) - 5) = _
  rw [hs, hpSide]

/-- Every positive minus-seventeen replay with exit numerator one modulo
eight has an explicitly smaller odd unit with a common actual endpoint. -/
theorem signedSeventeen_cycleTransfer_smallerUnitMerger {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hgate : (3 ^ (7 * n) * m) % 8 = 1) :
    ∃ x t, 0 < x ∧ Odd x ∧ ¬ 3 ∣ x ∧ x < 2 ^ (11 * n) * m - 17 ∧
      shortcutStep^[11 * n + 3] (2 ^ (11 * n) * m - 17) = shortcutStep^[t] x := by
  let V := 3 ^ (7 * n - 2) * m
  let k := V / 8 - 1
  have hN : 3 ^ (7 * n) * m = 9 * V := by
    change 3 ^ (7 * n) * m = 9 * (3 ^ (7 * n - 2) * m)
    calc
      _ = 3 ^ ((7 * n - 2) + 2) * m := by rw [show (7 * n - 2) + 2 = 7 * n by omega]
      _ = _ := by rw [pow_add]; norm_num; ring
  have hVmod : V % 8 = 1 := by rw [hN] at hgate; omega
  have hVlarge : 1 < V := by
    have hp : (3 : ℕ) ^ 1 ≤ 3 ^ (7 * n - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul := Nat.mul_le_mul_right m hp
    dsimp [V]; omega
  have hV : V = 9 + 8 * k := by dsimp [k]; omega
  have hOldStart : 3 ^ (7 * n) * m - 17 = 64 + 72 * k := by rw [hN, hV]; omega
  have hSideStart : 2 * V - 5 = 13 + 16 * k := by rw [hV]; omega
  obtain ⟨x, t, hx, hxodd, hxunit, hsize, hSidePrefix⟩ := signedSeventeen_minusFiveCheckpoint hn hm
  change shortcutStep^[t] x = 2 * V - 5 at hSidePrefix
  have hOldPrefix : shortcutStep^[11 * n] (2 ^ (11 * n) * m - 17) = 64 + 72 * k := by
    rw [← hOldStart, pow_mul, pow_mul, show (2 : ℕ) ^ 11 = 2048 by decide,
      show (3 : ℕ) ^ 7 = 2187 by decide]
    exact shortcutIterate_minusSeventeenBlocks n m hm
  obtain ⟨hl, hu⟩ := shortcut_signedSeventeen_cycleTransfer_checkpoints k
  refine ⟨x, 4 + t, hx, hxodd, hxunit, hsize, ?_⟩
  rw [Nat.add_comm (11 * n) 3, iterate_add_apply, hOldPrefix, hl,
    iterate_add_apply, hSidePrefix, hSideStart, hu]

/-- This entire signed-replay exit class is impossible for the least
positive unit with an unbounded orbit. -/
theorem signedSeventeen_cycleTransfer_excluded_of_leastUnboundedUnit {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hun : HasUnboundedOrbit (2 ^ (11 * n) * m - 17))
    (hmin : ∀ x, 0 < x → x < 2 ^ (11 * n) * m - 17 → ¬ 3 ∣ x → HasBoundedOrbit x) :
    (3 ^ (7 * n) * m) % 8 ≠ 1 := by
  intro hgate
  obtain ⟨x, _, hx, _, hunit, hlt, hcontact⟩ :=
    signedSeventeen_cycleTransfer_smallerUnitMerger hn hm hgate
  exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).1 hun
    ((hasBoundedOrbit_iff_of_commonShortcutEndpoint hcontact).2 (hmin x hx hlt hunit))

#print axioms shortcut_signedSeventeen_cycleTransfer_checkpoints
#print axioms signedSeventeen_minusFiveCheckpoint
#print axioms signedSeventeen_cycleTransfer_smallerUnitMerger
#print axioms signedSeventeen_cycleTransfer_excluded_of_leastUnboundedUnit

end CollatzConjecture
