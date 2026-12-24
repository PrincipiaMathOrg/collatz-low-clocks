import Mathlib
import Collatz.Community.Ledger.OneHalvingTower

/-!
# The whole one-halving sector of the signed minus-five exit (S30, `u ≡ 3 mod 4`)

Setting of `PowerPairedEcho.residual`: `m + 5 = 2^(3h) u`, `N = 3^(2h) u`, here with
`N ≡ 3 mod 4`. Write `N - 3 = 2^K s` with `s` odd, so `K ≥ 2`, and put `B = 3^(K-2) s`.

* `tower_meet'`: if `B ≡ 3 mod 4`, then `m` and `m - 2` meet at clock `3h + K + 2`.
* `tower_high'`: if `B ≡ 1 mod 4`, then `m` has exactly the label of `N - 4`.
* `gap_pair`: if `B = 4z + 1`, then `m` has the label of `9z + 2` and `m - 2` that of `z`.
* `residual`: at a first failure `m` with `N ≡ 3 mod 4` the second case holds, so the
  gap-two comparison `P z ↔ P (9z + 2)` fails at `z = (B - 1)/4`, and `N - 4` is unlabelled.
  This is the counterpart of `PowerPairedEcho.residual`, which leaves `N ≡ 1 mod 16` and an
  unlabelled `2m + 5` when `N ≡ 1 mod 4`.

`OneHalvingTower` proved the depths `K ≥ 3`; this file adds `K = 2` by the same identities
and covers the six classes of `OneHalvingTower.gap_two` (all have `B ≡ 3 mod 4`, at
`K = 2, …, 7`). The checkpoints `3B - 1`, `B - 1` and the pair `(z, 9z + 2)` are those of the
one-halving short departure in `SignedFiveThreeHalving` (private there), whose public
`shortcut_gapTwo_minusFive_shortExit_smallerComparison` supplies a smaller paired source
under a ternary budget. Here they are stated at a first failure. Note n-91b2812b46.
-/

namespace CollatzConjecture.OneHalvingSector

open Function
open OneHalvingTower (exit_m exit_two merge_low merge_high three_le)

theorem tower_five (k : ℕ) {s : ℕ} (hs : 0 < s) :
    shortcutStep^[k + 2] (2 ^ (k + 2) * s - 2) = 3 * (3 ^ k * s) - 1 := by
  have hp : 0 < 2 ^ (k + 1) * s := Nat.mul_pos (by positivity) hs
  have h1 : shortcutStep (2 ^ (k + 2) * s - 2) = 2 ^ (k + 1) * s - 1 := by
    rw [show 2 ^ (k + 2) * s = 2 * (2 ^ (k + 1) * s) by ring,
      shortcutStep_of_mod_two_eq_zero (by omega)]
    omega
  rw [show k + 2 = (k + 1) + 1 by ring, iterate_succ_apply, h1,
    shortcutIterate_two_pow_mul_sub_one (k + 1) s,
    show 3 * (3 ^ k * s) = 3 ^ (k + 1) * s by ring]

theorem tower_seven (k : ℕ) {s : ℕ} (hs : 0 < s) :
    shortcutStep^[k + 2] (2 ^ (k + 2) * s - 4) = 3 ^ k * s - 1 := by
  have hp : 0 < 2 ^ k * s := Nat.mul_pos (by positivity) hs
  have h1 : shortcutStep (2 ^ (k + 2) * s - 4) = 2 * (2 ^ k * s) - 2 := by
    rw [show 2 ^ (k + 2) * s = 4 * (2 ^ k * s) by ring,
      shortcutStep_of_mod_two_eq_zero (by omega)]
    omega
  have h2 : shortcutStep (2 * (2 ^ k * s) - 2) = 2 ^ k * s - 1 := by
    rw [shortcutStep_of_mod_two_eq_zero (by omega)]
    omega
  rw [show k + 2 = k + 1 + 1 by ring, iterate_succ_apply, iterate_succ_apply, h1, h2,
    shortcutIterate_two_pow_mul_sub_one k s]

theorem tower_four (k s : ℕ) :
    shortcutStep^[k + 2] (2 ^ (k + 2) * s - 1) = 9 * (3 ^ k * s) - 1 := by
  rw [shortcutIterate_two_pow_mul_sub_one (k + 2) s,
    show 9 * (3 ^ k * s) = 3 ^ (k + 2) * s by ring]

theorem tower_meet' {m h u k s : ℕ} (hu : 0 < u) (hs : 0 < s)
    (g : m + 5 = 2 ^ (3 * h) * u) (hN : 3 ^ (2 * h) * u = 2 ^ (k + 2) * s + 3)
    (hB : (3 ^ k * s) % 4 = 3) :
    shortcutStep^[2 + (k + 2) + 3 * h] m = shortcutStep^[2 + (k + 2) + 3 * h] (m - 2) := by
  have e1 : shortcutStep^[3 * h] m = 2 ^ (k + 2) * s - 2 := by rw [exit_m hu g]; omega
  have e2 : shortcutStep^[3 * h] (m - 2) = 2 ^ (k + 2) * s - 4 := by
    rw [exit_two hu g]; omega
  simp only [iterate_add_apply, e1, e2, tower_five k hs, tower_seven k hs]
  exact merge_low hB

theorem tower_high' {P : ℕ → Prop} (f : ∀ n, P n ↔ P (shortcutStep n))
    {m h u k s : ℕ} (hu : 0 < u) (hs : 0 < s)
    (g : m + 5 = 2 ^ (3 * h) * u) (hN : 3 ^ (2 * h) * u = 2 ^ (k + 2) * s + 3)
    (hB : (3 ^ k * s) % 4 = 1) : P m ↔ P (3 ^ (2 * h) * u - 4) := by
  have e1 : shortcutStep^[3 * h] m = 2 ^ (k + 2) * s - 2 := by rw [exit_m hu g]; omega
  have q : shortcutStep^[2 + (k + 2) + 3 * h] m =
      shortcutStep^[2 + (k + 2)] (3 ^ (2 * h) * u - 4) := by
    rw [show 3 ^ (2 * h) * u - 4 = 2 ^ (k + 2) * s - 1 by omega]
    simp only [iterate_add_apply, e1, tower_five k hs, tower_four k s]
    exact merge_high hB
  exact invariantLabel_of_meet f q

theorem gap_low {z : ℕ} : shortcutStep^[2] (4 * z) = z := by
  show shortcutStep (shortcutStep (4 * z)) = z
  rw [shortcutStep_of_mod_two_eq_zero (n := 4 * z) (by omega),
    shortcutStep_of_mod_two_eq_zero (n := 4 * z / 2) (by omega)]
  omega

theorem gap_high {z : ℕ} : shortcutStep^[2] (3 * (4 * z + 1) - 1) = 9 * z + 2 := by
  show shortcutStep (shortcutStep (3 * (4 * z + 1) - 1)) = 9 * z + 2
  rw [shortcutStep_of_mod_two_eq_zero (n := 3 * (4 * z + 1) - 1) (by omega),
    shortcutStep_of_mod_two_eq_one (n := (3 * (4 * z + 1) - 1) / 2) (by omega)]
  omega

/-- **The gap-two pair of the one-halving exit.** -/
theorem gap_pair {P : ℕ → Prop} (f : ∀ n, P n ↔ P (shortcutStep n))
    {m h u k s z : ℕ} (hu : 0 < u) (hs : 0 < s)
    (g : m + 5 = 2 ^ (3 * h) * u) (hN : 3 ^ (2 * h) * u = 2 ^ (k + 2) * s + 3)
    (hz : 3 ^ k * s = 4 * z + 1) : (P m ↔ P (9 * z + 2)) ∧ (P (m - 2) ↔ P z) := by
  have e1 : shortcutStep^[3 * h] m = 2 ^ (k + 2) * s - 2 := by rw [exit_m hu g]; omega
  have e2 : shortcutStep^[3 * h] (m - 2) = 2 ^ (k + 2) * s - 4 := by
    rw [exit_two hu g]; omega
  constructor
  · apply invariantLabel_of_iterate_eq f (k := 2 + (k + 2) + 3 * h)
    simp only [iterate_add_apply, e1, tower_five k hs, hz]
    exact gap_high
  · apply invariantLabel_of_iterate_eq f (k := 2 + (k + 2) + 3 * h)
    simp only [iterate_add_apply, e2, tower_seven k hs, hz]
    rw [show 4 * z + 1 - 1 = 4 * z by omega]
    exact gap_low

/-- **The one-halving residual.** At a first failure with `N ≡ 3 mod 4`, the exit has the
form `N = 2^(k+2) s + 3` with `s` odd and `3^k s = 4z + 1`. The gap-two comparison fails at
`z`: `z` is labelled and `9z + 2` is not. Also `N - 4` is unlabelled. -/
theorem residual {P : ℕ → Prop} (f : ∀ n, P n ↔ P (shortcutStep n))
    {m h u : ℕ} (hh : 1 ≤ h) (hu : 0 < u) (g : m + 5 = 2 ^ (3 * h) * u)
    (c : (3 ^ (2 * h) * u) % 4 = 3) (missing : ¬P m)
    (early : ∀ y, 0 < y → y < m → P y) :
    ∃ k s z, s % 2 = 1 ∧ 3 ^ (2 * h) * u = 2 ^ (k + 2) * s + 3 ∧ 3 ^ k * s = 4 * z + 1 ∧
      P z ∧ ¬P (9 * z + 2) ∧ ¬P (3 ^ (2 * h) * u - 4) := by
  obtain ⟨m3, n9⟩ := three_le hh hu g
  obtain ⟨K, s, hs, hK⟩ := Nat.exists_eq_two_pow_mul_odd (n := 3 ^ (2 * h) * u - 3) (by omega)
  have hs1 : s % 2 = 1 := Nat.odd_iff.mp hs
  have K2 : 2 ≤ K := by
    by_contra hlt
    interval_cases K <;> omega
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 2 := ⟨K - 2, by omega⟩
  have hN : 3 ^ (2 * h) * u = 2 ^ (k + 2) * s + 3 := by omega
  have hB : (3 ^ k * s) % 4 = 1 ∨ (3 ^ k * s) % 4 = 3 := by
    have : (3 ^ k * s) % 2 = 1 := by
      rw [Nat.mul_mod, Nat.pow_mod]; norm_num [hs1]
    omega
  rcases hB with hB | hB
  · have hz : 3 ^ k * s = 4 * ((3 ^ k * s) / 4) + 1 := by omega
    obtain ⟨p1, p2⟩ := gap_pair f hu (by omega) g hN hz
    refine ⟨k, s, (3 ^ k * s) / 4, hs1, hN, hz, p2.mp (early _ (by omega) (by omega)),
      fun hp => missing (p1.mpr hp),
      fun hp => missing ((tower_high' f hu (by omega) g hN hB).mpr hp)⟩
  · exfalso
    apply missing
    rw [invariantLabel_of_meet f (tower_meet' hu (by omega) g hN hB)]
    exact early _ (by omega) (by omega)

#print axioms tower_five
#print axioms tower_seven
#print axioms tower_four
#print axioms tower_meet'
#print axioms tower_high'
#print axioms gap_low
#print axioms gap_high
#print axioms gap_pair
#print axioms residual

end CollatzConjecture.OneHalvingSector
