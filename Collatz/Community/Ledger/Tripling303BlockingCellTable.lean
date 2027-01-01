import Mathlib
import Collatz.Ledger.GapTwoDyadicAdaptive
import Collatz.Ledger.MixedResiduesMore

/-!
# Row 303, class of u* = -13/9: no synchronized affine merger for depths 4..40

For 4 ≤ n ≤ 40 let u be the row of `tbl` at n: 0 < u < 9·2^n, 2^n ∣ 9u + 13,
u % 9 = 1. Put v = (27u - 1)/8. On the progression u + 9·2^n k the iterates
T^i (i ≤ n - 3) of u and T^j (j ≤ n - 3) of v are affine in k.
* `rows`: kernel-checked table: for all i, j ≤ n - 3 the two affine forms differ
  (constant or slope), and their slopes are at least 9·2^n.
* `no_affine_meeting`: for no i, j ≤ n - 3 does T^i (u + 9·2^n k) =
  T^j ((27 (u + 9·2^n k) - 1)/8) hold for all k.
This is the finite version (n ≤ 40) only; nothing is claimed for larger n.
-/
namespace CollatzConjecture.Tripling303BlockingCellTable
open Function

def tbl : List (ℕ × ℕ) :=
  [(4, 91), (5, 91), (6, 91), (7, 667), (8, 1819), (9, 1819), (10, 1819), (11, 1819),
   (12, 1819), (13, 1819), (14, 1819), (15, 149275), (16, 444187), (17, 1034011),
   (18, 2213659), (19, 2213659), (20, 2213659), (21, 11650843), (22, 11650843),
   (23, 49399579), (24, 124897051), (25, 275891995), (26, 275891995), (27, 879871771),
   (28, 2087831323), (29, 2087831323), (30, 6919669531), (31, 6919669531),
   (32, 26247022363), (33, 64901728027), (34, 64901728027), (35, 64901728027),
   (36, 374139373339), (37, 992614663963), (38, 2229565245211), (39, 4703466407707),
   (40, 9651268732699)]

/-- The checked facts for one depth n and its residue u. -/
abbrev GoodRow (n u : ℕ) : Prop :=
  3 ≤ n ∧ 0 < u ∧ u < 9 * 2 ^ n ∧ (9 * u + 13) % 2 ^ n = 0 ∧ u % 9 = 1 ∧
    (∀ i, i ≤ n - 3 → 2 ^ i ≤ shortcutSlope i u ∧
      2 ^ (i + 3) ≤ 27 * shortcutSlope i ((27 * u - 1) / 8)) ∧
    ∀ i, i ≤ n - 3 → ∀ j, j ≤ n - 3 →
      ¬ (shortcutStep^[i] u = shortcutStep^[j] ((27 * u - 1) / 8) ∧
        shortcutSlope i u * (9 * 2 ^ (n - i)) =
          shortcutSlope j ((27 * u - 1) / 8) * (243 * 2 ^ (n - 3 - j)))

set_option maxRecDepth 1000000 in
theorem rows : ∀ p ∈ tbl, GoodRow p.1 p.2 := by decide +kernel

theorem affine_u (n u i k : ℕ) (hi : i ≤ n) :
    shortcutStep^[i] (u + 9 * 2 ^ n * k) =
      shortcutStep^[i] u + shortcutSlope i u * (9 * 2 ^ (n - i) * k) := by
  have e : 9 * 2 ^ n * k = 2 ^ i * (9 * 2 ^ (n - i) * k) := by
    have p : (2 : ℕ) ^ n = 2 ^ i * 2 ^ (n - i) := by
      rw [← pow_add, Nat.add_sub_cancel' hi]
    rw [p]; ring
  rw [e, shortcutIterate_add_pow]

theorem shift_v (n u k : ℕ) (hn : 3 ≤ n) (hu : 0 < u) :
    (27 * (u + 9 * 2 ^ n * k) - 1) / 8 = (27 * u - 1) / 8 + 243 * 2 ^ (n - 3) * k := by
  have p : (2 : ℕ) ^ n = 8 * 2 ^ (n - 3) := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add, Nat.add_sub_cancel' hn]
  rw [p]
  have q : 27 * (u + 9 * (8 * 2 ^ (n - 3)) * k) = 27 * u + 8 * (243 * (2 ^ (n - 3) * k)) := by
    ring
  have r : 243 * 2 ^ (n - 3) * k = 243 * (2 ^ (n - 3) * k) := by ring
  rw [q, r]
  generalize 2 ^ (n - 3) * k = c
  omega

theorem affine_v (n u j k : ℕ) (hn : 3 ≤ n) (hu : 0 < u) (hj : j ≤ n - 3) :
    shortcutStep^[j] ((27 * (u + 9 * 2 ^ n * k) - 1) / 8) =
      shortcutStep^[j] ((27 * u - 1) / 8) +
        shortcutSlope j ((27 * u - 1) / 8) * (243 * 2 ^ (n - 3 - j) * k) := by
  have e : 243 * 2 ^ (n - 3) * k = 2 ^ j * (243 * 2 ^ (n - 3 - j) * k) := by
    have p : (2 : ℕ) ^ (n - 3) = 2 ^ j * 2 ^ (n - 3 - j) := by
      rw [← pow_add, Nat.add_sub_cancel' hj]
    rw [p]; ring
  rw [shift_v n u k hn hu, e, shortcutIterate_add_pow]

/-- For 4 ≤ n ≤ 40: no pair of clocks i, j ≤ n - 3 merges the two arms on the
whole progression. -/
theorem no_affine_meeting (n u : ℕ) (mem : (n, u) ∈ tbl) (i j : ℕ)
    (hi : i ≤ n - 3) (hj : j ≤ n - 3) :
    ¬ ∀ k, shortcutStep^[i] (u + 9 * 2 ^ n * k) =
      shortcutStep^[j] ((27 * (u + 9 * 2 ^ n * k) - 1) / 8) := by
  obtain ⟨hn, hu, -, -, -, -, hall⟩ := rows (n, u) mem
  intro h
  have h0 := h 0
  have h1 := h 1
  rw [affine_u n u i 0 (by omega), affine_v n u j 0 hn hu hj] at h0
  rw [affine_u n u i 1 (by omega), affine_v n u j 1 hn hu hj] at h1
  simp only [mul_zero, add_zero, mul_one] at h0 h1
  rw [h0] at h1
  exact hall i hi j hj ⟨h0, Nat.add_left_cancel h1⟩

end CollatzConjecture.Tripling303BlockingCellTable
