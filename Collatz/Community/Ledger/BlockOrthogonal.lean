import Mathlib
import Collatz.Community.Ledger.BlockWindow

/-!
# Blocks are centred and pairwise orthogonal on complete windows

* `oddCount_mod`: `oddCount ℓ (z + 2^ℓ w) = oddCount ℓ z` (the parity word of length `ℓ` depends
  only on `z mod 2^ℓ`).
* `block_periodic`: `oddCount b (T^a (z + 2^(a+b) w)) = oddCount b (T^a z)`.
* `lin_binom`: `∑_{i ≤ m} C(m,i) (2i - m) = 0`; `window_lin` (`y` odd):
  `∑_{t ∈ [u, u+2^ℓ)} (2 J_ℓ(x + y t) - ℓ) = 0`.
* `block_lin`: `∑_{t < 2^ℓ 2^c} g(t mod 2^ℓ) · (2 J_c(T^ℓ(x + y t)) - c) = 0` for every `g`.
* `cross` (`a + b ≤ ℓ`): `∑_{t < 2^ℓ 2^c} W_b(T^a(x+yt)) · W_c(T^ℓ(x+yt)) = 0`, where
  `W_b(z) = 2 oddCount b z - b`.

With `BlockWindow.block_window` this is the exact second-moment structure of the block
statistics `W_j` of n-a9bd8a5d1a on complete windows of starts: mean `0`, mean square `64`,
distinct blocks orthogonal. It is the "uniform residues" baseline against which the brief's
signed-cancellation item must measure the visited residues.
-/

namespace CollatzConjecture.BlockOrthogonal


open Finset CollatzConjecture.SignedPrefixGate

theorem oddCount_mod : ∀ ℓ z w : ℕ, oddCount ℓ (z + 2 ^ ℓ * w) = oddCount ℓ z
  | 0, z, w => by simp [oddCount]
  | ℓ + 1, z, w => by
    rw [oddCount, oddCount, show z + 2 ^ (ℓ + 1) * w = z + 2 * (2 ^ ℓ * w) by ring]
    have hp : Even (z + 2 * (2 ^ ℓ * w)) ↔ Even z := by rw [Nat.even_add]; simp
    simp only [hp]
    rcases Nat.mod_two_eq_zero_or_one z with hz | hz
    · have h1 : shortcutStep (z + 2 * (2 ^ ℓ * w)) = shortcutStep z + 2 ^ ℓ * w := by
        generalize 2 ^ ℓ * w = B
        rw [TenHalvingMerger.step_of_even (by omega), TenHalvingMerger.step_of_even hz]; omega
      rw [h1, oddCount_mod ℓ]
    · have h1 : shortcutStep (z + 2 * (2 ^ ℓ * w)) = shortcutStep z + 2 ^ ℓ * (3 * w) := by
        rw [show 2 ^ ℓ * (3 * w) = 3 * (2 ^ ℓ * w) by ring]
        generalize 2 ^ ℓ * w = B
        rw [TenHalvingMerger.step_of_odd (by omega), TenHalvingMerger.step_of_odd hz]; omega
      rw [h1, oddCount_mod ℓ]

theorem block_periodic (a b z w : ℕ) :
    oddCount b (shortcutStep^[a] (z + 2 ^ (a + b) * w)) = oddCount b (shortcutStep^[a] z) := by
  rw [show z + 2 ^ (a + b) * w = z + 2 ^ a * (2 ^ b * w) by ring, TerrasRounds.shift,
    show 3 ^ oddCount a z * (2 ^ b * w) = 2 ^ b * (3 ^ oddCount a z * w) by ring, oddCount_mod]

theorem lin_binom (m : ℕ) : ∑ i ∈ range (m + 1), (m.choose i : ℤ) * (2 * i - m) = 0 := by
  have h0 := Nat.sum_range_choose m
  have h2 := Nat.sum_range_mul_choose m
  have h2' : 2 * ∑ i ∈ range (m + 1), i * m.choose i = m * 2 ^ m := by
    rw [h2]
    rcases m with _ | k
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; ring
  have Z0 : ∑ i ∈ range (m + 1), (m.choose i : ℤ) = 2 ^ m := by exact_mod_cast h0
  have Z2 : 2 * ∑ i ∈ range (m + 1), (i : ℤ) * m.choose i = m * 2 ^ m := by exact_mod_cast h2'
  have e : ∑ i ∈ range (m + 1), (m.choose i : ℤ) * (2 * i - m) =
      2 * ∑ i ∈ range (m + 1), (i : ℤ) * m.choose i - m * ∑ i ∈ range (m + 1), (m.choose i : ℤ) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [e, Z2, Z0]
  ring

theorem window_lin (ℓ x y u : ℕ) (hy : y % 2 = 1) :
    ∑ t ∈ Ico u (u + 2 ^ ℓ), ((2 : ℤ) * oddCount ℓ (x + y * t) - ℓ) = 0 := by
  rw [← sum_fiberwise_of_maps_to (g := fun t => oddCount ℓ (x + y * t)) (t := range (ℓ + 1))
    (by intro t _; exact mem_range.mpr (Nat.lt_succ_of_le (oddCount_le ℓ _)))
    (fun t => ((2 : ℤ) * oddCount ℓ (x + y * t) - ℓ))]
  rw [← lin_binom ℓ]
  refine sum_congr rfl fun a _ => ?_
  have hc : ∀ t ∈ (Ico u (u + 2 ^ ℓ)).filter (fun t => oddCount ℓ (x + y * t) = a),
      ((2 : ℤ) * oddCount ℓ (x + y * t) - ℓ) = ((2 : ℤ) * a - ℓ) :=
    fun t ht => by rw [(mem_filter.mp ht).2]
  rw [sum_congr rfl hc, sum_const, AffineOddCount.exact_count_window ℓ x y u a hy, nsmul_eq_mul]

theorem block_lin (ℓ c x y : ℕ) (hy : y % 2 = 1) (g : ℕ → ℤ) :
    ∑ t ∈ range (2 ^ ℓ * 2 ^ c),
      g (t % 2 ^ ℓ) * ((2 : ℤ) * oddCount c (shortcutStep^[ℓ] (x + y * t)) - c) = 0 := by
  rw [BlockWindow.sum_resid]
  refine sum_eq_zero fun s hs => ?_
  have hs' : s < 2 ^ ℓ := mem_range.mp hs
  have hm : ∀ m, (s + 2 ^ ℓ * m) % 2 ^ ℓ = s := fun m => by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs']
  have e : ∀ m, shortcutStep^[ℓ] (x + y * (s + 2 ^ ℓ * m)) =
      shortcutStep^[ℓ] (x + y * s) + 3 ^ oddCount ℓ (x + y * s) * y * m := fun m => by
    rw [show x + y * (s + 2 ^ ℓ * m) = (x + y * s) + 2 ^ ℓ * (y * m) by ring,
      TerrasRounds.shift]
    ring
  simp only [hm, e]
  rw [← mul_sum]
  have hY : (3 ^ oddCount ℓ (x + y * s) * y) % 2 = 1 := by
    rw [Nat.mul_mod, Nat.pow_mod]; simp [hy]
  have := window_lin c (shortcutStep^[ℓ] (x + y * s)) (3 ^ oddCount ℓ (x + y * s) * y) 0 hY
  rw [zero_add, ← range_eq_Ico] at this
  rw [this, mul_zero]

theorem cross (a b ℓ c x y : ℕ) (hab : a + b ≤ ℓ) (hy : y % 2 = 1) :
    ∑ t ∈ range (2 ^ ℓ * 2 ^ c),
      ((2 : ℤ) * oddCount b (shortcutStep^[a] (x + y * t)) - b) *
        ((2 : ℤ) * oddCount c (shortcutStep^[ℓ] (x + y * t)) - c) = 0 := by
  have hp : ∀ t, oddCount b (shortcutStep^[a] (x + y * t)) =
      oddCount b (shortcutStep^[a] (x + y * (t % 2 ^ ℓ))) := fun t => by
    have ht : x + y * t = (x + y * (t % 2 ^ ℓ)) +
        2 ^ (a + b) * (2 ^ (ℓ - (a + b)) * y * (t / 2 ^ ℓ)) := by
      have h1 : 2 ^ ℓ = 2 ^ (a + b) * 2 ^ (ℓ - (a + b)) := by
        rw [← pow_add, Nat.add_sub_cancel' hab]
      have h2 := Nat.mod_add_div t (2 ^ ℓ)
      calc x + y * t = x + y * (t % 2 ^ ℓ + 2 ^ ℓ * (t / 2 ^ ℓ)) := by rw [h2]
        _ = _ := by rw [h1]; ring
    rw [ht, block_periodic]
  have hq : ∀ t ∈ range (2 ^ ℓ * 2 ^ c),
      ((2 : ℤ) * oddCount b (shortcutStep^[a] (x + y * t)) - b) *
        ((2 : ℤ) * oddCount c (shortcutStep^[ℓ] (x + y * t)) - c) =
      (fun s => (2 : ℤ) * oddCount b (shortcutStep^[a] (x + y * s)) - b) (t % 2 ^ ℓ) *
        ((2 : ℤ) * oddCount c (shortcutStep^[ℓ] (x + y * t)) - c) := fun t _ => by
    dsimp only
    rw [← hp t]
  rw [sum_congr rfl hq]
  exact block_lin ℓ c x y hy (fun s => (2 : ℤ) * oddCount b (shortcutStep^[a] (x + y * s)) - b)

end CollatzConjecture.BlockOrthogonal
