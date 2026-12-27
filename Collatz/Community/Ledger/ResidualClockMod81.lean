import Collatz.Ledger.OddMergerObstruction

/-!
# No partner hit `≡ 8 (mod 81)` before clock 11 on the residual thirds `t ≢ 1 (mod 3)`

For `B = 82 + 576·t` with `t % 3 ≠ 1`: `T^k B % 81 ≠ 8` for every `k < 11` (`no_early_hit`).

`reduce`: for `k ≤ 10`, `T^k(r + 2^10·81·q) ≡ T^k r (mod 81)` (the first `k` steps are affine in
`q` with slope `3^{o}·2^{10−k}·81`). Since `576·144 = 2^10·81`, the statement depends only on
`t mod 144`, and `finite_check` decides the 96 residues `s < 144`, `s % 3 ≠ 1`.
-/

namespace CollatzConjecture.ResidualClockMod81

open CollatzConjecture

theorem reduce (r q k : ℕ) (hk : k ≤ 10) :
    shortcutStep^[k] (r + 2 ^ 10 * (81 * q)) % 81 = shortcutStep^[k] r % 81 := by
  have hp : 2 ^ 10 = 2 ^ k * 2 ^ (10 - k) := by rw [← pow_add, Nat.add_sub_cancel' hk]
  rw [hp, mul_assoc, shortcutIterate_add_pow,
    show shortcutSlope k r * (2 ^ (10 - k) * (81 * q)) =
      81 * (shortcutSlope k r * 2 ^ (10 - k) * q) by ring,
    Nat.add_mul_mod_self_left]

set_option maxRecDepth 100000 in
theorem finite_check :
    ∀ s < 144, s % 3 ≠ 1 → ∀ k < 11, shortcutStep^[k] (82 + 576 * s) % 81 ≠ 8 := by
  decide

theorem no_early_hit (t : ℕ) (ht : t % 3 ≠ 1) (k : ℕ) (hk : k < 11) :
    shortcutStep^[k] (82 + 576 * t) % 81 ≠ 8 := by
  have e : 82 + 576 * t = 82 + 576 * (t % 144) + 2 ^ 10 * (81 * (t / 144)) := by
    norm_num
    omega
  rw [e, reduce _ _ k (by omega)]
  exact finite_check (t % 144) (Nat.mod_lt _ (by norm_num)) (by omega) k hk

end CollatzConjecture.ResidualClockMod81
