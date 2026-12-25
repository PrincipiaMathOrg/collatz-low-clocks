import Collatz.Community.Ledger.Row314CommonRank

/-!
# Every `h ≡ 7 (mod 8)` satisfies the row-314 guard

`Row314CommonRank.Guard = Row314SeedContraction.Live314`, which excludes three cases:
`2^6 ∣ 46 + 162h`, `2^7 ∣ 56 + 216h`, and a seed representation
`3·parent h = 278 + 4^(g+11)·w`. For `h = 7 + 8t`:
* `46 + 162h ≡ 28 + 16t (mod 64)` is never `0`;
* `56 + 216h ≡ 32 + 64t (mod 128)` is never `0`;
* `3·parent h − 278 = 6016 + 6912t` has 2-adic valuation exactly `7`, while `4^(g+11)` is
  divisible by `2^22`, so no seed representation exists.

Hence `guard_seven : h % 8 = 7 → Guard h`.
-/

namespace CollatzConjecture.Row314GuardSevenMod8

open Row314CommonRank (Guard parent)

theorem not_first {h : ℕ} (h7 : h % 8 = 7) : ¬ 2 ^ 6 ∣ 46 + 162 * h := by
  rw [show (2 : ℕ) ^ 6 = 64 by norm_num]; omega

theorem not_second {h : ℕ} (h7 : h % 8 = 7) : ¬ 2 ^ 7 ∣ 56 + 216 * h := by
  rw [show (2 : ℕ) ^ 7 = 128 by norm_num]; omega

theorem not_seed {h g w : ℕ} (h7 : h % 8 = 7) : 3 * parent h ≠ 278 + 4 ^ (g + 11) * w := by
  intro eq
  obtain ⟨m, hm⟩ : (4 : ℕ) ^ 4 ∣ 4 ^ (g + 11) := pow_dvd_pow 4 (by omega)
  norm_num at hm
  rw [hm, Nat.mul_assoc] at eq
  unfold parent at eq
  omega

theorem guard_seven {h : ℕ} (h7 : h % 8 = 7) : Guard h := by
  intro bad
  rcases bad with own | comp | ⟨g, w, eq, _⟩
  · exact not_first h7 own
  · exact not_second h7 comp
  · exact not_seed h7 eq

end CollatzConjecture.Row314GuardSevenMod8
