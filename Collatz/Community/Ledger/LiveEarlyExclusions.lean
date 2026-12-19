import Collatz.Community.Ledger.LiveMinDescent

/-!
# Early parity exclusions from `Live` (Q(B) on S)

`T = shortcutStep`, `Live x sz` as in `LiveMinDescent` (`x ≤ T^j x` for `j ≤ sz`).
Each class below drops strictly under its start within 8 or 10 steps, so it is not `Live`
once the window reaches that length (`not_live_*`, any `sz ≥ 8` resp. `≥ 10`).

* `k ≡ 0 mod 4` class: `T^8 (39 + 2304 m) = 38 + 2187 m`.
* absent `k mod 16` classes, `n = 39 + 576 r + 9216 m`:
  - `r = 4`  (`2343`): `T^8  = 2225 + 8748 m`,
  - `r = 6`  (`3495`): `T^10 = 2489 + 6561 m`,
  - `r = 7`  (`4071`): `T^10 = 2899 + 6561 m`,
  - `r = 8`  (`4647`): `T^8  = 4412 + 8748 m`,
  - `r = 12` (`6951`): `T^8  = 6599 + 8748 m`.
All formulas hold for every `m ≥ 0`.
-/

namespace CollatzConjecture.LiveEarlyExclusions

open LiveMinDescent

private theorem reach {t a q b n : ℕ} (hb : shortcutStep^[t] a = b)
    (hs : shortcutSlope t a * q = n) (k : ℕ) :
    shortcutStep^[t] (a + 2 ^ t * (q * k)) = b + n * k := by
  rw [shortcutIterate_add_pow, hb, ← hs, mul_assoc]

theorem iter_k0 (m : ℕ) : shortcutStep^[8] (39 + 2304 * m) = 38 + 2187 * m := by
  have := reach (t := 8) (a := 39) (q := 9) (b := 38) (n := 2187) (by decide) (by decide) m
  rw [show 39 + 2304 * m = 39 + 2 ^ 8 * (9 * m) by ring, this]

theorem iter_r4 (m : ℕ) : shortcutStep^[8] (2343 + 9216 * m) = 2225 + 8748 * m := by
  have := reach (t := 8) (a := 2343) (q := 36) (b := 2225) (n := 8748) (by decide) (by decide) m
  rw [show 2343 + 9216 * m = 2343 + 2 ^ 8 * (36 * m) by ring, this]

theorem iter_r6 (m : ℕ) : shortcutStep^[10] (3495 + 9216 * m) = 2489 + 6561 * m := by
  have := reach (t := 10) (a := 3495) (q := 9) (b := 2489) (n := 6561) (by decide) (by decide) m
  rw [show 3495 + 9216 * m = 3495 + 2 ^ 10 * (9 * m) by ring, this]

theorem iter_r7 (m : ℕ) : shortcutStep^[10] (4071 + 9216 * m) = 2899 + 6561 * m := by
  have := reach (t := 10) (a := 4071) (q := 9) (b := 2899) (n := 6561) (by decide) (by decide) m
  rw [show 4071 + 9216 * m = 4071 + 2 ^ 10 * (9 * m) by ring, this]

theorem iter_r8 (m : ℕ) : shortcutStep^[8] (4647 + 9216 * m) = 4412 + 8748 * m := by
  have := reach (t := 8) (a := 4647) (q := 36) (b := 4412) (n := 8748) (by decide) (by decide) m
  rw [show 4647 + 9216 * m = 4647 + 2 ^ 8 * (36 * m) by ring, this]

theorem iter_r12 (m : ℕ) : shortcutStep^[8] (6951 + 9216 * m) = 6599 + 8748 * m := by
  have := reach (t := 8) (a := 6951) (q := 36) (b := 6599) (n := 8748) (by decide) (by decide) m
  rw [show 6951 + 9216 * m = 6951 + 2 ^ 8 * (36 * m) by ring, this]

theorem not_live_k0 (m sz : ℕ) (hsz : 8 ≤ sz) : ¬ Live (39 + 2304 * m) sz := by
  intro h
  have := h 8 hsz
  rw [iter_k0] at this
  omega

theorem not_live_r4 (m sz : ℕ) (hsz : 8 ≤ sz) : ¬ Live (2343 + 9216 * m) sz := by
  intro h
  have := h 8 hsz
  rw [iter_r4] at this
  omega

theorem not_live_r6 (m sz : ℕ) (hsz : 10 ≤ sz) : ¬ Live (3495 + 9216 * m) sz := by
  intro h
  have := h 10 hsz
  rw [iter_r6] at this
  omega

theorem not_live_r7 (m sz : ℕ) (hsz : 10 ≤ sz) : ¬ Live (4071 + 9216 * m) sz := by
  intro h
  have := h 10 hsz
  rw [iter_r7] at this
  omega

theorem not_live_r8 (m sz : ℕ) (hsz : 8 ≤ sz) : ¬ Live (4647 + 9216 * m) sz := by
  intro h
  have := h 8 hsz
  rw [iter_r8] at this
  omega

theorem not_live_r12 (m sz : ℕ) (hsz : 8 ≤ sz) : ¬ Live (6951 + 9216 * m) sz := by
  intro h
  have := h 8 hsz
  rw [iter_r12] at this
  omega

end CollatzConjecture.LiveEarlyExclusions
