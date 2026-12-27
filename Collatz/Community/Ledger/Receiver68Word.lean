import Collatz.Community.Ledger.PhiReachBound

/-!
# 68-step receiver word certificate: congruence, slope, price (n-e2f20c00e2)

The receiver word `O^35 H^33` on the shortcut map `T = shortcutStep`
(35 odd steps, then 33 even steps; 68 steps total), from the
small-clock ordinary cash receiver search (think-f9fb5294c30c,
framework n-634aa2d732 at `ℓ = 35`, `K = 196609`; counts and
pure-block threshold from n-e2f20c00e2, recomputed in n-8859bbdc18).

Proved here, sorry-free with standard axioms only:

* `word68_affine`: on the `O^35 H^33` parity pattern,
  `2^68 * T^68 y = 3^35 * y + (3^35 - 2^35)`. The constant
  `C = 3^35 - 2^35` satisfies `C + 2^35 = 3^35`, i.e.
  `C ≡ -2^35 [MOD 3^35]`, the framework congruence
  `C ≡ -2^(t-b) [MOD 3^j]` at `t = 68`, `b = 33`, `j = 35`.
* `word68_odd_count`: `odd 68 y = 35` on the pattern.
* `price35`: the price inequality `6 * 196609 * 2^35 < 3^35` at `ℓ = 35`.
* `slope68_lo`, `slope68_hi`: `3^35 * 5899 < 2^68 < 3^35 * 5900`,
  i.e. the word slope `3^35 / 2^68` lies between `1/5900` and `1/5899`.
* The ord facts (`ord35_period` etc.) are omitted in this Core variant;
  see hand-off n-4dab2bbe08.

Not proved here (named gaps, not hidden hypotheses): the stub's
"adjustment 89-90" (no referent in n-e2f20c00e2, flagged in
n-8859bbdc18); the buyer-relative slope band `(4, 6]` (depends on the
buyer prefix slope `R₀`); survival of the pattern at an actual buyer
class and the resulting `Q(B)`/Row314 instantiation; and the
optimality/sufficiency enumeration for the receiver (no enumeration
is given in the source notes). Replayed locally in exact integer
arithmetic before formalization (word pattern, affine identity,
price, slope bounds, and modular orders all matched).
-/

namespace CollatzConjecture.Receiver68Word

open ShadowClockFArithmetic (odd odd_add)
open PhiReachBound (step_even step_odd)

/-- Odd block: `o` odd steps give `2^o * (T^o y + 1) = 3^o * (y + 1)`. -/
theorem odd_block (o : ℕ) : ∀ y : ℕ,
    (∀ i < o, (shortcutStep^[i] y) % 2 = 1) →
    2 ^ o * (shortcutStep^[o] y + 1) = 3 ^ o * (y + 1) := by
  induction o with
  | zero => intro y _; simp
  | succ o ih =>
    intro y h
    have hy : y % 2 = 1 := by simpa using h 0 (by omega)
    have h2Ty : 2 * shortcutStep y = 3 * y + 1 := by
      rw [step_odd hy]; omega
    have ih' := ih (shortcutStep y) (fun i hi => by
      have h1 := h (i + 1) (by omega)
      rwa [Function.iterate_succ_apply] at h1)
    have e1 : 2 ^ o * 2 * (shortcutStep^[o] (shortcutStep y) + 1)
        = 3 ^ o * (2 * shortcutStep y + 2) := by
      calc 2 ^ o * 2 * (shortcutStep^[o] (shortcutStep y) + 1)
          = 2 * (2 ^ o * (shortcutStep^[o] (shortcutStep y) + 1)) := by ring
        _ = 2 * (3 ^ o * (shortcutStep y + 1)) := by rw [ih']
        _ = 3 ^ o * (2 * shortcutStep y + 2) := by ring
    rw [Function.iterate_succ_apply, pow_succ, pow_succ, e1, h2Ty]
    ring

/-- Even block: `b` even steps give `2^b * T^b z = z`. -/
theorem even_block (b : ℕ) : ∀ z : ℕ,
    (∀ i < b, (shortcutStep^[i] z) % 2 = 0) →
    2 ^ b * shortcutStep^[b] z = z := by
  induction b with
  | zero => intro z _; simp
  | succ b ih =>
    intro z h
    have hz : z % 2 = 0 := by simpa using h 0 (by omega)
    have ih' := ih (shortcutStep z) (fun i hi => by
      have h1 := h (i + 1) (by omega)
      rwa [Function.iterate_succ_apply] at h1)
    calc 2 ^ (b + 1) * shortcutStep^[b + 1] z
        = 2 * (2 ^ b * shortcutStep^[b] (shortcutStep z)) := by
          rw [Function.iterate_succ_apply, pow_succ]; ring
      _ = 2 * shortcutStep z := by rw [ih']
      _ = z := by rw [step_even hz]; omega

/-- The 68-step receiver word affine identity on its parity pattern. -/
theorem word68_affine {y : ℕ}
    (ho : ∀ i < 35, (shortcutStep^[i] y) % 2 = 1)
    (he : ∀ i, 35 ≤ i → i < 68 → (shortcutStep^[i] y) % 2 = 0) :
    2 ^ 68 * shortcutStep^[68] y = 3 ^ 35 * y + (3 ^ 35 - 2 ^ 35) := by
  have hevpat : ∀ i < 33, (shortcutStep^[i] (shortcutStep^[35] y)) % 2 = 0 := by
    intro i hi
    have h := he (35 + i) (by omega) (by omega)
    rwa [show 35 + i = i + 35 by omega, Function.iterate_add_apply] at h
  have hodd := odd_block 35 y ho
  have hev := even_block 33 (shortcutStep^[35] y) hevpat
  have hle : (2 : ℕ) ^ 35 ≤ 3 ^ 35 :=
    Nat.pow_le_pow_left (show (2 : ℕ) ≤ 3 by norm_num) 35
  have key : 2 ^ 35 * shortcutStep^[35] y = 3 ^ 35 * y + (3 ^ 35 - 2 ^ 35) := by
    have e1 : 2 ^ 35 * shortcutStep^[35] y + 2 ^ 35 = 3 ^ 35 * y + 3 ^ 35 := by
      calc 2 ^ 35 * shortcutStep^[35] y + 2 ^ 35
          = 2 ^ 35 * (shortcutStep^[35] y + 1) := by ring
        _ = 3 ^ 35 * (y + 1) := hodd
        _ = 3 ^ 35 * y + 3 ^ 35 := by ring
    have e2 : 2 ^ 35 * shortcutStep^[35] y = 3 ^ 35 * y + 3 ^ 35 - 2 ^ 35 :=
      Nat.eq_sub_of_add_eq e1
    rw [e2, Nat.add_sub_assoc hle]
  calc 2 ^ 68 * shortcutStep^[68] y
      = 2 ^ 35 * (2 ^ 33 * shortcutStep^[33] (shortcutStep^[35] y)) := by
        rw [show (68 : ℕ) = 33 + 35 by norm_num, Function.iterate_add_apply, pow_add]
        ring
    _ = 2 ^ 35 * shortcutStep^[35] y := by rw [hev]
    _ = 3 ^ 35 * y + (3 ^ 35 - 2 ^ 35) := key

/-- Odd count on an all-odd pattern. -/
theorem odd_block_count (o : ℕ) : ∀ y : ℕ,
    (∀ i < o, (shortcutStep^[i] y) % 2 = 1) → odd o y = o := by
  induction o with
  | zero => intro y _; simp [odd]
  | succ o ih =>
    intro y h
    have h0 : y % 2 = 1 := by simpa using h 0 (by omega)
    rw [odd.eq_2, h0, ih (shortcutStep y) (fun i hi => by
      have h1 := h (i + 1) (by omega)
      rwa [Function.iterate_succ_apply] at h1)]
    omega

/-- Odd count on an all-even pattern. -/
theorem even_block_count (b : ℕ) : ∀ z : ℕ,
    (∀ i < b, (shortcutStep^[i] z) % 2 = 0) → odd b z = 0 := by
  induction b with
  | zero => intro z _; simp [odd]
  | succ b ih =>
    intro z h
    have h0 : z % 2 = 0 := by simpa using h 0 (by omega)
    rw [odd.eq_2, h0, ih (shortcutStep z) (fun i hi => by
      have h1 := h (i + 1) (by omega)
      rwa [Function.iterate_succ_apply] at h1)]

/-- The receiver word has 35 odd steps among its 68 steps. -/
theorem word68_odd_count {y : ℕ}
    (ho : ∀ i < 35, (shortcutStep^[i] y) % 2 = 1)
    (he : ∀ i, 35 ≤ i → i < 68 → (shortcutStep^[i] y) % 2 = 0) :
    odd 68 y = 35 := by
  have hevpat : ∀ i < 33, (shortcutStep^[i] (shortcutStep^[35] y)) % 2 = 0 := by
    intro i hi
    have h := he (35 + i) (by omega) (by omega)
    rwa [show 35 + i = i + 35 by omega, Function.iterate_add_apply] at h
  rw [show (68 : ℕ) = 35 + 33 by norm_num, odd_add,
    odd_block_count 35 y ho, even_block_count 33 _ hevpat]

/-- Price inequality at `ℓ = 35`, `K = 196609`: `6 * K * 2^35 < 3^35`. -/
theorem price35 : 6 * 196609 * 2 ^ 35 < 3 ^ 35 := by norm_num

/-- Slope lower bound: `3^35 * 5899 < 2^68`. -/
theorem slope68_lo : 3 ^ 35 * 5899 < 2 ^ 68 := by norm_num

/-- Slope upper bound: `2^68 < 3^35 * 5900`. -/
theorem slope68_hi : 2 ^ 68 < 3 ^ 35 * 5900 := by norm_num

/-- The word constant `C = 3^35 - 2^35` satisfies `C + 2^35 = 3^35`,
i.e. `C ≡ -2^35 [MOD 3^35]`. -/
theorem c68_add : (3 ^ 35 - 2 ^ 35) + 2 ^ 35 = 3 ^ 35 := by
  have h : (2 : ℕ) ^ 35 ≤ 3 ^ 35 :=
    Nat.pow_le_pow_left (show (2 : ℕ) ≤ 3 by norm_num) 35
  omega

end CollatzConjecture.Receiver68Word
