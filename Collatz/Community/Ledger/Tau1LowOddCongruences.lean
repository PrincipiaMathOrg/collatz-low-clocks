import Mathlib

/-!
Drop-(P)(D) tau=1 low-odd-count necessary congruences
(companion to Tau1SolvabilityIngredients, lean-b7787b17fbbf, n-a7908ea7f2).

The landed slice covers the upper arm at `o >= 2` (mod 81) and the lower
arm at `r >= 1` (mod 3) plus `r = e = 0`. This file pins the remaining
necessary congruences the note uses before its finite/DP stages:
(i) Upper arm, `o = 1`: the beta term has `v3 = r+2+q+o >= r+3`, so
    `27 ∣ 3^r * betan` and the licence equation forces
    `3^r*(alpha+1) ≡ 2^r*(2^e*737 + 1) [ZMOD 27]` (`2592 = 32*81`).
(ii) Upper arm, `o = 0`: `v3 >= r+2`, so `9 ∣ 3^r * betan` forces the
    same congruence mod 9.
(iii) Lower arm, `r = 0`, `o >= 2`: beta term `v3 = 2+q+o >= 4`, so
    `27 ∣ betan` forces `alpha+1 ≡ 2^e*(82 + 288*h) + 1 [ZMOD 27]`,
    i.e. `alpha+1 ≡ 2^e*(1 + 18*h) + 1 [ZMOD 27]` since `82 ≡ 1`,
    `288 ≡ 18 (mod 27)`; `h` survives only through `h mod 3`.
(iv) Lower arm, `r = 0`, `o = 1` (mod-9 form): `9 ∣ betan` forces
    `alpha+1 ≡ 2^e*82 + 1 [ZMOD 9]`, i.e. `alpha+1 ≡ 2^e + 1 [ZMOD 9]`
    since `82 ≡ 1`, `288 ≡ 0 (mod 9)`.

Connection: toward `noDivergentOrbit`/`noNontrivialCycle` via row-314
Q(B); these are exactly the congruences the o<2 finite table and the
lower-arm DP of n-a7908ea7f2 test. Also alpha c-independence: 2^L*(alpha-alpha0)=9*d*3^o forces
3^(o+2)|alpha-alpha0, hence mod81 (o>=2), mod243 (o>=3), mod27, mod9 forms.
This file does NOT establish the o<2 table, DP sums, the word-step
formula for alpha, pricing/(E), or either callback; divisibility
of the beta term is an explicit hypothesis.
-/

namespace Tau1LowOddCongruences

/-- Upper arm, `o = 1` form: necessary congruence mod 27. -/
theorem upper_mod27 {r e : ℕ} {alpha betan h : ℤ}
    (hbeta : (27 : ℤ) ∣ 3 ^ r * betan)
    (heq : (3 : ℤ) ^ r * (alpha + betan + 1)
      = 2 ^ r * (2 ^ e * (737 + 2592 * h) + 1)) :
    (3 : ℤ) ^ r * (alpha + 1) ≡ 2 ^ r * (2 ^ e * 737 + 1) [ZMOD 27] := by
  obtain ⟨k, hk⟩ := hbeta
  refine Int.modEq_iff_dvd.mpr ⟨k - 96 * 2 ^ r * 2 ^ e * h, ?_⟩
  linear_combination hk - heq

/-- Upper arm, `o = 0` form: necessary congruence mod 9. -/
theorem upper_mod9 {r e : ℕ} {alpha betan h : ℤ}
    (hbeta : (9 : ℤ) ∣ 3 ^ r * betan)
    (heq : (3 : ℤ) ^ r * (alpha + betan + 1)
      = 2 ^ r * (2 ^ e * (737 + 2592 * h) + 1)) :
    (3 : ℤ) ^ r * (alpha + 1) ≡ 2 ^ r * (2 ^ e * 737 + 1) [ZMOD 9] := by
  obtain ⟨k, hk⟩ := hbeta
  refine Int.modEq_iff_dvd.mpr ⟨k - 288 * 2 ^ r * 2 ^ e * h, ?_⟩
  linear_combination hk - heq

/-- Lower arm, `r = 0`, `o >= 2` form: necessary congruence mod 27,
with `h` reduced via `82 ≡ 1`, `288 ≡ 18 (mod 27)`. -/
theorem lower_r0_mod27 {e : ℕ} {alpha betan h : ℤ}
    (hbeta : (27 : ℤ) ∣ betan)
    (heq : alpha + betan + 1 = 2 ^ e * (82 + 288 * h) + 1) :
    alpha + 1 ≡ 2 ^ e * (1 + 18 * h) + 1 [ZMOD 27] := by
  obtain ⟨k, hk⟩ := hbeta
  refine Int.modEq_iff_dvd.mpr ⟨k - 3 * 2 ^ e - 10 * 2 ^ e * h, ?_⟩
  linear_combination hk - heq

/-- Lower arm, `r = 0`, `o = 1` form: necessary congruence mod 9,
`h` eliminated since `288 ≡ 0 (mod 9)` and `82 ≡ 1 (mod 9)`. -/
theorem lower_r0_mod9 {e : ℕ} {alpha betan h : ℤ}
    (hbeta : (9 : ℤ) ∣ betan)
    (heq : alpha + betan + 1 = 2 ^ e * (82 + 288 * h) + 1) :
    alpha + 1 ≡ 2 ^ e + 1 [ZMOD 9] := by
  obtain ⟨k, hk⟩ := hbeta
  refine Int.modEq_iff_dvd.mpr ⟨k - 9 * 2 ^ e - 32 * 2 ^ e * h, ?_⟩
  linear_combination hk - heq



/-- General form: `2^L * (alpha - alpha0) = 9 * d * 3^o` forces
`3^(o+2) ∣ alpha - alpha0`. -/
theorem three_pow_dvd_alpha_sub {L o : ℕ} {alpha alpha0 d : ℤ}
    (h : (2 : ℤ) ^ L * (alpha - alpha0) = 9 * d * 3 ^ o) :
    (3 : ℤ) ^ (o + 2) ∣ alpha - alpha0 := by
  have hdvd : (3 : ℤ) ^ (o + 2) ∣ (2 : ℤ) ^ L * (alpha - alpha0) := by
    rw [h]
    use d
    ring
  have hcop : IsCoprime ((3 : ℤ) ^ (o + 2)) ((2 : ℤ) ^ L) := by
    apply IsCoprime.pow
    decide
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- Upper arm, `o >= 2`: alpha is c-independent mod 81. -/
theorem alpha_modEq81 {L o : ℕ} (ho : 2 ≤ o) {alpha alpha0 d : ℤ}
    (h : (2 : ℤ) ^ L * (alpha - alpha0) = 9 * d * 3 ^ o) :
    alpha ≡ alpha0 [ZMOD 81] := by
  have hdvd := three_pow_dvd_alpha_sub h
  have h81 : (81 : ℤ) ∣ (3 : ℤ) ^ (o + 2) := by
    have : (81 : ℤ) = (3 : ℤ) ^ 4 := by norm_num
    rw [this]
    exact pow_dvd_pow 3 (by omega)
  apply Int.modEq_iff_dvd.mpr
  have hneg : alpha0 - alpha = -(alpha - alpha0) := by ring
  rw [hneg]
  exact dvd_neg.mpr (h81.trans hdvd)

/-- Upper arm, `o >= 3`: alpha is c-independent mod 243. -/
theorem alpha_modEq243 {L o : ℕ} (ho : 3 ≤ o) {alpha alpha0 d : ℤ}
    (h : (2 : ℤ) ^ L * (alpha - alpha0) = 9 * d * 3 ^ o) :
    alpha ≡ alpha0 [ZMOD 243] := by
  have hdvd := three_pow_dvd_alpha_sub h
  have h243 : (243 : ℤ) ∣ (3 : ℤ) ^ (o + 2) := by
    have : (243 : ℤ) = (3 : ℤ) ^ 5 := by norm_num
    rw [this]
    exact pow_dvd_pow 3 (by omega)
  apply Int.modEq_iff_dvd.mpr
  have hneg : alpha0 - alpha = -(alpha - alpha0) := by ring
  rw [hneg]
  exact dvd_neg.mpr (h243.trans hdvd)

/-- Lower arm, `o >= 2`: alpha is c-independent mod 27. -/
theorem alpha_modEq27 {L o : ℕ} (ho : 2 ≤ o) {alpha alpha0 d : ℤ}
    (h : (2 : ℤ) ^ L * (alpha - alpha0) = 9 * d * 3 ^ o) :
    alpha ≡ alpha0 [ZMOD 27] := by
  have hdvd := three_pow_dvd_alpha_sub h
  have h27 : (27 : ℤ) ∣ (3 : ℤ) ^ (o + 2) := by
    have : (27 : ℤ) = (3 : ℤ) ^ 3 := by norm_num
    rw [this]
    exact pow_dvd_pow 3 (by omega)
  apply Int.modEq_iff_dvd.mpr
  have hneg : alpha0 - alpha = -(alpha - alpha0) := by ring
  rw [hneg]
  exact dvd_neg.mpr (h27.trans hdvd)

/-- Lower arm, `o = 1`: alpha is c-independent mod 9. -/
theorem alpha_modEq9 {L : ℕ} {alpha alpha0 d : ℤ}
    (h : (2 : ℤ) ^ L * (alpha - alpha0) = 9 * d * 3 ^ 1) :
    alpha ≡ alpha0 [ZMOD 9] := by
  have hdvd := three_pow_dvd_alpha_sub (o := 1) h
  have h9 : (9 : ℤ) ∣ (3 : ℤ) ^ (1 + 2) := by norm_num
  apply Int.modEq_iff_dvd.mpr
  have hneg : alpha0 - alpha = -(alpha - alpha0) := by ring
  rw [hneg]
  exact dvd_neg.mpr (h9.trans hdvd)


end Tau1LowOddCongruences
