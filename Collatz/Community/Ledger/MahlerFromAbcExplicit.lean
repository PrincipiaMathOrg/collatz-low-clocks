import Mathlib
import Collatz.Community.Ledger.RidoutOfAbc

/-!
# Theorem M (mahler-abc §1): explicit Mahler bound for `(3/2)^k` from `abc_explicit`

Hypothesis: `RidoutOfAbc.AbcExplicit`, the verbatim copy of lsernau/abc-lean's
`Statements.abc_explicit` (taken as a hypothesis; nothing from abc-lean is imported).

* `mahler_of_abcExplicit`: for all `n`, `k ≥ 1` and every integer `m`,
  `(1/8) · exp (−((n+1)/(n+2)) · T_n) · 3^(−k/(n+2)) ≤ |(3/2)^k − m|`, `T_n = 2^2^(12n+89)`.
  `mahler_round_of_abcExplicit`: the same with `m = round ((3/2)^k)` (distance to nearest integer).
  Sharper than `RidoutOfAbc.ridout_of_abcExplicit'` at `e = f = k` (exponent `1/(n+2)` on `3^k`
  instead of `1/(n+1)` on `X`).
* `waring_of_abcExplicit`: for `k ≥ 64 · 2^2^113`, `3^k % 2^k + 3^k / 2^k ≤ 2^k`
  (explicit-threshold form of abc-lean's `Theorems.mahler_waring`; the note's threshold
  `57.56·T₂ + 191` is weakened to `64·T₂` for a clean statement).

Proof: the triple `{s·2^k, 3^k, |r|}` (`r = s·2^k − 3^k`, sign handled by `RidoutOfAbc.same_sign_bound`)
gives `3^k ≤ e^{T} (6 s |r|)^{1+1/(n+1)}`; raise to `(n+1)/(n+2)` and use `s ≤ (4/3)(3/2)^k`.
-/

namespace CollatzConjecture.Ledger.MahlerFromAbcExplicit

open CollatzConjecture.Ledger.RidoutOfAbc

/-- The abc triple for `3^k` vs `s·2^k`: `3^k ≤ e^{T_n} (6 s |s 2^k − 3^k|)^{1+1/(n+1)}`. -/
theorem three_pow_le_of_abcExplicit (h : AbcExplicit) (n k s : ℕ) (hs : 0 < s)
    (hne : (2 : ℝ) ^ k * s ≠ 3 ^ k) :
    (3 : ℝ) ^ k ≤ Real.exp (2 ^ 2 ^ (12 * n + 89)) *
      (6 * (s : ℝ) * |(2 : ℝ) ^ k * s - 3 ^ k|) ^ (1 + 1 / ((n : ℝ) + 1)) := by
  have hN := (natAt_iff_abcAt _ _).mpr (abcAt_of_abcExplicit h n)
  have := same_sign_bound (by positivity) (Real.exp_pos _).le hN k k s 1 hs one_pos
    (by simpa using hne)
  simp only [Nat.cast_one, one_mul, mul_one] at this
  exact (le_max_right _ _).trans this

/-- Solving `A ≤ e^T P^{1+1/(n+1)}` for `P`. -/
theorem solve_rpow (n : ℕ) {A T P : ℝ} (hA : 0 ≤ A) (hP : 0 ≤ P)
    (hle : A ≤ Real.exp T * P ^ (1 + 1 / ((n : ℝ) + 1))) :
    A ^ (((n : ℝ) + 1) / ((n : ℝ) + 2)) * Real.exp (-(((n : ℝ) + 1) / ((n : ℝ) + 2)) * T) ≤ P := by
  set α : ℝ := ((n : ℝ) + 1) / ((n : ℝ) + 2) with hα
  have hα0 : 0 ≤ α := by positivity
  have h1 : A * Real.exp (-T) ≤ P ^ (1 + 1 / ((n : ℝ) + 1)) := by
    have := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-T)).le
    calc A * Real.exp (-T) ≤ Real.exp T * P ^ (1 + 1 / ((n : ℝ) + 1)) * Real.exp (-T) := this
      _ = P ^ (1 + 1 / ((n : ℝ) + 1)) * (Real.exp T * Real.exp (-T)) := by ring
      _ = P ^ (1 + 1 / ((n : ℝ) + 1)) := by rw [← Real.exp_add]; simp
  have h2 := Real.rpow_le_rpow (mul_nonneg hA (Real.exp_pos _).le) h1 hα0
  have hexp : (1 + 1 / ((n : ℝ) + 1)) * α = 1 := by
    rw [hα]; field_simp; ring
  rw [← Real.rpow_mul hP, hexp, Real.rpow_one, Real.mul_rpow hA (Real.exp_pos _).le,
    ← Real.exp_mul] at h2
  convert h2 using 3; ring

/-- Theorem M for an arbitrary tower value `T ≥ 0`, given the abc triple bound with `e^T`. -/
theorem mahler_of_core (n k : ℕ) (hk : 1 ≤ k) {T : ℝ} (hT0 : 0 ≤ T)
    (core : ∀ s : ℕ, 0 < s → (2 : ℝ) ^ k * s ≠ 3 ^ k → (3 : ℝ) ^ k ≤ Real.exp T *
      (6 * (s : ℝ) * |(2 : ℝ) ^ k * s - 3 ^ k|) ^ (1 + 1 / ((n : ℝ) + 1))) (m : ℤ) :
    1 / 8 * Real.exp (-(((n : ℝ) + 1) / ((n : ℝ) + 2)) * T) *
        (3 : ℝ) ^ (-(k : ℝ) / ((n : ℝ) + 2)) ≤ |(3 / 2 : ℝ) ^ k - m| := by
  have hα0 : 0 ≤ ((n : ℝ) + 1) / ((n : ℝ) + 2) := by positivity
  have hE1 : Real.exp (-(((n : ℝ) + 1) / ((n : ℝ) + 2)) * T) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith
  have hE0 : 0 < Real.exp (-(((n : ℝ) + 1) / ((n : ℝ) + 2)) * T) := Real.exp_pos _
  have h3e1 : (3 : ℝ) ^ (-(k : ℝ) / ((n : ℝ) + 2)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
      apply div_nonpos_of_nonpos_of_nonneg
      · simp
      · positivity)
  have h3e0 : 0 < (3 : ℝ) ^ (-(k : ℝ) / ((n : ℝ) + 2)) := Real.rpow_pos_of_pos (by norm_num) _
  have hpow : (3 / 2 : ℝ) ≤ (3 / 2 : ℝ) ^ k := by
    calc (3 / 2 : ℝ) = (3 / 2) ^ 1 := (pow_one _).symm
      _ ≤ (3 / 2) ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hd0 : 0 ≤ |(3 / 2 : ℝ) ^ k - m| := abs_nonneg _
  rcases le_or_gt (1 / 2) |(3 / 2 : ℝ) ^ k - m| with hbig | hsmall
  · calc 1 / 8 * Real.exp (-(((n : ℝ) + 1) / ((n : ℝ) + 2)) * T) *
            (3 : ℝ) ^ (-(k : ℝ) / ((n : ℝ) + 2))
          ≤ 1 / 8 * 1 * 1 := by gcongr
      _ ≤ |(3 / 2 : ℝ) ^ k - m| := by linarith
  -- m is a positive integer close to (3/2)^k
  have hd' := abs_lt.mp hsmall
  have hm1 : (1 : ℝ) ≤ m := by linarith [hd'.1, hd'.2]
  have hm0 : 0 < m := by exact_mod_cast (lt_of_lt_of_le one_pos hm1)
  have hmle : (m : ℝ) ≤ 4 / 3 * (3 / 2 : ℝ) ^ k := by linarith [hd'.1, hd'.2]
  have hsm : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm0.le
  have hsmR : ((m.toNat : ℕ) : ℝ) = m := by exact_mod_cast hsm
  have hs : 0 < m.toNat := by omega
  have hneN : 2 ^ k * m.toNat ≠ 3 ^ k := by
    intro heq
    have h2 : 2 ∣ 3 ^ k := heq ▸ Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _
    have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
    norm_num at this
  have hne : (2 : ℝ) ^ k * (m.toNat : ℕ) ≠ 3 ^ k := by exact_mod_cast hneN
  have key := core m.toNat hs hne
  have hsol := solve_rpow n (by positivity) (by positivity) key
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have e1 : (2 : ℝ) ^ k * (m.toNat : ℕ) - 3 ^ k = 2 ^ k * ((m : ℝ) - (3 / 2 : ℝ) ^ k) := by
    rw [hsmR, div_pow]; field_simp
  have habs : |(2 : ℝ) ^ k * (m.toNat : ℕ) - 3 ^ k| = 2 ^ k * |(3 / 2 : ℝ) ^ k - m| := by
    rw [e1, abs_mul, abs_of_pos h2k, abs_sub_comm]
  rw [habs, hsmR] at hsol
  have hP : 6 * (m : ℝ) * (2 ^ k * |(3 / 2 : ℝ) ^ k - m|) ≤ 8 * 3 ^ k * |(3 / 2 : ℝ) ^ k - m| := by
    have : (m : ℝ) * 2 ^ k ≤ 4 / 3 * 3 ^ k := by
      calc (m : ℝ) * 2 ^ k ≤ 4 / 3 * (3 / 2 : ℝ) ^ k * 2 ^ k := by gcongr
        _ = 4 / 3 * 3 ^ k := by rw [div_pow]; field_simp
    nlinarith
  have h3k : ((3 : ℝ) ^ k) ^ (((n : ℝ) + 1) / ((n : ℝ) + 2)) =
      3 ^ k * (3 : ℝ) ^ (-(k : ℝ) / ((n : ℝ) + 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    congr 1; field_simp; ring
  rw [h3k] at hsol
  have h3pos : (0 : ℝ) < 3 ^ k := by positivity
  have : 3 ^ k * (1 / 8 * Real.exp (-(((n : ℝ) + 1) / ((n : ℝ) + 2)) * T) *
      (3 : ℝ) ^ (-(k : ℝ) / ((n : ℝ) + 2))) ≤ 3 ^ k * |(3 / 2 : ℝ) ^ k - m| := by
    nlinarith
  exact le_of_mul_le_mul_left this h3pos

/-- **Theorem M** (mahler-abc §1), for every integer `m`:
`|(3/2)^k − m| ≥ (1/8) e^{−((n+1)/(n+2)) T_n} 3^{−k/(n+2)}`, `T_n = 2^2^(12n+89)`, given `abc_explicit`. -/
theorem mahler_of_abcExplicit (h : AbcExplicit) (n k : ℕ) (hk : 1 ≤ k) (m : ℤ) :
    1 / 8 * Real.exp (-(((n : ℝ) + 1) / ((n : ℝ) + 2)) * 2 ^ 2 ^ (12 * n + 89)) *
        (3 : ℝ) ^ (-(k : ℝ) / ((n : ℝ) + 2)) ≤ |(3 / 2 : ℝ) ^ k - m| :=
  mahler_of_core n k hk (by positivity)
    (fun s hs hne => three_pow_le_of_abcExplicit h n k s hs hne) m

/-- Theorem M for the distance to the nearest integer `‖x‖ = |x − round x|`. -/
theorem mahler_round_of_abcExplicit (h : AbcExplicit) (n k : ℕ) (hk : 1 ≤ k) :
    1 / 8 * Real.exp (-(((n : ℝ) + 1) / ((n : ℝ) + 2)) * 2 ^ 2 ^ (12 * n + 89)) *
        (3 : ℝ) ^ (-(k : ℝ) / ((n : ℝ) + 2)) ≤ |(3 / 2 : ℝ) ^ k - round ((3 / 2 : ℝ) ^ k)| :=
  mahler_of_abcExplicit h n k hk _

/-! ## Ideal-Waring condition at `n = 2` -/

/-- `8 log 2 − 5 log 3 = log (256/243) ≥ 13/256`. -/
theorem log_256_243 : (13 : ℝ) / 256 ≤ 8 * Real.log 2 - 5 * Real.log 3 := by
  have h := Real.one_sub_inv_le_log_of_pos (x := (256 : ℝ) / 243) (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num),
    show (256 : ℝ) = 2 ^ 8 by norm_num, show (243 : ℝ) = 3 ^ 5 by norm_num,
    Real.log_pow, Real.log_pow] at h
  norm_num at h ⊢; linarith

/-- Waring from the `n = 2` abc triple bound with an arbitrary tower value `T ≥ 112`,
for `k ≥ 64 T`. -/
theorem waring_of_core (k : ℕ) {T : ℝ} (hT : 112 ≤ T) (hkT : 64 * T ≤ k)
    (core : ∀ s : ℕ, 0 < s → (2 : ℝ) ^ k * s ≠ 3 ^ k → (3 : ℝ) ^ k ≤ Real.exp T *
      (6 * (s : ℝ) * |(2 : ℝ) ^ k * s - 3 ^ k|) ^ (1 + 1 / (((2 : ℕ) : ℝ) + 1))) :
    3 ^ k % 2 ^ k + 3 ^ k / 2 ^ k ≤ 2 ^ k := by
  have hk : 1 ≤ k := by
    have : (1 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  by_contra hfail
  rw [not_le] at hfail
  set q := 3 ^ k / 2 ^ k with hq
  set ρ := 3 ^ k % 2 ^ k with hρ
  have hdm : 2 ^ k * q + ρ = 3 ^ k := Nat.div_add_mod _ _
  have hρlt : ρ < 2 ^ k := Nat.mod_lt _ (by positivity)
  have hM := mahler_of_core 2 k hk (by linarith) core ((q : ℤ) + 1)
  -- real facts
  have hdmR : (2 : ℝ) ^ k * q + ρ = 3 ^ k := by exact_mod_cast hdm
  have hρltR : (ρ : ℝ) < 2 ^ k := by exact_mod_cast hρlt
  have hfailR : (2 : ℝ) ^ k < ρ + q := by exact_mod_cast hfail
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hρ0 : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
  -- |(3/2)^k − (q+1)| = ((q+1) 2^k − 3^k)/2^k < q/2^k ≤ (3/4)^k
  have e1 : (3 / 2 : ℝ) ^ k - (((q : ℤ) + 1 : ℤ) : ℝ) = -((2 ^ k - ρ) / 2 ^ k) := by
    rw [div_pow]; push_cast; field_simp; linarith
  have hd : |(3 / 2 : ℝ) ^ k - (((q : ℤ) + 1 : ℤ) : ℝ)| < (3 / 4 : ℝ) ^ k := by
    rw [e1, abs_neg, abs_of_pos (div_pos (by linarith) h2k), div_lt_iff₀ h2k]
    have : (2 : ℝ) ^ k * q ≤ 3 ^ k := by linarith
    have h34 : (3 / 4 : ℝ) ^ k * 2 ^ k * 2 ^ k = 3 ^ k := by
      rw [div_pow, show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]; field_simp
    nlinarith
  have hlt := lt_of_le_of_lt hM hd
  -- take logs
  have hA : 0 < 1 / 8 * Real.exp (-((((2 : ℕ) : ℝ) + 1) / (((2 : ℕ) : ℝ) + 2)) * T) *
      (3 : ℝ) ^ (-(k : ℝ) / (((2 : ℕ) : ℝ) + 2)) := by positivity
  have hlog := Real.log_lt_log hA hlt
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_rpow (by norm_num), Real.log_pow,
    Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
    show (4 : ℝ) = 2 ^ 2 by norm_num, show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow,
    Real.log_pow, Real.log_one] at hlog
  have l256 := log_256_243
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num); linarith
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  push_cast at hlog
  -- hlog : -3 log2 - (3/4) T + (-k/4) log 3 < k (log 3 - 2 log 2)
  have key : (k : ℝ) * (8 * Real.log 2 - 5 * Real.log 3) < 12 * Real.log 2 + 3 * T := by
    have e : (-(k : ℝ) / (2 + 2)) * Real.log 3 = -(k : ℝ) * Real.log 3 / 4 := by ring
    have e' : -((2 + 1 : ℝ) / (2 + 2)) * T = -(3 / 4) * T := by ring
    rw [e, e'] at hlog
    nlinarith
  nlinarith

/-- **Ideal-Waring condition (mahler-abc §2)** given `abc_explicit`: for every
`k ≥ 64 · 2^2^113`, `3^k mod 2^k + ⌊3^k / 2^k⌋ ≤ 2^k`. Explicit form of abc-lean's
`Theorems.mahler_waring` (`∀ᶠ k in atTop`). -/
theorem waring_of_abcExplicit (h : AbcExplicit) (k : ℕ) (hk : 64 * 2 ^ 2 ^ 113 ≤ k) :
    3 ^ k % 2 ^ k + 3 ^ k / 2 ^ k ≤ 2 ^ k := by
  have hkR : (64 : ℝ) * 2 ^ 2 ^ 113 ≤ k := by
    have := (Nat.cast_le (α := ℝ)).mpr hk
    rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at this
  have hT : (112 : ℝ) ≤ 2 ^ 2 ^ (12 * 2 + 89) := by
    calc (112 : ℝ) ≤ 2 ^ 7 := by norm_num
      _ ≤ 2 ^ 2 ^ (12 * 2 + 89) := pow_le_pow_right₀ (by norm_num) (by norm_num)
  exact waring_of_core k hT (by simpa using hkR)
    (fun s hs hne => three_pow_le_of_abcExplicit h 2 k s hs hne)

end CollatzConjecture.Ledger.MahlerFromAbcExplicit
