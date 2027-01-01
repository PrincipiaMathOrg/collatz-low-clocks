import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorization.Basic

/-!
Stage 4 for jackrichardson's flat Gauss spectrum / parity grouping
note n-d9a7c371d9 (part lean-f926bf62ffe3). Stages 1-3
(`FlatGaussParityCore`, `FlatGaussEncoding`,
`FlatGaussAutocorrMean`, local PASS, poller-wired, not landed at
writing) proved the flat-spectrum value, parity grouping, the
encoding `g(r) = exp (2*pi*i * 2^r / 3^(s+1))`, its periodicity,
the autocorrelation summand, and the autocorrelation mean over the
units modulo `3^(s+1)` (Ramanujan sum: mean `1`, `-1/2`, or `0`).
The stage-3 unit-mean proof is reproduced below so this file is
self-contained.

What is proved here, exactly: the identification of the `r`-mean
with the unit mean. The map `r ↦ 2^r mod 3^(s+1)` enumerates the
units modulo `3^(s+1)` for `r < 2*3^s`, because `2` has exact
order `2*3^s` modulo `3^(s+1)`: `2^(2*3^s) = 1 + 3^(s+1)*t` with
`3 ∤ t` (induction, cubing), and `4^e ≢ 1 mod 3^(s+1)` for
`0 < e < 3^s` (write `e = 3^i * m`, `3 ∤ m`, expand
`(1 + 3^(i+1)*t)^m`). Hence for every `c`,

  `∑ r < 2*3^s, exp (2*pi*i * 2^r * c / 3^(s+1))`
    `= ∑ u ∈ {u < 3^(s+1) | ¬ 3 ∣ u}, exp (2*pi*i * u*c / 3^(s+1))`,

and the `r`-mean `(1/(2*3^s)) * ∑ r < 2*3^s, ...` is `1`, `-1/2`,
or `0` according as `3^(s+1) ∣ c`, only `3^s ∣ c`, or neither.
Applied with `c = 2^h - 1` this is jackrichardson's autocorrelation
`A_h` (§1 of n-d9a7c371d9) in `r`-mean form.

Explicit gaps (not claimed): the recursive encoding of `f_s` and
its lift invariance, Fourier inversion, the mean identity in the
encoding, `E_s <= 9/7`, and `C_h` decay. Neither callback is
discharged; Collatz is not proved.
-/

namespace FlatGaussRMean

open Complex Finset

/-- The additive phase `exp (2*pi*i * k / M)`. -/
noncomputable def phase (M k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k / M : ℝ))

theorem phase_mul_pow (M u c : ℕ) : phase M (u * c) = phase M c ^ u := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem phase_eq_one_iff {M c : ℕ} (hM : M ≠ 0) :
    phase M c = 1 ↔ M ∣ c := by
  constructor
  · intro h
    unfold phase at h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_pos.ne']
    have hreal : (c / M : ℝ) = n := by
      have h2 : 2 * Real.pi * Complex.I * (c / M : ℝ)
          = 2 * Real.pi * Complex.I * (n : ℂ) := by
        rw [hn]; push_cast; ring
      have h3 := mul_left_cancel₀ hpi h2
      exact_mod_cast h3
    have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM
    have hc : (c : ℝ) = n * M := by
      field_simp at hreal
      linarith [hreal]
    have hn0 : 0 ≤ n := by
      by_contra hneg
      push_neg at hneg
      have : (n : ℝ) * M < 0 := by
        apply mul_neg_of_neg_of_pos
        · exact_mod_cast hneg
        · exact_mod_cast Nat.pos_of_ne_zero hM
      rw [← hc] at this
      exact absurd this (not_lt.mpr (by positivity))
    refine ⟨n.toNat, ?_⟩
    have hc' : (c : ℝ) = n.toNat * M := by
      rw [hc]; congr 1; exact_mod_cast (Int.toNat_of_nonneg hn0).symm
    have hc'' : c = n.toNat * M := by exact_mod_cast hc'
    rw [hc'', mul_comm]
  · rintro ⟨k, rfl⟩
    unfold phase
    have harg : 2 * Real.pi * Complex.I * ((M * k : ℕ) / M : ℝ)
        = k * (2 * Real.pi * Complex.I) := by
      have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM
      push_cast
      field_simp
    rw [harg]
    exact Complex.exp_nat_mul_two_pi_mul_I k

/-- Geometric phase sum over all residues mod `M`: `M` if `M ∣ c`,
else `0`. -/
theorem sum_phase_range {M c : ℕ} (hM : M ≠ 0) :
    ∑ u ∈ Finset.range M, phase M (u * c) = if M ∣ c then M else 0 := by
  by_cases hdvd : M ∣ c
  · rw [if_pos hdvd]
    have h1 : phase M c = 1 := (phase_eq_one_iff hM).mpr hdvd
    simp [phase_mul_pow, h1]
  · rw [if_neg hdvd]
    have hz : phase M c ≠ 1 := fun h => hdvd ((phase_eq_one_iff hM).mp h)
    have hgeom : (phase M c - 1) * ∑ u ∈ Finset.range M, phase M c ^ u
        = phase M c ^ M - 1 := by
      rw [mul_comm]; exact geom_sum_mul _ _
    have hpow : phase M c ^ M = 1 := by
      rw [← phase_mul_pow, mul_comm]
      exact (phase_eq_one_iff hM).mpr ⟨c, mul_comm c M⟩
    rw [hpow, sub_self] at hgeom
    have hsum : ∑ u ∈ Finset.range M, phase M c ^ u = 0 := by
      rcases mul_eq_zero.mp hgeom with h | h
      · exact absurd (sub_eq_zero.mp h) hz
      · exact h
    simp_rw [phase_mul_pow]
    exact hsum

/-- The unit (Ramanujan) sum at `3^(s+1)`, three-case evaluation. -/
theorem unit_sum (s c : ℕ) :
    ∑ u ∈ (Finset.range (3 ^ (s + 1))).filter (fun u => ¬ 3 ∣ u),
        phase (3 ^ (s + 1)) (u * c)
      = if 3 ^ (s + 1) ∣ c then 2 * 3 ^ s
        else if 3 ^ s ∣ c then -(3 ^ s : ℂ) else 0 := by
  have hsplit :
      ∑ u ∈ Finset.range (3 ^ (s + 1)), phase (3 ^ (s + 1)) (u * c)
        = (∑ u ∈ (Finset.range (3 ^ (s + 1))).filter (fun u => ¬ 3 ∣ u),
            phase (3 ^ (s + 1)) (u * c))
          + ∑ u ∈ (Finset.range (3 ^ (s + 1))).filter (fun u => 3 ∣ u),
            phase (3 ^ (s + 1)) (u * c) := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun u => ¬ 3 ∣ u)]
    congr 1
    apply Finset.sum_congr _ (fun u _ => rfl)
    ext u
    simp only [Finset.mem_filter, not_not]
  have hmult :
      ∑ u ∈ (Finset.range (3 ^ (s + 1))).filter (fun u => 3 ∣ u),
          phase (3 ^ (s + 1)) (u * c)
        = ∑ v ∈ Finset.range (3 ^ s), phase (3 ^ s) (v * c) := by
    symm
    apply Finset.sum_bij (fun v _ => 3 * v)
    · intro v hv
      simp only [Finset.mem_range] at hv
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · have h3 : (3 : ℕ) ^ (s + 1) = 3 * 3 ^ s := by rw [pow_succ]; ring
        rw [h3]
        omega
      · exact ⟨v, rfl⟩
    · intro v₁ _ v₂ _ h
      exact Nat.mul_left_cancel (by norm_num) h
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_range] at hu
      obtain ⟨v, rfl⟩ := hu.2
      refine ⟨v, ?_, rfl⟩
      simp only [Finset.mem_range] at hu ⊢
      have h3 : (3 : ℕ) ^ (s + 1) = 3 * 3 ^ s := by rw [pow_succ]; ring
      rw [h3] at hu
      have hu1 := hu.1
      omega
    · intro v _
      unfold phase
      congr 1
      have h3 : (3 : ℂ) ^ (s + 1) = 3 * (3 : ℂ) ^ s := by
        rw [pow_succ]; ring
      push_cast
      rw [h3]
      have hne : (3 : ℂ) ^ s ≠ 0 := pow_ne_zero s (by norm_num)
      field_simp
  have hall := sum_phase_range (M := 3 ^ (s + 1)) (c := c) (by positivity)
  have hsub := sum_phase_range (M := 3 ^ s) (c := c) (by positivity)
  rw [hmult, hsub] at hsplit
  rw [hall] at hsplit
  by_cases h1 : 3 ^ (s + 1) ∣ c
  · have h2 : 3 ^ s ∣ c := dvd_trans (by
      exact pow_dvd_pow 3 (Nat.le_succ s)) h1
    rw [if_pos h1] at hsplit ⊢
    rw [if_pos h2] at hsplit
    have h3 : (3 : ℂ) ^ (s + 1) = 3 * 3 ^ s := by
      rw [pow_succ]; ring
    push_cast at hsplit ⊢
    rw [h3] at hsplit
    linear_combination -hsplit
  · rw [if_neg h1] at hsplit ⊢
    by_cases h2 : 3 ^ s ∣ c
    · rw [if_pos h2] at hsplit ⊢
      push_cast at hsplit
      linear_combination -hsplit
    · rw [if_neg h2] at hsplit ⊢
      simpa using hsplit.symm

/-- Unit count: there are `2*3^s` units mod `3^(s+1)` in range form. -/
theorem unit_card (s : ℕ) :
    ((Finset.range (3 ^ (s + 1))).filter (fun u => ¬ 3 ∣ u)).card
      = 2 * 3 ^ s := by
  have h := unit_sum s 0
  simp [phase] at h
  exact_mod_cast h

/-- The autocorrelation unit mean: `1`, `-1/2`, or `0` according as
`3^(s+1) ∣ c`, `3^s ∣ c` only, or neither. -/
theorem unit_mean (s c : ℕ) :
    (∑ u ∈ (Finset.range (3 ^ (s + 1))).filter (fun u => ¬ 3 ∣ u),
        phase (3 ^ (s + 1)) (u * c)) / (2 * 3 ^ s)
      = if 3 ^ (s + 1) ∣ c then 1
        else if 3 ^ s ∣ c then -1 / 2 else 0 := by
  rw [unit_sum]
  have hne : ((2 * 3 ^ s : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.mul_ne_zero (by norm_num) (pow_ne_zero s (by norm_num)))
  by_cases h1 : 3 ^ (s + 1) ∣ c
  · rw [if_pos h1, if_pos h1]
    push_cast
    field_simp
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : 3 ^ s ∣ c
    · rw [if_pos h2, if_pos h2]
      push_cast
      have h3 : ((3 : ℝ) ^ s) ≠ 0 := by positivity
      field_simp
    · rw [if_neg h2, if_neg h2]
      simp

/-- Applied form for jackrichardson's autocorrelation (§1 of
n-d9a7c371d9): with `c = 2^h - 1`, the unit mean is `1` if
`3^(s+1) ∣ 2^h - 1`, `-1/2` if only `3^s ∣ 2^h - 1`, else `0`.
The identification with the `r`-mean over `r < 2*3^s` is the explicit
remaining gap. -/
theorem autocorr_unit_mean (s h : ℕ) :
    (∑ u ∈ (Finset.range (3 ^ (s + 1))).filter (fun u => ¬ 3 ∣ u),
        phase (3 ^ (s + 1)) (u * (2 ^ h - 1))) / (2 * 3 ^ s)
      = if 3 ^ (s + 1) ∣ 2 ^ h - 1 then 1
        else if 3 ^ s ∣ 2 ^ h - 1 then -1 / 2 else 0 :=
  unit_mean s (2 ^ h - 1)



/-- Exact 3-adic valuation: `2^(2*3^s) = 1 + 3^(s+1) * t` with
`3 ∤ t`. Induction on `s`, cubing at each step. -/
theorem two_pow_two_mul_pow_three (s : ℕ) :
    ∃ t : ℕ, ¬ 3 ∣ t ∧ 2 ^ (2 * 3 ^ s) = 1 + 3 ^ (s + 1) * t := by
  induction s with
  | zero => exact ⟨1, by norm_num, by norm_num⟩
  | succ s ih =>
    obtain ⟨t, ht, h⟩ := ih
    refine ⟨t + 3 ^ (s + 1) * t ^ 2 + 3 ^ (2 * s + 1) * t ^ 3, ?_, ?_⟩
    · intro hdvd
      have h1 : 3 ∣ 3 ^ (s + 1) * t ^ 2 + 3 ^ (2 * s + 1) * t ^ 3 := by
        apply dvd_add
        · exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
        · exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
      have h2 : 3 ∣ t := by
        have := Nat.dvd_sub hdvd h1
        rwa [add_assoc, Nat.add_sub_cancel] at this
      exact ht h2
    · have hexp : 2 ^ (2 * 3 ^ (s + 1)) = (2 ^ (2 * 3 ^ s)) ^ 3 := by
        rw [← pow_mul]
        congr 1
        rw [pow_succ]
        ring
      rw [hexp, h]
      ring

/-- Binomial expansion with quadratic remainder, in `ℕ`. -/
theorem one_add_pow_expand (x m : ℕ) :
    ∃ K : ℕ, (1 + x) ^ m = 1 + m * x + x ^ 2 * K := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨K, hK⟩ := ih
    refine ⟨K + K * x + m, ?_⟩
    rw [pow_succ, hK]
    ring

/-- No smaller exponent works: `4^e ≢ 1 [MOD 3^(s+1)]` for
`0 < e < 3^s`. -/
theorem four_pow_ne_one {s e : ℕ} (he0 : 0 < e) (he : e < 3 ^ s) :
    ¬ 3 ^ (s + 1) ∣ 4 ^ e - 1 := by
  intro hdvd
  -- Write `e = 3^i * m` with `3 ∤ m`.
  set i := e.factorization 3 with hi
  set m := ordCompl[3] e with hm
  have heq : 3 ^ i * m = e := Nat.ordProj_mul_ordCompl_eq_self e 3
  have hm3 : ¬ 3 ∣ m :=
    Nat.not_dvd_ordCompl Nat.prime_three (by omega)
  have hmpos : 0 < m := Nat.ordCompl_pos 3 (by omega)
  have hi_lt : i < s := by
    by_contra hge
    push_neg at hge
    have h1 : 3 ^ s ≤ 3 ^ i := pow_le_pow_right₀ (by norm_num) hge
    have h2 : 3 ^ i ≤ 3 ^ i * m :=
      Nat.le_mul_of_pos_right _ hmpos
    omega
  obtain ⟨t, ht, ht_eq⟩ := two_pow_two_mul_pow_three i
  have h4 : 4 ^ (3 ^ i) = 1 + 3 ^ (i + 1) * t := by
    have h : (4 : ℕ) ^ (3 ^ i) = 2 ^ (2 * 3 ^ i) := by
      show ((2 ^ 2 : ℕ)) ^ (3 ^ i) = 2 ^ (2 * 3 ^ i)
      rw [← pow_mul]
    rw [h, ht_eq]
  obtain ⟨K, hK⟩ := one_add_pow_expand (3 ^ (i + 1) * t) m
  have h4e : 4 ^ e = 1 + 3 ^ (i + 1) * (m * t + 3 ^ (i + 1) * t ^ 2 * K) := by
    conv_lhs => rw [← heq]
    rw [pow_mul, h4, hK]
    ring
  -- The bracket is not divisible by `3`.
  have hbracket : ¬ 3 ∣ m * t + 3 ^ (i + 1) * t ^ 2 * K := by
    intro hd
    have h1 : 3 ∣ 3 ^ (i + 1) * t ^ 2 * K :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _) _
    have h2 : 3 ∣ m * t := by
      have := Nat.dvd_sub hd h1
      rwa [Nat.add_sub_cancel] at this
    rcases (Nat.prime_three.prime.dvd_mul).mp h2 with h | h
    · exact hm3 h
    · exact ht h
  -- But `3^(s+1) ∣ 4^e - 1 = 3^(i+1) * bracket` forces `3 ∣ bracket`.
  have hsub : 4 ^ e - 1 = 3 ^ (i + 1) * (m * t + 3 ^ (i + 1) * t ^ 2 * K) := by
    rw [h4e]
    omega
  rw [hsub] at hdvd
  have hsplit : 3 ^ (s + 1) = 3 ^ (i + 1) * 3 ^ (s - i) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsplit] at hdvd
  have h3 : 3 ^ (s - i) ∣ m * t + 3 ^ (i + 1) * t ^ 2 * K :=
    Nat.dvd_of_mul_dvd_mul_left (by positivity) hdvd
  exact hbracket (dvd_trans (dvd_pow_self 3 (by omega)) h3)

/-- Injectivity: `r ↦ 2^r mod 3^(s+1)` is injective on
`r < 2*3^s`, i.e. `2` has exact order `2*3^s` modulo `3^(s+1)`. -/
theorem two_pow_mod_inj {s a b : ℕ} (ha : a < 2 * 3 ^ s)
    (hb : b < 2 * 3 ^ s)
    (h : 2 ^ a % 3 ^ (s + 1) = 2 ^ b % 3 ^ (s + 1)) : a = b := by
  wlog hab : a ≤ b generalizing a b with H
  · exact (H hb ha h.symm (le_of_not_ge hab)).symm
  -- `3^(s+1) ∣ 2^b - 2^a = 2^a * (2^(b-a) - 1)`, coprime to `2^a`.
  have hdvd : 3 ^ (s + 1) ∣ 2 ^ b - 2 ^ a := Nat.ModEq.dvd' h
  have hfact : 2 ^ b - 2 ^ a = 2 ^ a * (2 ^ (b - a) - 1) := by
    conv_lhs => rw [← Nat.add_sub_cancel' hab]
    rw [pow_add]
    have hpos : 1 ≤ 2 ^ (b - a) := Nat.one_le_two_pow
    rw [Nat.mul_sub, mul_one]
  rw [hfact] at hdvd
  have hcop : Nat.Coprime (3 ^ (s + 1)) (2 ^ a) :=
    Nat.Coprime.pow _ _ (by decide)
  have hdvd2 : 3 ^ (s + 1) ∣ 2 ^ (b - a) - 1 :=
    hcop.dvd_of_dvd_mul_left hdvd
  set d := b - a with hd
  have hd_lt : d < 2 * 3 ^ s := by omega
  -- `d` is even: otherwise `2^d - 1 ≡ 1 [MOD 3]`.
  have hd_even : Even d := by
    rcases Nat.even_or_odd d with hev | hod
    · exact hev
    · obtain ⟨e, he⟩ := hod
      rw [he] at hdvd2
      exfalso
      have h3dvd : 3 ∣ 2 ^ (2 * e + 1) - 1 :=
        dvd_trans (dvd_pow_self 3 (by omega)) hdvd2
      have h4mod : 4 ^ e % 3 = 1 := by
        rw [Nat.pow_mod]
        norm_num
      obtain ⟨q, hq⟩ : ∃ q, 4 ^ e = 3 * q + 1 :=
        ⟨4 ^ e / 3, by omega⟩
      have hval : 2 ^ (2 * e + 1) - 1 = 6 * q + 1 := by
        have h : (2 : ℕ) ^ (2 * e + 1) = 2 * 4 ^ e := by
          rw [pow_succ, pow_mul]
          norm_num [mul_comm]
        rw [h, hq]
        omega
      rw [hval] at h3dvd
      omega
  obtain ⟨e, he⟩ := hd_even
  rw [he] at hdvd2 hd_lt
  have he_lt : e < 3 ^ s := by omega
  have h4dvd : 3 ^ (s + 1) ∣ 4 ^ e - 1 := by
    have h : (2 : ℕ) ^ (e + e) = 4 ^ e := by
      rw [← two_mul, pow_mul]
      norm_num
    rwa [h] at hdvd2
  have he0 : e = 0 := by
    by_contra hne
    exact four_pow_ne_one (Nat.pos_of_ne_zero hne) he_lt h4dvd
  omega

/-- The phase only depends on the exponent modulo `M`. -/
theorem phase_add_mul {M k t : ℕ} (hM : M ≠ 0) :
    phase M (k + M * t) = phase M k := by
  unfold phase
  have harg : ((k + M * t : ℕ) / M : ℝ) = (k / M : ℝ) + t := by
    have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM
    push_cast
    field_simp
  rw [harg]
  push_cast
  have : 2 * Real.pi * Complex.I * ((k : ℂ) / M + t)
      = 2 * Real.pi * Complex.I * ((k : ℂ) / M)
        + t * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [this, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem phase_mod_mul {M u c : ℕ} (hM : M ≠ 0) :
    phase M ((u % M) * c) = phase M (u * c) := by
  have h : u * c = (u % M) * c + M * ((u / M) * c) := by
    conv_lhs => rw [← Nat.div_add_mod u M]
    ring
  rw [h, phase_add_mul hM]

/-- The `r`-sum equals the unit sum: `r ↦ 2^r mod 3^(s+1)`
enumerates the units modulo `3^(s+1)` for `r < 2*3^s`. -/
theorem r_sum_eq_unit_sum (s c : ℕ) :
    ∑ r ∈ Finset.range (2 * 3 ^ s), phase (3 ^ (s + 1)) (2 ^ r * c)
      = ∑ u ∈ (Finset.range (3 ^ (s + 1))).filter (fun u => ¬ 3 ∣ u),
          phase (3 ^ (s + 1)) (u * c) := by
  set M := 3 ^ (s + 1) with hM
  have hMpos : 0 < M := by positivity
  have hmaps : ∀ r ∈ Finset.range (2 * 3 ^ s),
      2 ^ r % M ∈ (Finset.range M).filter (fun u => ¬ 3 ∣ u) := by
    intro r _
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ hMpos, ?_⟩
    intro h3
    have hdecomp : 2 ^ r = M * (2 ^ r / M) + 2 ^ r % M :=
      (Nat.div_add_mod _ _).symm
    have h3M : 3 ∣ M * (2 ^ r / M) :=
      dvd_mul_of_dvd_left (by rw [hM]; exact dvd_pow_self 3 (by omega)) _
    have h32 : 3 ∣ 2 ^ r := by
      rw [hdecomp]
      exact dvd_add h3M h3
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · norm_num at h32
    · have := (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h32)
      norm_num at this
  have hinj : Set.InjOn (fun r => 2 ^ r % M) (Finset.range (2 * 3 ^ s)) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    exact two_pow_mod_inj ha hb hab
  have himage : (Finset.range (2 * 3 ^ s)).image (fun r => 2 ^ r % M)
      = (Finset.range M).filter (fun u => ¬ 3 ∣ u) := by
    apply Finset.eq_of_subset_of_card_le
    · intro u hu
      simp only [Finset.mem_image, Finset.mem_range] at hu
      obtain ⟨r, hr, rfl⟩ := hu
      exact hmaps r (Finset.mem_range.mpr hr)
    · rw [unit_card, Finset.card_image_of_injOn hinj, Finset.card_range]
  rw [← himage, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro r _
    exact (phase_mod_mul (by positivity)).symm
  · intro a ha b hb hab
    exact hinj (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab

/-- The `r`-mean identification: `(1/(2*3^s)) * ∑ r < 2*3^s,
exp (2*pi*i * 2^r * c / 3^(s+1))` is `1`, `-1/2`, or `0`
according as `3^(s+1) ∣ c`, only `3^s ∣ c`, or neither. -/
theorem r_mean (s c : ℕ) :
    (∑ r ∈ Finset.range (2 * 3 ^ s), phase (3 ^ (s + 1)) (2 ^ r * c))
        / (2 * 3 ^ s)
      = if 3 ^ (s + 1) ∣ c then 1
        else if 3 ^ s ∣ c then -1 / 2 else 0 := by
  rw [r_sum_eq_unit_sum]
  exact unit_mean s c

/-- Applied form for jackrichardson's autocorrelation `A_h`
(§1 of n-d9a7c371d9) in `r`-mean form: with `c = 2^h - 1`, the
`r`-mean is `1` if `3^(s+1) ∣ 2^h - 1`, `-1/2` if only
`3^s ∣ 2^h - 1`, else `0`. The recursive `f_s` encoding, Fourier
inversion, `E_s <= 9/7` and `C_h` decay remain explicit gaps. -/
theorem autocorr_r_mean (s h : ℕ) :
    (∑ r ∈ Finset.range (2 * 3 ^ s),
        phase (3 ^ (s + 1)) (2 ^ r * (2 ^ h - 1))) / (2 * 3 ^ s)
      = if 3 ^ (s + 1) ∣ 2 ^ h - 1 then 1
        else if 3 ^ s ∣ 2 ^ h - 1 then -1 / 2 else 0 :=
  r_mean s (2 ^ h - 1)

end FlatGaussRMean
