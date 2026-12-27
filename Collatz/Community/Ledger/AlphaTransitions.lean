import Mathlib

/-!
Alpha transition formulas and the `m = 1` dyadic lift chain, from
note `n-206240f618`.

`alpha = a / 2^s` with `s = i - IMIN[n]`,
`IMIN = (11, 9, 6, 5, 4, 2, 1, 0)`. The move definitions on `a` are
`H: a/2` (`s-1`), `D: 2a` (`s+1`), `O: (3a+1)/2` (`s + dO`,
`dO = (1,2,0,0,1,0,0)` for `n = 0..6`), `A: 4a+1` (`s+2`),
`I: (2a-1)/3` (`s + dI`, `dI = (-1,-2,0,0,-1,0,0)` for `n = 1..7`),
`J: (a-1)/4` (`s-2`). The formulas below are exact rational
identities given those definitions.

Finite lift chain: for `K ≥ 2`, `M = 3 * 2^K`, the `O`-successor
classes of `39 mod M` are `{59, 59 + M/2}` and the `I`-successor
classes of `59 + M/2` are `{39, 39 + M/3, 39 + 2M/3}`, one of which
is `2 mod 3`.

Abstract/finite only: `R1`/`V`/alpha-bound are NOT proved here.
The `mu0.51` bound is paper+finite, NOT Lean; `mu0.515` is
do-not-cite.
-/

namespace CollatzConjecture.AlphaTransitions

/-- `IMIN = (11, 9, 6, 5, 4, 2, 1, 0)` for `n = 0..7`. -/
def IMIN : ℕ → ℕ
  | 0 => 11
  | 1 => 9
  | 2 => 6
  | 3 => 5
  | 4 => 4
  | 5 => 2
  | 6 => 1
  | _ => 0

/-- `dO = (1, 2, 0, 0, 1, 0, 0)` for `n = 0..6`. -/
def dO : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 0
  | 3 => 0
  | 4 => 1
  | _ => 0

/-- `H`: `alpha' = alpha` (with `s ↦ s - 1`, stated for `s ≥ 1`). -/
theorem alpha_H (a : ℚ) {s : ℕ} (hs : 1 ≤ s) :
    (a / 2) / 2 ^ (s - 1) = a / 2 ^ s := by
  obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
  simp [pow_succ]
  ring

/-- `D`: `alpha' = alpha` (with `s ↦ s + 1`). -/
theorem alpha_D (a : ℚ) (s : ℕ) :
    (2 * a) / 2 ^ (s + 1) = a / 2 ^ s := by
  rw [pow_succ]
  field_simp

/-- `O`: `alpha' = 3 * alpha / 2^(dO+1) + 2^-(s+dO+1)`, for any
`dO : ℕ` (in particular `dO = (1,2,0,0,1,0,0)`). -/
theorem alpha_O (a : ℚ) (s d : ℕ) :
    ((3 * a + 1) / 2) / 2 ^ (s + d)
      = 3 * (a / 2 ^ s) / 2 ^ (d + 1) + 1 / 2 ^ (s + d + 1) := by
  rw [pow_add, pow_add, pow_succ, pow_succ]
  field_simp
  ring

/-- `A`: `alpha' = alpha + 2^-(s+2)`. -/
theorem alpha_A (a : ℚ) (s : ℕ) :
    (4 * a + 1) / 2 ^ (s + 2) = a / 2 ^ s + 1 / 2 ^ (s + 2) := by
  rw [pow_add]
  field_simp
  ring

/-- `I` with `dI = 0`: `alpha' = 2 * alpha / 3 - 1 / (3 * 2^s)`. -/
theorem alpha_I_zero (a : ℚ) (s : ℕ) :
    ((2 * a - 1) / 3) / 2 ^ s
      = 2 * (a / 2 ^ s) / 3 - 1 / (3 * 2 ^ s) := by
  field_simp

/-- `I` with `dI = -1`: `alpha' = 4 * alpha / 3 - 1 / (3 * 2^(s-1))`
(stated for `s ≥ 1`). -/
theorem alpha_I_neg_one (a : ℚ) {s : ℕ} (hs : 1 ≤ s) :
    ((2 * a - 1) / 3) / 2 ^ (s - 1)
      = 4 * (a / 2 ^ s) / 3 - 1 / (3 * 2 ^ (s - 1)) := by
  obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [pow_succ]
  field_simp
  ring

/-- `I` with `dI = -2`: `alpha' = 8 * alpha / 3 - 1 / (3 * 2^(s-2))`
(stated for `s ≥ 2`). -/
theorem alpha_I_neg_two (a : ℚ) {s : ℕ} (hs : 2 ≤ s) :
    ((2 * a - 1) / 3) / 2 ^ (s - 2)
      = 8 * (a / 2 ^ s) / 3 - 1 / (3 * 2 ^ (s - 2)) := by
  obtain ⟨u, rfl⟩ : ∃ u, s = u + 2 := ⟨s - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  have : (2 : ℚ) ^ (u + 2) = 4 * 2 ^ u := by
    rw [pow_add]; norm_num; ring
  rw [this]
  field_simp
  ring

/-- `J`: `alpha' = alpha - 2^-s` (with `s ↦ s - 2`, stated for
`s ≥ 2`). -/
theorem alpha_J (a : ℚ) {s : ℕ} (hs : 2 ≤ s) :
    ((a - 1) / 4) / 2 ^ (s - 2) = a / 2 ^ s - 1 / 2 ^ s := by
  obtain ⟨u, rfl⟩ : ∃ u, s = u + 2 := ⟨s - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  have : (2 : ℚ) ^ (u + 2) = 4 * 2 ^ u := by
    rw [pow_add]; norm_num; ring
  rw [this]
  field_simp

/-! ### The `m = 1` dyadic lift chain

`M = 3 * 2^K`, `K ≥ 2`. Note `M / 2 = 3 * 2^(K-1)`,
`M / 3 = 2^K`, `2M / 3 = 2^(K+1)`. -/

/-- Every `O`-successor `(3a+1)/2` of a lift `a ≡ 39 (mod M)` lies in
one of the classes `59`, `59 + M/2` modulo `M`. Stated in doubled
form to avoid division: `3a + 1 ≡ 2 * 59` or `2 * (59 + M/2)`. -/
theorem O_successor_classes {K : ℕ} (hK : 2 ≤ K) {a : ℤ}
    (ha : a ≡ 39 [ZMOD 3 * 2 ^ K]) :
    (3 * a + 1 ≡ 2 * 59 [ZMOD 2 * (3 * 2 ^ K)])
      ∨ (3 * a + 1 ≡ 2 * (59 + 3 * 2 ^ (K - 1)) [ZMOD 2 * (3 * 2 ^ K)]) := by
  obtain ⟨t, ht⟩ := (Int.modEq_iff_dvd).mp ha
  have ha' : a = 39 - (3 * 2 ^ K) * t := by rw [← ht]; ring
  have hK1 : (2 : ℤ) ^ K = 2 * 2 ^ (K - 1) := by
    obtain ⟨v, rfl⟩ : ∃ v, K = v + 1 := ⟨K - 1, by omega⟩
    simp [pow_succ]
    ring
  rcases Int.even_or_odd t with ⟨u, hu⟩ | ⟨u, hu⟩
  · left
    apply (Int.modEq_iff_dvd).mpr
    refine ⟨3 * u, ?_⟩
    rw [ha', hu]
    ring
  · right
    apply (Int.modEq_iff_dvd).mpr
    refine ⟨3 * u + 2, ?_⟩
    rw [ha', hu, hK1]
    ring

/-- Both `O`-successor classes are attained: `a = 39` gives `59`,
`a = 39 + M` gives `59 + M/2` (doubled form). -/
theorem O_classes_attained {K : ℕ} (hK : 2 ≤ K) :
    (3 * (39 : ℤ) + 1 = 2 * 59)
      ∧ (3 * (39 + 3 * 2 ^ K) + 1
          ≡ 2 * (59 + 3 * 2 ^ (K - 1)) [ZMOD 2 * (3 * 2 ^ K)]) := by
  have hK1 : (2 : ℤ) ^ K = 2 * 2 ^ (K - 1) := by
    obtain ⟨v, rfl⟩ : ∃ v, K = v + 1 := ⟨K - 1, by omega⟩
    simp [pow_succ]
    ring
  refine ⟨by norm_num, (Int.modEq_iff_dvd).mpr ⟨-1, ?_⟩⟩
  rw [hK1]
  ring

/-- `59 + M/2 ≡ 2 (mod 3)`, so `I` applies to that class. -/
theorem class_mod_three {K : ℕ} (hK : 2 ≤ K) :
    59 + 3 * 2 ^ (K - 1) ≡ 2 [ZMOD 3] := by
  apply (Int.modEq_iff_dvd).mpr
  refine ⟨-19 - 2 ^ (K - 1), ?_⟩
  ring

/-- Every `I`-successor `(2a-1)/3` of a lift `a ≡ 59 + M/2 (mod M)`
lies in one of the classes `39`, `39 + M/3`, `39 + 2M/3` modulo
`M`. Stated in tripled form: `2a - 1 ≡ 3 * 39`, `3 * (39 + 2^K)`,
or `3 * (39 + 2^(K+1))` modulo `3M`. -/
theorem I_successor_classes {K : ℕ} (hK : 2 ≤ K) {a : ℤ}
    (ha : a ≡ 59 + 3 * 2 ^ (K - 1) [ZMOD 3 * 2 ^ K]) :
    (2 * a - 1 ≡ 3 * 39 [ZMOD 3 * (3 * 2 ^ K)])
      ∨ (2 * a - 1 ≡ 3 * (39 + 2 ^ K) [ZMOD 3 * (3 * 2 ^ K)])
      ∨ (2 * a - 1 ≡ 3 * (39 + 2 ^ (K + 1)) [ZMOD 3 * (3 * 2 ^ K)]) := by
  obtain ⟨t, ht⟩ := (Int.modEq_iff_dvd).mp ha
  have ha' : a = (59 + 3 * 2 ^ (K - 1)) - (3 * 2 ^ K) * t := by
    rw [← ht]; ring
  have hK1 : (2 : ℤ) ^ K = 2 * 2 ^ (K - 1) := by
    obtain ⟨v, rfl⟩ : ∃ v, K = v + 1 := ⟨K - 1, by omega⟩
    simp [pow_succ]
    ring
  have ht3 : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases ht3 with h | h | h
  · obtain ⟨u, hu⟩ : ∃ u, t = 3 * u := ⟨t / 3, by omega⟩
    right; left
    apply (Int.modEq_iff_dvd).mpr
    refine ⟨2 * u, ?_⟩
    rw [ha', hu, hK1]
    ring
  · obtain ⟨u, hu⟩ : ∃ u, t = 3 * u + 1 := ⟨t / 3, by omega⟩
    right; right
    apply (Int.modEq_iff_dvd).mpr
    refine ⟨2 * u + 1, ?_⟩
    rw [ha', hu, pow_succ, hK1]
    ring
  · obtain ⟨u, hu⟩ : ∃ u, t = 3 * u + 2 := ⟨t / 3, by omega⟩
    left
    apply (Int.modEq_iff_dvd).mpr
    refine ⟨2 * u + 1, ?_⟩
    rw [ha', hu, hK1]
    ring

/-- All three `I`-successor classes are attained (tripled form,
at `t = 1, 0, 2`). -/
theorem I_classes_attained {K : ℕ} (hK : 2 ≤ K) :
    (2 * ((59 + 3 * 2 ^ (K - 1)) + 3 * 2 ^ K) - 1
        ≡ 3 * 39 [ZMOD 3 * (3 * 2 ^ K)])
      ∧ (2 * (59 + 3 * 2 ^ (K - 1)) - 1
          ≡ 3 * (39 + 2 ^ K) [ZMOD 3 * (3 * 2 ^ K)])
      ∧ (2 * ((59 + 3 * 2 ^ (K - 1)) + 2 * (3 * 2 ^ K)) - 1
          ≡ 3 * (39 + 2 ^ (K + 1)) [ZMOD 3 * (3 * 2 ^ K)]) := by
  have hK1 : (2 : ℤ) ^ K = 2 * 2 ^ (K - 1) := by
    obtain ⟨v, rfl⟩ : ∃ v, K = v + 1 := ⟨K - 1, by omega⟩
    simp [pow_succ]
    ring
  refine ⟨(Int.modEq_iff_dvd).mpr ⟨-1, ?_⟩,
    (Int.modEq_iff_dvd).mpr ⟨0, ?_⟩,
    (Int.modEq_iff_dvd).mpr ⟨-1, ?_⟩⟩ <;> simp only [pow_succ, hK1] <;> ring

/-- One of the `I`-successor classes `39 + M/3`, `39 + 2M/3` is
`2 mod 3` (since `39 ≡ 0` and exactly one of `2^K`, `2^(K+1)` is
`2 mod 3`). -/
theorem I_class_two_mod_three {K : ℕ} :
    (39 + 2 ^ K ≡ 2 [ZMOD 3]) ∨ (39 + 2 ^ (K + 1) ≡ 2 [ZMOD 3]) := by
  have h : (2 : ℤ) ^ K % 3 = 1 ∨ (2 : ℤ) ^ K % 3 = 2 := by
    have hmod : (2 : ℤ) ^ K % 3 ≠ 0 := by
      intro hc
      have hdvd : (3 : ℤ) ∣ 2 ^ K := Int.dvd_of_emod_eq_zero hc
      have h3 : (3 : ℕ) ∣ 2 ^ K := by exact_mod_cast hdvd
      have hcop : Nat.Coprime 3 (2 ^ K) :=
        Nat.Coprime.pow_right K (by decide)
      have hg : Nat.gcd 3 (2 ^ K) = 3 := Nat.gcd_eq_left h3
      rw [hcop] at hg
      norm_num at hg
    have hlt : (2 : ℤ) ^ K % 3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
    have hge : 0 ≤ (2 : ℤ) ^ K % 3 := Int.emod_nonneg _ (by norm_num)
    omega
  rcases h with h | h
  · right
    apply (Int.modEq_iff_dvd).mpr
    obtain ⟨u, hu⟩ : (3 : ℤ) ∣ (2 : ℤ) ^ K - 1 := by
      apply Int.dvd_of_emod_eq_zero
      omega
    refine ⟨-13 - 2 * u, ?_⟩
    rw [pow_succ]
    have : (2 : ℤ) ^ K = 3 * u + 1 := by omega
    rw [this]
    ring
  · left
    apply (Int.modEq_iff_dvd).mpr
    obtain ⟨u, hu⟩ : (3 : ℤ) ∣ (2 : ℤ) ^ K - 2 := by
      apply Int.dvd_of_emod_eq_zero
      omega
    refine ⟨-13 - u, ?_⟩
    have : (2 : ℤ) ^ K = 3 * u + 2 := by omega
    rw [this]
    ring

end CollatzConjecture.AlphaTransitions
