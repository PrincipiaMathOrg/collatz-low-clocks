import Mathlib

namespace CollatzConjecture.PrefixBoundBK

/-- The largest power of two not exceeding `3 ^ r`, as a natural number:
`2 ^ floor (log₂ (3 ^ r))`. This is the pointwise maximal admissible summand
`2 ^ e_r` in the prefix DP of n-a342ebb817 / n-e018cda0b1. -/
def floorPow (r : ℕ) : ℕ := 2 ^ Nat.log 2 (3 ^ r)

lemma floorPow_le (r : ℕ) : floorPow r ≤ 3 ^ r :=
  Nat.pow_log_le_self 2 (pow_ne_zero r (by norm_num))

lemma le_log_two_pow (r : ℕ) : r ≤ Nat.log 2 (3 ^ r) :=
  Nat.le_log_of_pow_le (by norm_num) (Nat.pow_le_pow_left (by norm_num) r)

lemma pow_two_le_floorPow (r : ℕ) : 2 ^ r ≤ floorPow r :=
  Nat.pow_le_pow_right (by norm_num) (le_log_two_pow r)

/-- An admissible exponent profile: `e 0 = 0`, strict increase by at least
one at each step, and the exact integer form of `e_r < log₂ 3 * r` for
`r ≥ 1`, namely `2 ^ e_r ≤ 3 ^ r` (which also holds at `r = 0`). -/
def Admissible (e : ℕ → ℕ) : Prop :=
  e 0 = 0 ∧ (∀ r, e r + 1 ≤ e (r + 1)) ∧ ∀ r, 2 ^ e r ≤ 3 ^ r

lemma Admissible.le_self {e : ℕ → ℕ} (h : Admissible e) : ∀ r, r ≤ e r := by
  intro r
  induction r with
  | zero => exact le_of_eq h.1.symm
  | succ r ih =>
      have := h.2.1 r
      omega

lemma Admissible.two_pow_le_floorPow {e : ℕ → ℕ} (h : Admissible e) (r : ℕ) :
    2 ^ e r ≤ floorPow r :=
  Nat.pow_le_pow_right (by norm_num)
    (Nat.le_log_of_pow_le (by norm_num) (h.2.2 r))

/-- The prefix checksum `S = ∑_{r<k} 3^{k-1-r} 2^{e_r} mod 2^k`. Terms with
`r ≥ k` vanish 2-adically, so this depends only on the prefix, as in
n-a342ebb817 §2. -/
def Sval (k : ℕ) (e : ℕ → ℕ) : ℕ :=
  (∑ r ∈ Finset.range k, 3 ^ (k - 1 - r) * 2 ^ e r) % 2 ^ k

/-- One `t`-step in the checksum: `4 * 3 ^ k mod 2 ^ k`. -/
def stepVal (k : ℕ) : ℕ := (4 * 3 ^ k) % 2 ^ k

lemma Sval_lt (k : ℕ) (hk : 0 < k) (e : ℕ → ℕ) : Sval k e < 2 ^ k :=
  Nat.mod_lt _ (pow_pos (by norm_num) k)

/-- Prefix excess `∑_{r<k} (2/3)^r (2^{e_r - r} - 1)`, written with rational
terms `(2^{e_r} - 2^r) / 3^r`. -/
def excessK (k : ℕ) (e : ℕ → ℕ) : ℚ :=
  ∑ r ∈ Finset.range k, ((2 : ℚ) ^ e r - (2 : ℚ) ^ r) / (3 : ℚ) ^ r

/-- Prefix deficit `∑_{r<k} (2^{floor(λr)} - 2^{e_r}) / 3^r`. -/
def deficitK (k : ℕ) (e : ℕ → ℕ) : ℚ :=
  ∑ r ∈ Finset.range k, ((floorPow r : ℚ) - (2 : ℚ) ^ e r) / (3 : ℚ) ^ r

lemma excessK_term_nonneg {e : ℕ → ℕ} (h : Admissible e) (r : ℕ) :
    0 ≤ ((2 : ℚ) ^ e r - (2 : ℚ) ^ r) / (3 : ℚ) ^ r :=
  div_nonneg (sub_nonneg.mpr (pow_le_pow_right₀ (by norm_num) (h.le_self r)))
    (pow_nonneg (by norm_num) r)

lemma deficitK_term_nonneg {e : ℕ → ℕ} (h : Admissible e) (r : ℕ) :
    0 ≤ ((floorPow r : ℚ) - (2 : ℚ) ^ e r) / (3 : ℚ) ^ r := by
  apply div_nonneg _ (pow_nonneg (by norm_num) r)
  rw [sub_nonneg]
  have hle : ((2 ^ e r : ℕ) : ℚ) ≤ (floorPow r : ℚ) :=
    Nat.cast_le.mpr (h.two_pow_le_floorPow r)
  simpa using hle

lemma excessK_mono {e : ℕ → ℕ} (h : Admissible e) {k s : ℕ} (hks : k ≤ s) :
    excessK k e ≤ excessK s e :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hks)
    (fun r _ _ => excessK_term_nonneg h r)

lemma deficitK_mono {e : ℕ → ℕ} (h : Admissible e) {k s : ℕ} (hks : k ≤ s) :
    deficitK k e ≤ deficitK s e :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hks)
    (fun r _ _ => deficitK_term_nonneg h r)

/-- The full slack `S(s) - m(s) = ∑_{r<s} (2^{floor(λr)} - 2^r) / 3^r`,
independent of the profile. -/
def slackSum (s : ℕ) : ℚ :=
  ∑ r ∈ Finset.range s, ((floorPow r : ℚ) - (2 : ℚ) ^ r) / (3 : ℚ) ^ r

lemma excess_add_deficit (s : ℕ) (e : ℕ → ℕ) :
    excessK s e + deficitK s e = slackSum s := by
  rw [excessK, deficitK, slackSum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [← add_div]
  congr 1
  ring

lemma slackSum_term_nonneg (r : ℕ) :
    0 ≤ ((floorPow r : ℚ) - (2 : ℚ) ^ r) / (3 : ℚ) ^ r := by
  apply div_nonneg _ (pow_nonneg (by norm_num) r)
  rw [sub_nonneg]
  have hle : ((2 ^ r : ℕ) : ℚ) ≤ (floorPow r : ℚ) :=
    Nat.cast_le.mpr (pow_two_le_floorPow r)
  simpa using hle

lemma slackSum_mono {s t : ℕ} (hst : s ≤ t) : slackSum s ≤ slackSum t :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hst)
    (fun r _ _ => slackSum_term_nonneg r)

/-- `Delta(s) = S(s) - m(s) - 36`, the total excess-plus-deficit forced by a
span-3 pattern triple at length `s` (n-a342ebb817 §1). -/
def delta (s : ℕ) : ℚ := slackSum s - 36

lemma delta_mono {s t : ℕ} (hst : s ≤ t) : delta s ≤ delta t := by
  unfold delta
  exact sub_le_sub_right (slackSum_mono hst) 36

/-- The attained-pattern prefix bound at depth `k` with constant `c`: every
admissible triple whose checksums are `S₀, S₀ + 2·step, S₀ + 3·step` has
prefix excess-plus-deficit at least `c`. The exact DP certificates of
n-a342ebb817 / n-e018cda0b1 enter through hypotheses of this shape. -/
def AttainedBound (k : ℕ) (c : ℚ) : Prop :=
  ∀ e0 e1 e2 : ℕ → ℕ, Admissible e0 → Admissible e1 → Admissible e2 →
    Sval k e1 = (Sval k e0 + 2 * stepVal k) % 2 ^ k →
    Sval k e2 = (Sval k e0 + 3 * stepVal k) % 2 ^ k →
    c ≤ excessK k e0 + deficitK k e2

/-- Conditional exclusion: a span-3 pattern triple at length `s` forces
total excess-plus-deficit `delta s` (hypothesis `htriple`, the slack
identity of n-a342ebb817 §1), while the prefix bound at depth `k ≤ s`
forces at least `c`; if `delta s < c` no such triple exists. -/
theorem no_pattern_triple {k s : ℕ} (hks : k ≤ s) {c : ℚ}
    (hbound : AttainedBound k c) (hdelta : delta s < c)
    {e0 e1 e2 : ℕ → ℕ} (h0 : Admissible e0) (h1 : Admissible e1)
    (h2 : Admissible e2)
    (hmid : Sval k e1 = (Sval k e0 + 2 * stepVal k) % 2 ^ k)
    (hout : Sval k e2 = (Sval k e0 + 3 * stepVal k) % 2 ^ k)
    (htriple : excessK s e0 + deficitK s e2 = delta s) : False := by
  have hpre := hbound e0 e1 e2 h0 h1 h2 hmid hout
  have hmono : excessK k e0 + deficitK k e2 ≤ excessK s e0 + deficitK s e2 :=
    add_le_add (excessK_mono h0 hks) (deficitK_mono h2 hks)
  rw [htriple] at hmono
  linarith

/-- The attained bound is strictly below the middle-attainment bound at
`k = 28`: the exact DP values of n-e018cda0b1, `2.428336972861` without the
middle class and `3.356681257958` with it, as exact rationals. -/
lemma outer_lt_middle28 :
    (2428336972861 / 10 ^ 12 : ℚ) < 3356681257958 / 10 ^ 12 := by norm_num

/-- Middle attainment at `k = 28`, conditional on the exact DP certificates
taken as statements (per the part goal): if the attained bound
`3.356681257958` holds at depth 28, and an outer pair attains
`2.428336972861` with the middle checksum unattained by any admissible
prefix, then the middle class is essential to the bound. -/
theorem middle_essential28
    (hbound : AttainedBound 28 (3356681257958 / 10 ^ 12 : ℚ))
    (houter : ∃ e0 e2 : ℕ → ℕ, Admissible e0 ∧ Admissible e2 ∧
      Sval 28 e2 = (Sval 28 e0 + 3 * stepVal 28) % 2 ^ 28 ∧
      excessK 28 e0 + deficitK 28 e2 = 2428336972861 / 10 ^ 12 ∧
      ∀ e1 : ℕ → ℕ, Admissible e1 →
        Sval 28 e1 ≠ (Sval 28 e0 + 2 * stepVal 28) % 2 ^ 28) :
    AttainedBound 28 (3356681257958 / 10 ^ 12 : ℚ) ∧
    ∃ e0 e2 : ℕ → ℕ, Admissible e0 ∧ Admissible e2 ∧
      Sval 28 e2 = (Sval 28 e0 + 3 * stepVal 28) % 2 ^ 28 ∧
      excessK 28 e0 + deficitK 28 e2 = 2428336972861 / 10 ^ 12 ∧
      ∀ e1 : ℕ → ℕ, Admissible e1 →
        Sval 28 e1 ≠ (Sval 28 e0 + 2 * stepVal 28) % 2 ^ 28 :=
  ⟨hbound, houter⟩

#print axioms Admissible.le_self
#print axioms excess_add_deficit
#print axioms no_pattern_triple
#print axioms middle_essential28

end CollatzConjecture.PrefixBoundBK
