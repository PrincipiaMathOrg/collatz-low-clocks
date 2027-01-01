import Mathlib

/-!
Common parity prefix of a `d`-pair under the shortcut Collatz map.

For `A = 3^d * (B + 1) - 1`, the difference `A - B = (3^d - 1) * (B + 1)`
has exact 2-adic valuation `k = v₂(3^d - 1) + v₂(B + 1)`.  While the two
orbits agree in parity, the difference is multiplied by `1` (even step) or
`3` (odd step) and halved, so its valuation drops by exactly one per step.
Hence the parities agree for `j < k` and first differ at `j = k`.
-/

namespace CommonParityPrefix

/-- The shortcut Collatz map. -/
def T (n : ℕ) : ℕ := if Even n then n / 2 else (3 * n + 1) / 2

theorem T_even {m : ℕ} : T (2 * m) = m := by
  unfold T
  rw [if_pos ⟨m, by ring⟩]
  omega

theorem T_odd {m : ℕ} : T (2 * m + 1) = 3 * m + 2 := by
  unfold T
  rw [if_neg (Nat.not_even_iff_odd.mpr ⟨m, rfl⟩)]
  omega

/-- One agreeing step: a gap of `2^(k+1) * u` with `u` odd becomes a gap of
`2^k * u'` with `u'` odd (`u' = u` on an even step, `u' = 3u` on an odd step). -/
theorem step_gap (k u x : ℕ) (hu : Odd u) :
    ∃ u', Odd u' ∧ T (x + 2 ^ (k + 1) * u) = T x + 2 ^ k * u' := by
  rcases Nat.even_or_odd x with ⟨m, hm⟩ | ⟨m, hm⟩
  · refine ⟨u, hu, ?_⟩
    have h1 : x + 2 ^ (k + 1) * u = 2 * (m + 2 ^ k * u) := by
      rw [hm]; ring
    have h2 : x = 2 * m := by rw [hm]; ring
    rw [h1, T_even, h2, T_even]
  · refine ⟨3 * u, by obtain ⟨t, ht⟩ := hu; exact ⟨3 * t + 1, by omega⟩, ?_⟩
    have h1 : x + 2 ^ (k + 1) * u = 2 * (m + 2 ^ k * u) + 1 := by
      rw [hm]; ring
    have h2 : x = 2 * m + 1 := hm
    rw [h1, T_odd, h2, T_odd]
    ring

/-- After `j ≤ k` steps a gap `2^k * u` (`u` odd) is a gap `2^(k-j) * u'`
with `u'` odd. -/
theorem iterate_gap : ∀ (j k u x : ℕ), j ≤ k → Odd u →
    ∃ u', Odd u' ∧ T^[j] (x + 2 ^ k * u) = T^[j] x + 2 ^ (k - j) * u' := by
  intro j
  induction j with
  | zero =>
      intro k u x _ hu
      exact ⟨u, hu, by simp⟩
  | succ j ih =>
      intro k u x hjk hu
      have hj : j < k := hjk
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      -- first step, then apply the induction hypothesis to the remaining gap
      obtain ⟨u₁, hu₁, hstep⟩ := step_gap k' u x hu
      have hsucc : ∀ y : ℕ, T^[j + 1] y = T^[j] (T y) := by
        intro y
        have h := Function.iterate_add_apply T j 1 y
        simpa using h
      rw [hsucc, hsucc, hstep]
      obtain ⟨u', hu', hrest⟩ := ih k' u₁ (T x) (by omega) hu₁
      refine ⟨u', hu', ?_⟩
      rw [hrest, show k' + 1 - (j + 1) = k' - j from by omega]

theorem padic_eq_mult {n : ℕ} (hn : n ≠ 0) :
    padicValNat 2 n = multiplicity 2 n := by
  unfold padicValNat
  simp [hn]

/-- Exact 2-adic factorisation: `n = 2^(padicValNat 2 n) * u` with `u` odd,
for `n ≠ 0`. -/
theorem factor_two (n : ℕ) (hn : n ≠ 0) :
    ∃ u, Odd u ∧ n = 2 ^ multiplicity 2 n * u := by
  refine ⟨n / 2 ^ multiplicity 2 n, ?_, ?_⟩
  · -- quotient is odd, else `2^(k+1) ∣ n`
    by_contra hodd
    rw [Nat.not_odd_iff_even] at hodd
    obtain ⟨w, hw⟩ := hodd
    have hdvd : 2 ^ multiplicity 2 n ∣ n := pow_multiplicity_dvd 2 n
    have hmul : n = 2 ^ multiplicity 2 n * (n / 2 ^ multiplicity 2 n) :=
      (Nat.mul_div_cancel' hdvd).symm
    have hdvd2 : 2 ^ (multiplicity 2 n + 1) ∣ n := by
      refine ⟨w, ?_⟩
      conv_lhs => rw [hmul, hw]
      rw [pow_succ]
      ring
    haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    have hle : multiplicity 2 n + 1 ≤ multiplicity 2 n := by
      rcases (multiplicity_dvd_iff (multiplicity 2 n + 1) n).mp hdvd2 with h0 | hle
      · exact absurd h0 hn
      · exact hle
    omega
  · exact (Nat.mul_div_cancel' (pow_multiplicity_dvd 2 n)).symm

/-- Uniqueness of the exact 2-adic factorisation. -/
theorem padicValNat_eq_of_factor {n k u : ℕ} (hn : n ≠ 0) (hu : Odd u)
    (h : n = 2 ^ k * u) : padicValNat 2 n = k := by
  rw [padic_eq_mult hn]
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    have hdvd : 2 ^ (k + 1) ∣ n :=
      (multiplicity_dvd_iff (k + 1) n).mpr (Or.inr hlt)
    obtain ⟨w, hw⟩ := hdvd
    rw [h] at hw
    have : u = 2 * w := by
      have hpos : 0 < 2 ^ k := pow_pos (by norm_num) k
      apply Nat.mul_left_cancel hpos
      calc 2 ^ k * u = 2 ^ (k + 1) * w := hw
        _ = 2 ^ k * (2 * w) := by ring
    obtain ⟨t, ht⟩ := hu
    omega
  · have hdvd : 2 ^ k ∣ n := ⟨u, h⟩
    haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    rcases (multiplicity_dvd_iff k n).mp hdvd with h0 | hle
    · exact absurd h0 hn
    · exact hle

/-- `3^m % 8 = 3` for odd `m`, and `= 1` for even `m`. -/
theorem three_pow_mod_eight_odd {m : ℕ} (hm : Odd m) : 3 ^ m % 8 = 3 := by
  obtain ⟨t, rfl⟩ := hm
  have h : 3 ^ (2 * t + 1) = 3 * 9 ^ t := by
    rw [pow_succ, pow_mul]
    ring
  rw [h]
  have h9 : 9 ^ t % 8 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  omega

theorem three_pow_mod_eight_even {m : ℕ} (hm : Even m) : 3 ^ m % 8 = 1 := by
  obtain ⟨t, rfl⟩ := hm
  have h : 3 ^ (t + t) = 9 ^ t := by
    rw [pow_add, ← mul_pow]
    norm_num
  rw [h, Nat.pow_mod]
  norm_num

/-- For odd `m`: `3^m - 1 = 2 * u` with `u` odd. -/
theorem three_pow_sub_one_odd {m : ℕ} (hm : Odd m) :
    ∃ u, Odd u ∧ 3 ^ m - 1 = 2 * u := by
  have hmod := three_pow_mod_eight_odd hm
  obtain ⟨t, ht⟩ : ∃ t, 3 ^ m = 8 * t + 3 := ⟨3 ^ m / 8, by omega⟩
  exact ⟨4 * t + 1, ⟨2 * t, by ring⟩, by rw [ht]; omega⟩

/-- For odd `m`: `3^m + 1 = 4 * u` with `u` odd. -/
theorem three_pow_add_one_odd {m : ℕ} (hm : Odd m) :
    ∃ u, Odd u ∧ 3 ^ m + 1 = 4 * u := by
  have hmod := three_pow_mod_eight_odd hm
  obtain ⟨t, ht⟩ : ∃ t, 3 ^ m = 8 * t + 3 := ⟨3 ^ m / 8, by omega⟩
  exact ⟨2 * t + 1, ⟨t, by ring⟩, by rw [ht]; ring⟩

/-- For even `m`: `3^m + 1 = 2 * u` with `u` odd. -/
theorem three_pow_add_one_even {m : ℕ} (hm : Even m) :
    ∃ u, Odd u ∧ 3 ^ m + 1 = 2 * u := by
  have hmod := three_pow_mod_eight_even hm
  obtain ⟨t, ht⟩ : ∃ t, 3 ^ m = 8 * t + 1 := ⟨3 ^ m / 8, by omega⟩
  exact ⟨4 * t + 1, ⟨2 * t, by ring⟩, by rw [ht]; ring⟩

/-- Exact factorisation of `3^(2^t * m) - 1` for odd `m`:
valuation `1` if `t = 0`, else `t + 2`. -/
theorem three_pow_sub_one_factor : ∀ (t m : ℕ), Odd m →
    ∃ u, Odd u ∧ 3 ^ (2 ^ t * m) - 1 = 2 ^ (if t = 0 then 1 else t + 2) * u := by
  intro t
  induction t with
  | zero =>
      intro m hm
      obtain ⟨u, hu, h⟩ := three_pow_sub_one_odd hm
      exact ⟨u, hu, by simpa using h⟩
  | succ t ih =>
      intro m hm
      obtain ⟨u, hu, h⟩ := ih m hm
      -- `3^(2^(t+1) m) - 1 = (3^(2^t m) - 1) * (3^(2^t m) + 1)`
      have hsq : 3 ^ (2 ^ (t + 1) * m) - 1
          = (3 ^ (2 ^ t * m) - 1) * (3 ^ (2 ^ t * m) + 1) := by
        have hpos : 1 ≤ 3 ^ (2 ^ t * m) := Nat.one_le_pow _ 3 (by norm_num)
        have hexp : 2 ^ (t + 1) * m = (2 ^ t * m) * 2 := by ring
        rw [hexp, pow_mul]
        obtain ⟨y, hy⟩ : ∃ y, 3 ^ (2 ^ t * m) = y + 1 :=
          ⟨3 ^ (2 ^ t * m) - 1, by omega⟩
        rw [hy]
        have h2 : (y + 1) ^ 2 = y * (y + 2) + 1 := by ring
        simp only [Nat.add_sub_cancel, show y + 1 + 1 = y + 2 from by ring]
        omega
      by_cases ht : t = 0
      · subst ht
        obtain ⟨v, hv, hv'⟩ := three_pow_add_one_odd hm
        refine ⟨u * v, hu.mul hv, ?_⟩
        rw [hsq]
        simp only [pow_zero, one_mul] at h ⊢
        rw [h, hv']
        simp
        ring
      · obtain ⟨v, hv, hv'⟩ := three_pow_add_one_even (m := 2 ^ t * m) (by
          obtain ⟨t', ht'⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
          rw [ht']
          exact ⟨2 ^ t' * m, by ring⟩)
        refine ⟨u * v, hu.mul hv, ?_⟩
        rw [hsq, h, hv']
        have h1 : ¬ (t + 1 = 0) := by omega
        have h2 : ¬ (t = 0) := ht
        rw [if_neg h1, if_neg h2]
        ring

/-- Corollary: `v₂(3^d - 1) = 1` for odd `d`, and `= v₂(d) + 2` for even `d ≥ 1`. -/
theorem padicValNat_three_pow_sub_one_odd {d : ℕ} (hd : Odd d) :
    padicValNat 2 (3 ^ d - 1) = 1 := by
  obtain ⟨u, hu, h⟩ := three_pow_sub_one_odd hd
  have hne : 3 ^ d - 1 ≠ 0 := by
    have : 3 ^ 1 ≤ 3 ^ d := Nat.pow_le_pow_right (by norm_num) (by
      obtain ⟨t, ht⟩ := hd; omega)
    omega
  exact padicValNat_eq_of_factor hne hu (by rw [h]; norm_num)

theorem padicValNat_three_pow_sub_one_even {d : ℕ} (hd : Even d) (hd1 : 1 ≤ d) :
    padicValNat 2 (3 ^ d - 1) = padicValNat 2 d + 2 := by
  set t := padicValNat 2 d with htdef
  obtain ⟨m, hm, hdm⟩ := factor_two d (by omega)
  have ht_eq : t = multiplicity 2 d := padic_eq_mult (by omega)
  have hdm : d = 2 ^ t * m := by rw [ht_eq]; exact hdm
  -- `d = 2^t * m` with `t = padicValNat 2 d ≥ 1` since `d` is even
  have ht : t ≠ 0 := by
    intro h0
    rw [h0] at hdm
    simp at hdm
    rw [hdm] at hd
    exact Nat.not_even_iff_odd.mpr hm hd
  obtain ⟨u, hu, h⟩ := three_pow_sub_one_factor t m hm
  have hne : 3 ^ d - 1 ≠ 0 := by
    have : 3 ^ 1 ≤ 3 ^ d := Nat.pow_le_pow_right (by norm_num) hd1
    omega
  rw [if_neg ht] at h
  have hne' : 3 ^ (2 ^ t * m) - 1 ≠ 0 := by
    rw [← hdm]; exact hne
  rw [hdm]
  exact padicValNat_eq_of_factor hne' hu h

/-- Main theorem: the common parity prefix of `A = 3^d (B+1) - 1` and `B`
under the shortcut map has length exactly
`k = v₂(3^d - 1) + v₂(B + 1)`: parities agree for `j < k` and differ at `k`. -/
theorem common_parity_prefix {B d : ℕ} (hd : 1 ≤ d) :
    let A := 3 ^ d * (B + 1) - 1
    let k := padicValNat 2 (3 ^ d - 1) + padicValNat 2 (B + 1)
    (∀ j < k, T^[j] A % 2 = T^[j] B % 2) ∧ T^[k] A % 2 ≠ T^[k] B % 2 := by
  intro A k
  have hne1 : 3 ^ d - 1 ≠ 0 := by
    have : 3 ^ 1 ≤ 3 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    omega
  obtain ⟨u₁, hu₁, h₁⟩ := factor_two (3 ^ d - 1) hne1
  obtain ⟨u₂, hu₂, h₂⟩ := factor_two (B + 1) (by omega)
  -- `A = B + 2^k * (u₁ * u₂)` with `u₁ * u₂` odd
  have hA : A = B + 2 ^ k * (u₁ * u₂) := by
    have h3 : 3 ^ d = (3 ^ d - 1) + 1 := by omega
    show 3 ^ d * (B + 1) - 1 = B + 2 ^ k * (u₁ * u₂)
    rw [h₁] at h3
    have hprod : (3 ^ d - 1) * (B + 1) = 2 ^ k * (u₁ * u₂) := by
      rw [h₁, h₂]
      show 2 ^ multiplicity 2 (3 ^ d - 1) * u₁ * (2 ^ multiplicity 2 (B + 1) * u₂)
          = 2 ^ k * (u₁ * u₂)
      have hk : k = multiplicity 2 (3 ^ d - 1) + multiplicity 2 (B + 1) := by
        rw [show k = padicValNat 2 (3 ^ d - 1) + padicValNat 2 (B + 1) from rfl,
          padic_eq_mult hne1, padic_eq_mult (by omega : B + 1 ≠ 0)]
      rw [hk, pow_add]
      ring
    have hexp : 3 ^ d * (B + 1) = B + 1 + (3 ^ d - 1) * (B + 1) := by
      have hpos : 1 ≤ 3 ^ d := Nat.one_le_pow d 3 (by norm_num)
      obtain ⟨y, hy⟩ : ∃ y, 3 ^ d = y + 1 := ⟨3 ^ d - 1, by omega⟩
      rw [hy]
      simp only [Nat.add_sub_cancel]
      ring
    omega
  constructor
  · intro j hj
    obtain ⟨u', hu', hgap⟩ := iterate_gap j k (u₁ * u₂) B (by omega) (hu₁.mul hu₂)
    rw [hA, hgap]
    obtain ⟨t, ht⟩ : ∃ t, k - j = t + 1 := ⟨k - j - 1, by omega⟩
    rw [ht]
    have : (T^[j] B + 2 ^ (t + 1) * u') % 2 = T^[j] B % 2 := by
      rw [pow_succ, show 2 ^ t * 2 * u' = 2 * (2 ^ t * u') from by ring,
        Nat.add_mul_mod_self_left]
    exact this
  · obtain ⟨u', hu', hgap⟩ := iterate_gap k k (u₁ * u₂) B le_rfl (hu₁.mul hu₂)
    rw [hA, hgap]
    simp only [Nat.sub_self, pow_zero, one_mul]
    obtain ⟨t, ht⟩ := hu'
    omega

#print axioms common_parity_prefix
#print axioms padicValNat_three_pow_sub_one_odd
#print axioms padicValNat_three_pow_sub_one_even

end CommonParityPrefix
