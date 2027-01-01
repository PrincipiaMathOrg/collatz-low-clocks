import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
Doubling-ray sibling telescoping (part lean-862d4feab127, note
n-c5178fb2d2). Standard Collatz map `T n = n/2` (even), `3n+1` (odd).

Proved here, standalone:
* children of `a` are exactly `2a`, plus `(a-1)/3` iff `a % 6 = 4`;
* on the ray `a_k = 2^k` (`a_0 = 1`), a sibling exists iff `k` is
  even and `k ≥ 2`, namely `s_k = (2^k - 1)/3`, and `3 ∣ s_k` iff
  `k % 6 = 0` (those siblings are the exactly-massless class in the
  note; masslessness itself is not formalized here);
* abstract telescoping: if `δa k ≥ δa (k+1) + δs k` with `δs ≥ 0`,
  then `∑ k < K, δs k ≤ δa 0 - δa K`, hence `≤ 1 - c` when
  `δa 0 ≤ 1` and `δa K ≥ c` (mass-retaining ray);
* a polynomial lower bound along the exponential ray is summable
  (geometric), so it cannot contradict the telescoping cap:
  `∑' k, c / 2^k` and `∑' k, c / (2^k)^m` (`m ≥ 1`) are summable.
  The note's general `α > 0` case is the same geometric mechanism
  with ratio `2^(-α)`; the integer-exponent and critical `α = 1`
  cases are formalized here.

Not proved: Mazur positivity/rate, `δ` values, UD along the ray.
-/

namespace CollatzConjecture.DoublingRaySiblingTelescope

/-- Standard Collatz map. -/
def T (n : ℕ) : ℕ := if Even n then n / 2 else 3 * n + 1

/-- Children of `a` under `T`: exactly `2a`, plus `(a-1)/3` iff
`a % 6 = 4`. -/
theorem children_iff {x a : ℕ} :
    T x = a ↔ x = 2 * a ∨ (a % 6 = 4 ∧ x = (a - 1) / 3) := by
  constructor
  · intro h
    by_cases hx : Even x
    · left
      unfold T at h
      rw [if_pos hx] at h
      obtain ⟨k, hk⟩ := hx
      omega
    · right
      unfold T at h
      rw [if_neg hx] at h
      have hx2 : x % 2 = 1 := by
        rw [Nat.even_iff] at hx
        omega
      constructor <;> omega
  · rintro (rfl | ⟨ha, rfl⟩)
    · unfold T
      rw [if_pos ⟨a, by ring⟩]
      omega
    · have hodd : ¬ Even ((a - 1) / 3) := by
        rintro ⟨k, hk⟩
        omega
      unfold T
      rw [if_neg hodd]
      omega

/-- `4^n % 6 = 4` for `n ≥ 1` (4 is idempotent mod 6). -/
theorem pow_four_mod_six : ∀ n : ℕ, 1 ≤ n → 4 ^ n % 6 = 4 := by
  intro n hn
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction n' with
  | zero => norm_num
  | succ n' ih =>
      have h : (4 : ℕ) ^ (n' + 1 + 1) = 4 * 4 ^ (n' + 1) := by ring
      rw [h, Nat.mul_mod, ih]
      norm_num

/-- `2^(m+m) = 4^m`. -/
theorem two_pow_add_self (m : ℕ) : (2 : ℕ) ^ (m + m) = 4 ^ m := by
  rw [pow_add, ← mul_pow]
  norm_num

/-- Ray `a_k = 2^k`: sibling exists iff `k` even, `k ≥ 2`. -/
theorem ray_one_sibling_iff {k : ℕ} :
    (∃ s, T s = 2 ^ k ∧ s ≠ 2 * 2 ^ k) ↔ (Even k ∧ 2 ≤ k) := by
  constructor
  · rintro ⟨s, hs, hne⟩
    rw [children_iff] at hs
    rcases hs with rfl | ⟨hmod, rfl⟩
    · exact absurd rfl hne
    · -- 2^k % 6 = 4 forces k even and k ≥ 2
      have hk : 2 ≤ k := by
        by_contra hlt
        interval_cases k <;> simp_all
      refine ⟨?_, hk⟩
      -- 2^k ≡ 4 [MOD 6], k ≥ 2: parity of k via mod 3
      have h3 : (2 : ℕ) ^ k % 3 = 1 := by omega
      by_contra hodd
      rw [Nat.not_even_iff_odd] at hodd
      obtain ⟨m, hm⟩ := hodd
      rw [hm, pow_succ, pow_mul] at h3
      simp [Nat.mul_mod, Nat.pow_mod] at h3
  · rintro ⟨⟨m, hm⟩, hk⟩
    refine ⟨(2 ^ k - 1) / 3, ?_, ?_⟩
    · rw [children_iff]
      right
      constructor
      · have hm1 : 1 ≤ m := by omega
        rw [hm, two_pow_add_self]
        exact pow_four_mod_six m hm1
      · rfl
    · intro hcontra
      have h1 : (2 : ℕ) ^ k ≥ 4 := by
        calc (2 : ℕ) ^ k ≥ 2 ^ 2 :=
              Nat.pow_le_pow_right (by norm_num) hk
          _ = 4 := by norm_num
      omega

/-- For even `k ≥ 2`, the sibling `s_k = (2^k - 1)/3` is divisible
by `3` iff `k % 6 = 0`. -/
theorem ray_one_sibling_dvd_three {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k) :
    3 ∣ (2 ^ k - 1) / 3 ↔ k % 6 = 0 := by
  obtain ⟨m, hm⟩ := hk
  have hm1 : 1 ≤ m := by omega
  -- 2^k = 4^m; work mod 9: 4^m % 9 cycles 4,7,1 with period 3 in m,
  -- and k % 6 = 0 iff m % 3 = 0.
  have hpow : (2 : ℕ) ^ k = 4 ^ m := by
    rw [hm, two_pow_add_self]
  constructor
  · intro hdvd
    obtain ⟨t, ht⟩ := hdvd
    have hmod6 : (2 : ℕ) ^ k % 6 = 4 := by
      rw [hpow]
      exact pow_four_mod_six m hm1
    have hpos4 : 4 ≤ 2 ^ k := by
      calc (4 : ℕ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
    have hdvd3 : 3 ∣ 2 ^ k - 1 :=
      Nat.dvd_of_mod_eq_zero (by omega : (2 ^ k - 1) % 3 = 0)
    have h9 : (4 : ℕ) ^ m % 9 = 1 := by
      rw [← hpow]
      have hcancel := Nat.div_mul_cancel hdvd3
      omega
    -- 4^m ≡ 1 [MOD 9] forces 3 ∣ m
    have : m % 3 = 0 := by
      have hmod : (4 : ℕ) ^ m % 9 = 4 ^ (m % 3) % 9 := by
        conv_lhs => rw [← Nat.div_add_mod m 3]
        rw [pow_add, pow_mul]
        simp [Nat.mul_mod, Nat.pow_mod]
      rw [hmod] at h9
      have : m % 3 < 3 := Nat.mod_lt _ (by norm_num)
      interval_cases h : m % 3 <;> simp_all
    omega
  · intro hk6
    have hm3 : m % 3 = 0 := by omega
    obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hm3
    refine ⟨(4 ^ m - 1) / 9, ?_⟩
    rw [hpow, ht, pow_mul]
    have h64 : ((4 : ℕ) ^ 3) ^ t % 9 = 1 := by
      norm_num [Nat.pow_mod]
    have hpos : 1 ≤ ((4 : ℕ) ^ 3) ^ t := Nat.one_le_pow _ _ (by norm_num)
    obtain ⟨u, hu⟩ : 9 ∣ ((4 : ℕ) ^ 3) ^ t - 1 :=
      Nat.dvd_of_mod_eq_zero (by omega)
    rw [hu]
    omega

/-- Abstract sibling telescoping: if ray masses dominate sibling
masses step by step, total sibling mass up to `K` is at most the
drop in ray mass. -/
theorem telescope_le {δa δs : ℕ → ℝ}
    (hstep : ∀ k, δa (k + 1) + δs k ≤ δa k) (K : ℕ) :
    ∑ k ∈ Finset.range K, δs k ≤ δa 0 - δa K := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [Finset.sum_range_succ]
      have h := hstep K
      linarith

/-- Mass-retaining form: ray mass starting at most `1` and staying
at least `c` caps total sibling mass at `1 - c`. -/
theorem telescope_le_one_sub {δa δs : ℕ → ℝ}
    (hstep : ∀ k, δa (k + 1) + δs k ≤ δa k)
    (h0 : δa 0 ≤ 1) {c : ℝ} (K : ℕ) (hK : c ≤ δa K) :
    ∑ k ∈ Finset.range K, δs k ≤ 1 - c := by
  have h := telescope_le hstep K
  linarith

/-- Critical polynomial lower bound along the exponential ray is
summable: `∑' k, c / 2^k` converges, so such a lower bound on
sibling masses cannot contradict the telescoping cap. -/
theorem summable_c_div_two_pow (c : ℝ) :
    Summable (fun k => c / (2 : ℝ) ^ k) := by
  have h : (fun k => c / (2 : ℝ) ^ k) = fun k => c * (1 / 2) ^ k := by
    funext k
    rw [div_eq_mul_inv, ← inv_pow]
    ring_nf
  rw [h]
  exact Summable.mul_left c (summable_geometric_of_lt_one (by norm_num) (by norm_num))

/-- Integer-exponent polynomial lower bounds along the ray are
likewise summable for every `m ≥ 1`. -/
theorem summable_c_div_pow_pow (c : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    Summable (fun k => c / ((2 : ℝ) ^ k) ^ m) := by
  have h : (fun k => c / ((2 : ℝ) ^ k) ^ m)
      = fun k => c * ((1 / 2) ^ m) ^ k := by
    funext k
    rw [div_eq_iff (by positivity : ((2 : ℝ) ^ k) ^ m ≠ 0)]
    have hprod : ((1 / 2 : ℝ) ^ m) ^ k * ((2 : ℝ) ^ k) ^ m = 1 := by
      rw [← pow_mul, ← pow_mul, mul_comm k m, ← mul_pow]
      norm_num
    rw [mul_assoc, hprod, mul_one]
  rw [h]
  apply Summable.mul_left
  apply summable_geometric_of_lt_one
  · positivity
  · have : (1 / 2 : ℝ) ^ m ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ m ≤ (1 / 2) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
        _ = 1 / 2 := by norm_num
    linarith

end CollatzConjecture.DoublingRaySiblingTelescope
