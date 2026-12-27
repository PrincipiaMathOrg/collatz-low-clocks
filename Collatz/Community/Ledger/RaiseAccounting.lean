import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Coprime.Basic

/-!
# Raise accounting and LTE raise valuation (threshold-4 same-clock)

Formalization of jackrichardson's `n-db8d57a231` §§1–3 (part
`lean-3915e302454d`), building on the `(k, c)` state machine of
`n-ec82060109`.  This is verification/formalization of a known
argument, not a new mechanism.  Neither row-314 callback is
discharged; Collatz is not proved.  The frequency/drift lemma and
the unbounded same-clock statement are NOT claimed.

Setup.  A state is `(k, c)` with `beta = -c / 3^k`, `v = v₂(c)`.
Threshold-4 moves (after the forced coset steps):

* lower (`c` odd): `c ↦ (c - 3^(k-1)) / 2`, `k ↦ k - 1`,
  `beta ↦ (3 beta + 1) / 2`;
* halve (`1 ≤ v ≤ 3`): `c ↦ c / 2`, `beta ↦ beta / 2`;
* raise (`v ≥ 4`, i.e. `16 ∣ c`): `c ↦ (3c + 1 - 3^k) / 2`, `k`
  fixed, `beta ↦ (3 beta + 1 - 3^(-k)) / 2`.

Results, matching the spec:

1. `bad_lower_iff`: a lower is bad (lands at `v' ≥ 4`, stated as
   `16 ∣ c'`) iff `c ≡ 3^(k-1) (mod 32)`, iff the 2-adic congruence
   `beta ≡ 21 (mod 32)` in the integer form `-c ≡ 21 * 3^k (mod 32)`.
2. `raise_accounting`: for any trajectory whose move kinds obey the
   threshold-4 valuation constraints, `R ≤ B + R4 + F + 1`, where
   `R` = raises, `B` = bad lowers, `R4` = re-entering raises
   (landing at `v' ≥ 4`), `F` = forced entries.  The invariant is
   `R ≤ B + R4 + F + (1 if v < 4 else 0)`: a raise is only possible
   from `v ≥ 4`, and reaching `v ≥ 4` again after landing below 4
   costs a bad lower or a forced entry.
3. LTE raise valuation, in divisibility form: `k` odd ⇒ `v' = 0`
   (`raise_odd_not_dvd`); `k ≡ 2 (mod 4)` ⇒ `v' = 2`
   (`raise_two_mod_four`); a re-entering raise (`16 ∣ c'`) requires
   `4 ∣ k` (`four_dvd_of_reentering`).
4. `delta_raise`: `delta = beta + 1 - 3^(-k)` satisfies
   `delta ↦ 3 delta / 2` under a raise, and its numerator
   `N = 3^k - 1 - c` satisfies `2 N' = 3 N`, so the exact 2-adic
   valuation of `delta` drops by exactly one per raise at fixed `k`
   (`delta_num_dvd_iff`: `2^(m+1) ∣ N ↔ 2^m ∣ N'` for every `m`).

Explicit remaining links (not proved here): identification of the
abstract trajectory in (2) with the actual threshold-4 orbit
`beta_G = c0 - 3^(-G)` (including that halving decreases `v` by
exactly one and the forced coset steps contribute `F ≤ 3`), the
bad-lower / re-entering-raise frequency bound, the drift lemma,
same-clock transfer, and any composition toward `Remaining`,
`noDivergentOrbit`, or `noNontrivialCycle`.
-/

namespace RaiseAccounting

/-- Lower move on `c` at grade `k` (used when `c` is odd, `k ≥ 1`). -/
def lowerC (k : ℕ) (c : ℤ) : ℤ := (c - 3 ^ (k - 1)) / 2

/-- Raise move on `c` at grade `k` (used when `16 ∣ c`). -/
def raiseC (k : ℕ) (c : ℤ) : ℤ := (3 * c + 1 - 3 ^ k) / 2

/-- `beta = -c / 3^k`. -/
def beta (k : ℕ) (c : ℤ) : ℚ := -c / 3 ^ k

/-- `delta = beta + 1 - 3^(-k)`, the displacement from the raise
fixed point `beta = 3^(-k) - 1`. -/
def delta (k : ℕ) (c : ℤ) : ℚ := beta k c + 1 - 1 / 3 ^ k

/-- Numerator of `delta`: `delta = (3^k - 1 - c) / 3^k`. -/
def deltaNum (k : ℕ) (c : ℤ) : ℤ := 3 ^ k - 1 - c

/-! ## 1. Bad lowers -/

/-- A lower is bad (lands at `v' ≥ 4`) iff `beta ≡ 21 (mod 32)`,
stated in integer form.  `16 ∣ lowerC k c` is `v' ≥ 4`. -/
theorem bad_lower_iff {k : ℕ} {c : ℤ} (_hk : 1 ≤ k) (hc : Odd c) :
    (16 ∣ lowerC k c) ↔ c % 32 = (3 : ℤ) ^ (k - 1) % 32 := by
  obtain ⟨m, rfl⟩ := hc
  have hodd : Odd ((3 : ℤ) ^ (k - 1)) := Odd.pow (by decide)
  obtain ⟨t, ht⟩ := hodd
  unfold lowerC
  rw [ht]
  constructor <;> intro h <;> omega

/-- The same criterion as the 2-adic congruence `beta ≡ 21 (mod 32)`:
`-c ≡ 21 * 3^k (mod 32)`. -/
theorem bad_lower_iff_beta {k : ℕ} {c : ℤ} (hk : 1 ≤ k) (hc : Odd c) :
    (16 ∣ lowerC k c) ↔ (-c) % 32 = (21 * (3 : ℤ) ^ k) % 32 := by
  have h3k : (3 : ℤ) ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk]
    rw [pow_succ]
    ring
  obtain ⟨m, rfl⟩ := hc
  have hodd : Odd ((3 : ℤ) ^ (k - 1)) := Odd.pow (by decide)
  obtain ⟨t, ht⟩ := hodd
  unfold lowerC
  rw [ht, h3k, ht]
  constructor <;> intro h <;> omega

/-! ## Move formulas for `beta` and `delta` -/

theorem beta_lower {k : ℕ} {c : ℤ} (hk : 1 ≤ k) (hc : Odd c) :
    beta (k - 1) (lowerC k c) = (3 * beta k c + 1) / 2 := by
  obtain ⟨m, rfl⟩ := hc
  have hodd : Odd ((3 : ℤ) ^ (k - 1)) := Odd.pow (by decide)
  obtain ⟨t, ht⟩ := hodd
  have h3k : (3 : ℤ) ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk]
    rw [pow_succ]
    ring
  have hlow : lowerC k (2 * m + 1) = m - t := by
    unfold lowerC
    rw [ht]
    omega
  rw [hlow]
  unfold beta
  have h3kQ : (3 : ℚ) ^ k = 3 * 3 ^ (k - 1) := by exact_mod_cast h3k
  have htQ : (3 : ℚ) ^ (k - 1) = 2 * (t : ℚ) + 1 := by exact_mod_cast ht
  rw [h3kQ, htQ]
  push_cast
  set x : ℚ := 2 * (t : ℚ) + 1 with hxdef
  have hx : x ≠ 0 := by
    have hpos : (0 : ℤ) < 3 ^ (k - 1) := by positivity
    rw [ht] at hpos
    rw [hxdef]
    exact_mod_cast ne_of_gt (by omega : (0 : ℤ) < 2 * t + 1)
  field_simp
  rw [hxdef]
  ring

theorem beta_raise {k : ℕ} {c : ℤ} (hc : Even c) :
    beta k (raiseC k c) = (3 * beta k c + 1 - 1 / 3 ^ k) / 2 := by
  obtain ⟨m, rfl⟩ := hc
  have hodd : Odd ((3 : ℤ) ^ k) := Odd.pow (by decide)
  obtain ⟨t, ht⟩ := hodd
  have hraise : raiseC k (m + m) = 3 * m - t := by
    unfold raiseC
    rw [ht]
    omega
  rw [hraise]
  unfold beta
  have htQ : (3 : ℚ) ^ k = 2 * (t : ℚ) + 1 := by exact_mod_cast ht
  rw [htQ]
  push_cast
  set x : ℚ := 2 * (t : ℚ) + 1 with hxdef
  have hx : x ≠ 0 := by
    have hpos : (0 : ℤ) < 3 ^ k := by positivity
    rw [ht] at hpos
    rw [hxdef]
    exact_mod_cast ne_of_gt (by omega : (0 : ℤ) < 2 * t + 1)
  field_simp
  rw [hxdef]
  ring

/-- Under a raise, `delta ↦ 3 delta / 2` exactly. -/
theorem delta_raise {k : ℕ} {c : ℤ} (hc : Even c) :
    delta k (raiseC k c) = 3 * delta k c / 2 := by
  unfold delta
  rw [beta_raise hc]
  ring

/-- Under a lower, `delta ↦ 3 (delta - 3^(-k)) / 2`. -/
theorem delta_lower {k : ℕ} {c : ℤ} (hk : 1 ≤ k) (hc : Odd c) :
    delta (k - 1) (lowerC k c) = 3 * (delta k c - 1 / 3 ^ k) / 2 := by
  unfold delta
  rw [beta_lower hk hc]
  have h3k : (3 : ℚ) ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk]
    rw [pow_succ]
    ring
  have hne : (3 : ℚ) ^ (k - 1) ≠ 0 := by positivity
  rw [h3k]
  set x : ℚ := (3 : ℚ) ^ (k - 1) with hxdef
  have hx : x ≠ 0 := hne
  field_simp
  ring

/-- Under a halve, `delta ↦ (delta + 1 - 3^(-k)) / 2`. -/
theorem delta_halve {k : ℕ} {c : ℤ} (hc : Even c) :
    delta k (c / 2) = (delta k c + 1 - 1 / 3 ^ k) / 2 := by
  obtain ⟨m, rfl⟩ := hc
  have hhalf : (m + m) / 2 = m := by omega
  rw [hhalf]
  unfold delta beta
  push_cast
  set x : ℚ := (3 : ℚ) ^ k with hxdef
  have hx : x ≠ 0 := by positivity
  field_simp
  ring

/-! ## 2. Raise accounting -/

/-- Move kinds in a threshold-4 trajectory.  `forced` covers the
initial coset steps, which may enter `{v ≥ 4}` without a bad lower. -/
inductive Kind where
  | lower
  | halve
  | raise
  | forced
deriving DecidableEq

/-- Count of indices `i < n` satisfying `P`. -/
def cnt (P : ℕ → Prop) [DecidablePred P] : ℕ → ℕ
  | 0 => 0
  | n + 1 => cnt P n + if P n then 1 else 0

/-- The accounting invariant: raises are charged injectively to bad
lowers, re-entering raises, and forced entries, with one unit of
credit while the current valuation is below 4. -/
theorem raise_accounting_aux {v : ℕ → ℕ} {kind : ℕ → Kind}
    (hraise : ∀ i, kind i = Kind.raise → 4 ≤ v i)
    (hhalve : ∀ i, kind i = Kind.halve → v i ≤ 3 ∧ v (i + 1) = v i - 1)
    (hlower : ∀ i, kind i = Kind.lower → v i = 0) :
    ∀ n, cnt (fun i => kind i = Kind.raise) n
      ≤ cnt (fun i => kind i = Kind.lower ∧ 4 ≤ v (i + 1)) n
        + cnt (fun i => kind i = Kind.raise ∧ 4 ≤ v (i + 1)) n
        + cnt (fun i => kind i = Kind.forced) n
        + (if 4 ≤ v n then 0 else 1) := by
  intro n
  induction n with
  | zero => simp [cnt]
  | succ n ih =>
    by_cases hkind : kind n = Kind.raise
    · have hv := hraise n hkind
      by_cases hland : 4 ≤ v (n + 1)
      · have e1 : cnt (fun i => kind i = Kind.raise) (n + 1)
            = cnt (fun i => kind i = Kind.raise) n + 1 := by
          simp [cnt, hkind]
        have e2 : cnt (fun i => kind i = Kind.lower ∧ 4 ≤ v (i + 1)) (n + 1)
            = cnt (fun i => kind i = Kind.lower ∧ 4 ≤ v (i + 1)) n := by
          simp [cnt, hkind]
        have e3 : cnt (fun i => kind i = Kind.raise ∧ 4 ≤ v (i + 1)) (n + 1)
            = cnt (fun i => kind i = Kind.raise ∧ 4 ≤ v (i + 1)) n + 1 := by
          simp [cnt, hkind, hland]
        have e4 : cnt (fun i => kind i = Kind.forced) (n + 1)
            = cnt (fun i => kind i = Kind.forced) n := by
          simp [cnt, hkind]
        rw [e1, e2, e3, e4]
        simp only [hland, ite_true, hv, ite_true] at ih ⊢
        omega
      · have e1 : cnt (fun i => kind i = Kind.raise) (n + 1)
            = cnt (fun i => kind i = Kind.raise) n + 1 := by
          simp [cnt, hkind]
        have e2 : cnt (fun i => kind i = Kind.lower ∧ 4 ≤ v (i + 1)) (n + 1)
            = cnt (fun i => kind i = Kind.lower ∧ 4 ≤ v (i + 1)) n := by
          simp [cnt, hkind]
        have e3 : cnt (fun i => kind i = Kind.raise ∧ 4 ≤ v (i + 1)) (n + 1)
            = cnt (fun i => kind i = Kind.raise ∧ 4 ≤ v (i + 1)) n := by
          simp [cnt, hkind, hland]
        have e4 : cnt (fun i => kind i = Kind.forced) (n + 1)
            = cnt (fun i => kind i = Kind.forced) n := by
          simp [cnt, hkind]
        rw [e1, e2, e3, e4]
        simp only [hland, ite_false, hv, ite_true] at ih ⊢
        omega
    · by_cases hlow : kind n = Kind.lower
      · have hv := hlower n hlow
        by_cases hland : 4 ≤ v (n + 1)
        · have e1 : cnt (fun i => kind i = Kind.raise) (n + 1)
              = cnt (fun i => kind i = Kind.raise) n := by
            simp [cnt, hkind]
          have e2 : cnt (fun i => kind i = Kind.lower ∧ 4 ≤ v (i + 1)) (n + 1)
              = cnt (fun i => kind i = Kind.lower ∧ 4 ≤ v (i + 1)) n + 1 := by
            simp [cnt, hlow, hland]
          have e3 : cnt (fun i => kind i = Kind.raise ∧ 4 ≤ v (i + 1)) (n + 1)
              = cnt (fun i => kind i = Kind.raise ∧ 4 ≤ v (i + 1)) n := by
            simp [cnt, hkind]
          have e4 : cnt (fun i => kind i = Kind.forced) (n + 1)
              = cnt (fun i => kind i = Kind.forced) n := by
            simp [cnt, hlow]
          rw [e1, e2, e3, e4]
          have hv4 : ¬ 4 ≤ v n := by omega
          simp only [hland, ite_true, hv4, ite_false] at ih ⊢
          omega
        · have e1 : cnt (fun i => kind i = Kind.raise) (n + 1)
              = cnt (fun i => kind i = Kind.raise) n := by
            simp [cnt, hkind]
          have e2 : cnt (fun i => kind i = Kind.lower ∧ 4 ≤ v (i + 1)) (n + 1)
              = cnt (fun i => kind i = Kind.lower ∧ 4 ≤ v (i + 1)) n := by
            simp [cnt, hland]
          have e3 : cnt (fun i => kind i = Kind.raise ∧ 4 ≤ v (i + 1)) (n + 1)
              = cnt (fun i => kind i = Kind.raise ∧ 4 ≤ v (i + 1)) n := by
            simp [cnt, hkind]
          have e4 : cnt (fun i => kind i = Kind.forced) (n + 1)
              = cnt (fun i => kind i = Kind.forced) n := by
            simp [cnt, hlow]
          rw [e1, e2, e3, e4]
          have hv4 : ¬ 4 ≤ v n := by omega
          simp only [hland, ite_false, hv4, ite_false] at ih ⊢
          omega
      · by_cases hhalf : kind n = Kind.halve
        · obtain ⟨hv3, hv'⟩ := hhalve n hhalf
          have e1 : cnt (fun i => kind i = Kind.raise) (n + 1)
              = cnt (fun i => kind i = Kind.raise) n := by
            simp [cnt, hkind]
          have e2 : cnt (fun i => kind i = Kind.lower ∧ 4 ≤ v (i + 1)) (n + 1)
              = cnt (fun i => kind i = Kind.lower ∧ 4 ≤ v (i + 1)) n := by
            simp [cnt, hlow]
          have e3 : cnt (fun i => kind i = Kind.raise ∧ 4 ≤ v (i + 1)) (n + 1)
              = cnt (fun i => kind i = Kind.raise ∧ 4 ≤ v (i + 1)) n := by
            simp [cnt, hkind]
          have e4 : cnt (fun i => kind i = Kind.forced) (n + 1)
              = cnt (fun i => kind i = Kind.forced) n := by
            simp [cnt, hhalf]
          rw [e1, e2, e3, e4]
          have hv4 : ¬ 4 ≤ v n := by omega
          have hv4' : ¬ 4 ≤ v (n + 1) := by omega
          simp only [hv4', ite_false, hv4, ite_false] at ih ⊢
          omega
        · have hforced : kind n = Kind.forced := by
            cases h : kind n with
            | lower => exact absurd h hlow
            | halve => exact absurd h hhalf
            | raise => exact absurd h hkind
            | forced => rfl
          have e1 : cnt (fun i => kind i = Kind.raise) (n + 1)
              = cnt (fun i => kind i = Kind.raise) n := by
            simp [cnt, hkind]
          have e2 : cnt (fun i => kind i = Kind.lower ∧ 4 ≤ v (i + 1)) (n + 1)
              = cnt (fun i => kind i = Kind.lower ∧ 4 ≤ v (i + 1)) n := by
            simp [cnt, hlow]
          have e3 : cnt (fun i => kind i = Kind.raise ∧ 4 ≤ v (i + 1)) (n + 1)
              = cnt (fun i => kind i = Kind.raise ∧ 4 ≤ v (i + 1)) n := by
            simp [cnt, hkind]
          have e4 : cnt (fun i => kind i = Kind.forced) (n + 1)
              = cnt (fun i => kind i = Kind.forced) n + 1 := by
            simp [cnt, hforced]
          rw [e1, e2, e3, e4]
          by_cases hland : 4 ≤ v (n + 1) <;> by_cases hv4 : 4 ≤ v n <;>
            simp only [hland, hv4, ite_true, ite_false] at ih ⊢ <;> omega

/-- Raise accounting: `R ≤ B + R4 + F + 1`. -/
theorem raise_accounting {v : ℕ → ℕ} {kind : ℕ → Kind}
    (hraise : ∀ i, kind i = Kind.raise → 4 ≤ v i)
    (hhalve : ∀ i, kind i = Kind.halve → v i ≤ 3 ∧ v (i + 1) = v i - 1)
    (hlower : ∀ i, kind i = Kind.lower → v i = 0) (n : ℕ) :
    cnt (fun i => kind i = Kind.raise) n
      ≤ cnt (fun i => kind i = Kind.lower ∧ 4 ≤ v (i + 1)) n
        + cnt (fun i => kind i = Kind.raise ∧ 4 ≤ v (i + 1)) n
        + cnt (fun i => kind i = Kind.forced) n + 1 := by
  have h := raise_accounting_aux hraise hhalve hlower n
  by_cases hv : 4 ≤ v n <;> simp only [hv, ite_true, ite_false] at h <;> omega

/-- With at most three forced entries, `R ≤ B + R4 + 4`. -/
theorem raise_accounting_of_forced_le_three {v : ℕ → ℕ} {kind : ℕ → Kind}
    (hraise : ∀ i, kind i = Kind.raise → 4 ≤ v i)
    (hhalve : ∀ i, kind i = Kind.halve → v i ≤ 3 ∧ v (i + 1) = v i - 1)
    (hlower : ∀ i, kind i = Kind.lower → v i = 0) (n : ℕ)
    (hF : cnt (fun i => kind i = Kind.forced) n ≤ 3) :
    cnt (fun i => kind i = Kind.raise) n
      ≤ cnt (fun i => kind i = Kind.lower ∧ 4 ≤ v (i + 1)) n
        + cnt (fun i => kind i = Kind.raise ∧ 4 ≤ v (i + 1)) n + 4 := by
  have h := raise_accounting hraise hhalve hlower n
  omega

/-! ## 3. LTE raise valuation -/

/-- `k` odd: a raise lands at `v' = 0` exactly. -/
theorem raise_odd_not_dvd {k : ℕ} {c : ℤ} (hk : Odd k) (hc : 16 ∣ c) :
    ¬ 2 ∣ raiseC k c := by
  obtain ⟨j, rfl⟩ := hk
  obtain ⟨m, rfl⟩ := hc
  have hpow : (3 : ℤ) ^ (2 * j + 1) = 3 * 9 ^ j := by
    rw [pow_add, pow_mul]
    ring
  have hdvd : (8 : ℤ) ∣ 9 ^ j - 1 := by
    have h := sub_dvd_pow_sub_pow (9 : ℤ) 1 j
    simpa using h
  unfold raiseC
  rw [hpow]
  omega

/-- `k ≡ 2 (mod 4)`: a raise lands at `v' = 2` exactly. -/
theorem raise_two_mod_four {k : ℕ} {c : ℤ} (hk : k % 4 = 2) (hc : 16 ∣ c) :
    4 ∣ raiseC k c ∧ ¬ 8 ∣ raiseC k c := by
  have hkform : k = 4 * ((k - 2) / 4) + 2 := by omega
  obtain ⟨m, rfl⟩ := hc
  have hpow : (3 : ℤ) ^ k = 9 * 81 ^ ((k - 2) / 4) := by
    conv_lhs => rw [hkform]
    rw [pow_add, pow_mul]
    ring
  have hdvd : (16 : ℤ) ∣ 81 ^ ((k - 2) / 4) - 1 := by
    have h := sub_dvd_pow_sub_pow (81 : ℤ) 1 ((k - 2) / 4)
    have h80 : (16 : ℤ) ∣ 81 - 1 := by norm_num
    exact dvd_trans h80 (by simpa using h)
  unfold raiseC
  rw [hpow]
  constructor <;> omega

/-- A re-entering raise (`v' ≥ 4`) requires `4 ∣ k`. -/
theorem four_dvd_of_reentering {k : ℕ} {c : ℤ} (hc : 16 ∣ c)
    (hre : 16 ∣ raiseC k c) : 4 ∣ k := by
  by_contra h4
  have hkmod : k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hkmod with h | h | h
  · have hodd : Odd k := ⟨(k - 1) / 2, by omega⟩
    have := raise_odd_not_dvd hodd hc
    exact this (dvd_trans (by norm_num) hre)
  · have := (raise_two_mod_four h hc).2
    exact this (dvd_trans (by norm_num) hre)
  · have hodd : Odd k := ⟨(k - 1) / 2, by omega⟩
    have := raise_odd_not_dvd hodd hc
    exact this (dvd_trans (by norm_num) hre)

/-- At fixed `k` not divisible by 4, a raise run has length at most
one: after a raise the valuation is below 4, so the next move cannot
be a raise. -/
theorem raise_run_length_one {k : ℕ} {c : ℤ} (hc : 16 ∣ c) (h4 : ¬ 4 ∣ k) :
    ¬ 16 ∣ raiseC k c := by
  intro hre
  exact h4 (four_dvd_of_reentering hc hre)

/-! ## 4. Delta numerator valuation drop -/

/-- `2 N' = 3 N` for the delta numerator under a raise. -/
theorem two_mul_deltaNum_raise {k : ℕ} {c : ℤ} (hc : Even c) :
    2 * deltaNum k (raiseC k c) = 3 * deltaNum k c := by
  obtain ⟨m, rfl⟩ := hc
  have hodd : Odd ((3 : ℤ) ^ k) := Odd.pow (by decide)
  obtain ⟨t, ht⟩ := hodd
  have hraise : raiseC k (m + m) = 3 * m - t := by
    unfold raiseC
    rw [ht]
    omega
  unfold deltaNum
  rw [hraise, ht]
  ring

/-- The exact 2-adic valuation of `delta` drops by exactly one per
raise at fixed `k`, in divisibility form: for every `m`,
`2^(m+1) ∣ N ↔ 2^m ∣ N'`. -/
theorem delta_num_dvd_iff {k : ℕ} {c : ℤ} (hc : Even c) (m : ℕ) :
    (2 : ℤ) ^ (m + 1) ∣ deltaNum k c ↔ (2 : ℤ) ^ m ∣ deltaNum k (raiseC k c) := by
  have h := two_mul_deltaNum_raise (k := k) hc
  constructor
  · intro hdvd
    obtain ⟨s, hs⟩ := hdvd
    use 3 * s
    have hpow : (2 : ℤ) ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    rw [hs, hpow] at h
    have : deltaNum k (raiseC k c) = 2 ^ m * (3 * s) := by
      have h2 : (2 : ℤ) ≠ 0 := by norm_num
      apply mul_left_cancel₀ h2
      rw [h]
      ring
    exact this
  · intro hdvd
    obtain ⟨s, hs⟩ := hdvd
    have hdvd3 : (2 : ℤ) ^ (m + 1) ∣ 3 * deltaNum k c := by
      rw [← h, hs]
      use s
      rw [pow_succ]
      ring
    have hcop : IsCoprime ((2 : ℤ) ^ (m + 1)) 3 := by
      have h1 : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
      have key : ∀ j : ℕ, IsCoprime ((2 : ℤ) ^ (j + 1)) 3 := by
        intro j
        induction j with
        | zero => simpa using h1
        | succ j ih =>
          rw [pow_succ]
          exact IsCoprime.mul_left ih h1
      exact key m
    exact hcop.dvd_of_dvd_mul_left hdvd3

#print axioms bad_lower_iff
#print axioms bad_lower_iff_beta
#print axioms beta_lower
#print axioms beta_raise
#print axioms delta_raise
#print axioms delta_lower
#print axioms delta_halve
#print axioms raise_accounting
#print axioms raise_accounting_of_forced_le_three
#print axioms raise_odd_not_dvd
#print axioms raise_two_mod_four
#print axioms four_dvd_of_reentering
#print axioms raise_run_length_one
#print axioms two_mul_deltaNum_raise
#print axioms delta_num_dvd_iff

end RaiseAccounting
