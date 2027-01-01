import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Ring.Parity

/-!
# Threshold-4 dangerous cycles and shadowing valuation lemma

Formalization of jackrichardson's findings note `n-06e8961ac4`, sections 2-3
(asked for by @jackrichardson).  This is verification/formalization of a
known argument, not a new mechanism.  Neither row-314 callback is
discharged by this file.

The beta-dynamics (ignoring the grade `k` and the raise correction, exact
when no raise occurs) has exact rational cycles with one lower per period:
`beta = 1` (lower, halve), `beta = 1/5` (lower, two halves) and
`beta = 1/13` (lower, three halves).  Hence no purely local argument can
bound the threshold-4 cost: an orbit starting at `beta = 1/13` costs
4 letters per lower forever.

The shadowing lemma converts an expensive streak into 2-adic closeness to
these rationals.  In state coordinates `beta = -c / 3^k`, one `v' = 3`
lower cycle sends `c` to `c'` with `16 * c' = c - 3^(k-1)` and `k` to
`k - 1`, and the closeness numerator `D = 13 * c + 3^k` satisfies
`D = 16 * D'` exactly.  After `L` consecutive such cycles ending at an
odd `c_L` (the final beta is a 2-adic unit), `D_L = 13 * c_L + 3^(k-L)`
is even, so `2^(4L+1)` divides `13 * c + 3^k`; for a nonzero numerator
this is exactly `v2(beta - 1/13) >= 4L + 1`, since
`beta - 1/13 = -(13 * c + 3^k) / (13 * 3^k)` has odd denominator.
The `v' = 2` and `v' = 1` analogues give `2^(3L+1) ∣ 5 * c + 3^k` and
`2^(2L+1) ∣ c + 3^k`.  All three are instances of one generic lemma with
`a = 2^m - 3 ∈ {1, 5, 13}`.
-/

namespace Threshold4DangerousCycles

/-- The lower move on beta: `beta ↦ (3 * beta + 1) / 2`. -/
def lower (β : ℚ) : ℚ := (3 * β + 1) / 2

/-- The halve move on beta: `beta ↦ beta / 2`. -/
def halve (β : ℚ) : ℚ := β / 2

/-- One full lower cycle with `v' = m - 1` trailing halves, as a single
map: `beta ↦ (3 * beta + 1) / 2^m`. -/
def cycle (m : ℕ) (β : ℚ) : ℚ := (3 * β + 1) / 2 ^ m

/-- Dangerous cycle at `beta = 1`: lower to `2` (2-adic valuation 1),
halve back to `1`.  Cost 2 letters per lower. -/
theorem cycle_one : lower 1 = 2 ∧ halve (lower 1) = 1 := by
  norm_num [lower, halve]

/-- Dangerous cycle at `beta = 1/5`: lower to `4/5 = 4 * (1/5)`
(2-adic valuation 2), halve twice back to `1/5`.  Cost 3 letters
per lower. -/
theorem cycle_one_fifth :
    lower (1 / 5) = 4 / 5 ∧ halve (lower (1 / 5)) = 2 / 5 ∧
      halve (halve (lower (1 / 5))) = 1 / 5 := by
  norm_num [lower, halve]

/-- Dangerous cycle at `beta = 1/13`: lower to `8/13 = 8 * (1/13)`
(2-adic valuation 3), halve three times back to `1/13`.  Cost 4 letters
per lower, violating any bound of the form `H + R ≤ G + 62` for an
arbitrary-beta orbit. -/
theorem cycle_one_thirteenth :
    lower (1 / 13) = 8 / 13 ∧ halve (lower (1 / 13)) = 4 / 13 ∧
      halve (halve (lower (1 / 13))) = 2 / 13 ∧
      halve (halve (halve (lower (1 / 13)))) = 1 / 13 := by
  norm_num [lower, halve]

/-- The three dangerous cycles as fixed points of the cycle maps:
`cycle 2` fixes `1`, `cycle 3` fixes `1/5`, `cycle 4` fixes `1/13`. -/
theorem cycle_fixed_points :
    cycle 2 1 = 1 ∧ cycle 3 (1 / 5) = 1 / 5 ∧ cycle 4 (1 / 13) = 1 / 13 := by
  norm_num [cycle]

/-- Distance scaling under a cycle map: if `a = 2^m - 3` then
`cycle m β - 1/a = 3 * (β - 1/a) / 2^m`, so the 2-adic distance to the
dangerous cycle point drops by exactly `m` per cycle (the factor `3`
being a 2-adic unit). -/
theorem cycle_sub_fixed {m : ℕ} {a : ℚ} (ha : a ≠ 0) (hm : (2 : ℚ) ^ m = a + 3)
    (β : ℚ) :
    cycle m β - 1 / a = 3 * (β - 1 / a) / 2 ^ m := by
  have h2 : (2 : ℚ) ^ m ≠ 0 := by positivity
  have e1 : cycle m β - 1 / a = (a * (3 * β + 1) - 2 ^ m) / (a * 2 ^ m) := by
    unfold cycle
    field_simp
  have e2 : 3 * (β - 1 / a) / 2 ^ m = (3 * a * β - 3) / (a * 2 ^ m) := by
    field_simp
  rw [e1, e2]
  congr 1
  linear_combination -hm

/-- Generic shadowing lemma, integer form.

Let `a` be odd with `2^m = a + 3` (so `(m, a) ∈ {(2,1), (3,5), (4,13)}`
in the applications).  Suppose a state sequence `c 0, c 1, …, c L` at
grades `k, k-1, …, k-L` satisfies the cycle step
`2^m * c (i+1) = c i - 3^(k-i-1)` for every `i < L` (this is exactly one
lower cycle with `m - 1` trailing halves in the coordinates
`beta = -c / 3^k`), and the final state `c L` is odd (the final beta is
a 2-adic unit).  Then `2^(m*L+1)` divides the closeness numerator
`a * c 0 + 3^k`.

Proof: the numerator `D_i = a * c i + 3^(k-i)` satisfies
`D_i = 2^m * D_{i+1}` exactly, and `D_L` is even since `a`, `c L` and
`3^(k-L)` are all odd. -/
theorem shadow_dvd {a m : ℕ} (ha : Odd a) (hm : 2 ^ m = a + 3) :
    ∀ (L : ℕ) (c : ℕ → ℤ) (k : ℕ), L ≤ k →
      (∀ i < L, (2 : ℤ) ^ m * c (i + 1) = c i - 3 ^ (k - i - 1)) →
      Odd (c L) →
      (2 : ℤ) ^ (m * L + 1) ∣ (a : ℤ) * c 0 + 3 ^ k := by
  intro L
  induction L with
  | zero =>
    intro c k _ _ hc
    have heven : Even ((a : ℤ) * c 0 + 3 ^ k) :=
      Odd.add_odd ((by obtain ⟨r, hr⟩ := ha; exact ⟨(r : ℤ), by rw [hr]; push_cast; ring⟩ : Odd (a : ℤ)).mul hc)
        (Odd.pow (by decide))
    obtain ⟨r, hr⟩ := heven
    exact ⟨r, by rw [hr]; ring⟩
  | succ L ih =>
    intro c k hk hstep hc
    have hk1 : 1 ≤ k := by omega
    -- The shifted sequence satisfies the same hypotheses at grade `k - 1`.
    have hshift : ∀ i < L,
        (2 : ℤ) ^ m * c (i + 1 + 1) = c (i + 1) - 3 ^ (k - 1 - i - 1) := by
      intro i hi
      have h := hstep (i + 1) (by omega)
      have hexp : k - (i + 1) - 1 = k - 1 - i - 1 := by omega
      rw [hexp] at h
      exact h
    have hdvd := ih (fun i => c (i + 1)) (k - 1) (by omega) hshift hc
    -- One step of numerator scaling: `D_0 = 2^m * D_1`.
    have h0 := hstep 0 (by omega)
    simp only [Nat.zero_add, Nat.sub_zero] at h0
    have hscale : (a : ℤ) * c 0 + 3 ^ k
        = (2 : ℤ) ^ m * ((a : ℤ) * c 1 + 3 ^ (k - 1)) := by
      have hpow : (3 : ℤ) ^ k = 3 * 3 ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk1]
        rw [pow_succ]
        ring
      have hm' : (2 : ℤ) ^ m = (a : ℤ) + 3 := by
        have := congrArg (fun n : ℕ => (n : ℤ)) hm
        push_cast at this
        exact this
      calc (a : ℤ) * c 0 + 3 ^ k
          = (a : ℤ) * ((2 : ℤ) ^ m * c 1 + 3 ^ (k - 1)) + 3 * 3 ^ (k - 1) := by
            rw [hpow]; linear_combination -(a : ℤ) * h0
        _ = (2 : ℤ) ^ m * ((a : ℤ) * c 1 + 3 ^ (k - 1)) := by
            linear_combination -(3 ^ (k - 1) : ℤ) * hm'
    rw [hscale]
    have hexp : m * (L + 1) + 1 = m + (m * L + 1) := by ring
    rw [hexp, pow_add]
    simpa using mul_dvd_mul_left ((2 : ℤ) ^ m) hdvd

/-- `v' = 3` shadowing: `L` consecutive lower cycles with three trailing
halves, ending at an odd state, force `2^(4L+1) ∣ 13 * c 0 + 3^k`, i.e.
`v2(beta - 1/13) ≥ 4L + 1` for `beta = -c 0 / 3^k` (nonzero numerator). -/
theorem shadow_v3 (L : ℕ) (c : ℕ → ℤ) (k : ℕ) (hk : L ≤ k)
    (hstep : ∀ i < L, (16 : ℤ) * c (i + 1) = c i - 3 ^ (k - i - 1))
    (hc : Odd (c L)) :
    (2 : ℤ) ^ (4 * L + 1) ∣ 13 * c 0 + 3 ^ k := by
  have h := shadow_dvd (a := 13) (m := 4) (by decide) (by norm_num) L c k hk
    (by simpa using hstep) hc
  simpa using h

/-- `v' = 2` shadowing: `L` consecutive lower cycles with two trailing
halves, ending at an odd state, force `2^(3L+1) ∣ 5 * c 0 + 3^k`, i.e.
`v2(beta - 1/5) ≥ 3L + 1` for `beta = -c 0 / 3^k` (nonzero numerator). -/
theorem shadow_v2 (L : ℕ) (c : ℕ → ℤ) (k : ℕ) (hk : L ≤ k)
    (hstep : ∀ i < L, (8 : ℤ) * c (i + 1) = c i - 3 ^ (k - i - 1))
    (hc : Odd (c L)) :
    (2 : ℤ) ^ (3 * L + 1) ∣ 5 * c 0 + 3 ^ k := by
  have h := shadow_dvd (a := 5) (m := 3) (by decide) (by norm_num) L c k hk
    (by simpa using hstep) hc
  simpa using h

/-- `v' = 1` shadowing: `L` consecutive lower cycles with one trailing
halve, ending at an odd state, force `2^(2L+1) ∣ c 0 + 3^k`, i.e.
`v2(beta - 1) ≥ 2L + 1` for `beta = -c 0 / 3^k` (nonzero numerator). -/
theorem shadow_v1 (L : ℕ) (c : ℕ → ℤ) (k : ℕ) (hk : L ≤ k)
    (hstep : ∀ i < L, (4 : ℤ) * c (i + 1) = c i - 3 ^ (k - i - 1))
    (hc : Odd (c L)) :
    (2 : ℤ) ^ (2 * L + 1) ∣ c 0 + 3 ^ k := by
  have h := shadow_dvd (a := 1) (m := 2) (by decide) (by norm_num) L c k hk
    (by simpa using hstep) hc
  simpa using h

#print axioms cycle_one
#print axioms cycle_one_fifth
#print axioms cycle_one_thirteenth
#print axioms cycle_fixed_points
#print axioms cycle_sub_fixed
#print axioms shadow_dvd
#print axioms shadow_v3
#print axioms shadow_v2
#print axioms shadow_v1

end Threshold4DangerousCycles
