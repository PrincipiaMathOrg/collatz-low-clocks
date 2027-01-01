import Mathlib

set_option maxRecDepth 10000
set_option maxHeartbeats 400000

/-!
# Ellison24 hypothesis and the B1 slack finite core `j <= 20`

Source: literature note `n-f98c98f936` sections 2-3 (Ellison bound
via Rozier-Terracol Appendix B Lemma B.1).  The Ellison original
has since been read (`n-501c66abff`: no `x >= 28` hypothesis, but
S exclusions); the bound still enters only as the explicit
hypothesis `Ellison24`, which as stated for all `j, o > 12` may be
stronger than Ellison if the S exclusions bite -- a consumer must
verify the hypothesis against `n-501c66abff` before applying it,
improving the finite core of `n-85e6a6a0fa` section 2.

Everything here is rational/integer arithmetic: no logarithms, no
real powers.  The two analytic inputs a consumer must supply are
named explicitly:

* `Ellison24`: for `o > 12`, `(64/25)^o / 2 < |2^j - 3^o|`
  (Rozier-Terracol (24), conditional on Ellison);
* the B1 slack consequence in rational form
  `3 * (2^j - 3^o) < 4 * j`, which is what
  `D = j ln 2 - o ln 3 > 1 - 3^o/2^j` together with the B1 bound
  `D <= j / (3 * 2^(j-2))` gives; that log step is NOT proved here.

What is proved:

1. `ellison24_iff_int`: the rational hypothesis is equivalent to
   the cleared-denominator integer form
   `64^o < 2 * 25^o * |2^j - 3^o|`.
2. `j_lt_of_admissible`: admissibility `2^(j-1) < 3^o` gives
   `1000 * (j - 1) < 1585 * o`, from `3^1000 < 2^1585`.
3. `numeric_o_gt_twelve`: for `o >= 13`,
   `8 * (1585 * o + 1000) * 25^o <= 3000 * 64^o`, i.e.
   `8 * (1.585 * o + 1) <= 3 * (64/25)^o` cleared of denominators.
4. Finite core: the 12 admissible pairs with `o <= 12` are listed
   in `admissiblePairs`; completeness (`admissible_mem_pairs`) and
   the separating inequality `4 * j < 3 * (2^j - 3^o)` for every
   listed pair except the survivors `(2,1), (5,3)`
   (`pair_separates`) are exact `decide` checks.
5. `b1_slack_finite_core`: conditional on `Ellison24`, an
   admissible pair `2^(j-1) < 3^o < 2^j` satisfying the rational
   B1 consequence `3 * (2^j - 3^o) < 4 * j` must be `(2,1)` or
   `(5,3)`.  The `o > 12` case is excluded by (1)-(3) with no
   large-`j` threshold; the `o <= 12` case is the finite core.

Not claimed: Ellison's theorem itself, the log inequality
`D > 1 - 3^o/2^j`, the B1 bound, exclusion of the two survivors
(exact words, `n-85e6a6a0fa` section 2), Rhin's bound, S cover /
StepOnS, or Collatz.  No axioms beyond the standard ones.
-/

namespace CollatzConjecture.Ellison24FiniteCore

/-- The Ellison/Rozier-Terracol (24) bound as an explicit rational
hypothesis (do not cite as proved; see header re S exclusions). -/
def Ellison24 : Prop :=
  ∀ j o : ℕ, 12 < o → (64 / 25 : ℚ) ^ o / 2 < |(2 : ℚ) ^ j - 3 ^ o|

/-- Cleared-denominator integer form of `Ellison24`. -/
def Ellison24Int : Prop :=
  ∀ j o : ℕ, 12 < o → (64 : ℤ) ^ o < 2 * 25 ^ o * |(2 : ℤ) ^ j - 3 ^ o|

/-- The rational and integer forms of the hypothesis agree. -/
theorem ellison24_iff_int : Ellison24 ↔ Ellison24Int := by
  constructor
  · intro h j o ho
    have hq := h j o ho
    have hpos : (0 : ℚ) < 2 * 25 ^ o := by positivity
    have key : (64 : ℚ) ^ o
        < 2 * 25 ^ o * |(2 : ℚ) ^ j - 3 ^ o| := by
      have h1 : (64 / 25 : ℚ) ^ o = 64 ^ o / 25 ^ o := by
        rw [div_pow]
      have heq : (64 : ℚ) ^ o / 25 ^ o / 2
          = 64 ^ o / (2 * 25 ^ o) := by field_simp
      rw [h1, heq,
        div_lt_iff₀ (by positivity : (0 : ℚ) < 2 * 25 ^ o)] at hq
      ring_nf at hq ⊢
      linarith [hq]
    have hcast : ((64 : ℤ) ^ o : ℚ)
        < ((2 * 25 ^ o * |(2 : ℤ) ^ j - 3 ^ o| : ℤ) : ℚ) := by
      push_cast
      convert key using 2
    exact_mod_cast hcast
  · intro h j o ho
    have hz := h j o ho
    have hcast : (64 : ℚ) ^ o
        < 2 * 25 ^ o * |(2 : ℚ) ^ j - 3 ^ o| := by
      have h1 : ((64 : ℤ) ^ o : ℚ)
          < ((2 * 25 ^ o * |(2 : ℤ) ^ j - 3 ^ o| : ℤ) : ℚ) := by
        exact_mod_cast hz
      push_cast at h1
      convert h1 using 2
    have h1 : (64 / 25 : ℚ) ^ o = 64 ^ o / 25 ^ o := by
      rw [div_pow]
    have heq : (64 : ℚ) ^ o / 25 ^ o / 2
        = 64 ^ o / (2 * 25 ^ o) := by field_simp
    rw [h1, heq,
      div_lt_iff₀ (by positivity : (0 : ℚ) < 2 * 25 ^ o)]
    ring_nf at hcast ⊢
    linarith [hcast]

/-- Admissibility bounds `j` linearly in `o`:
`1000 * (j - 1) < 1585 * o`, from `3^1000 < 2^1585`. -/
theorem j_lt_of_admissible {j o : ℕ} (hj : 1 ≤ j)
    (hadm : 2 ^ (j - 1) < 3 ^ o) : 1000 * (j - 1) < 1585 * o := by
  have ho0 : o ≠ 0 := by
    intro ho
    subst ho
    simp at hadm
  have h1 : (2 : ℕ) ^ (1000 * (j - 1)) < (2 : ℕ) ^ (1585 * o) := by
    calc (2 : ℕ) ^ (1000 * (j - 1)) = (2 ^ (j - 1)) ^ 1000 := by
          rw [mul_comm 1000 (j - 1), pow_mul]
      _ < (3 ^ o) ^ 1000 :=
          Nat.pow_lt_pow_left hadm (by norm_num)
      _ = (3 ^ 1000) ^ o := by rw [← pow_mul, ← pow_mul, mul_comm o 1000]
      _ < (2 ^ 1585) ^ o :=
          Nat.pow_lt_pow_left (by decide) ho0
      _ = (2 : ℕ) ^ (1585 * o) := by rw [pow_mul]
  exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h1

/-- The `o > 12` numeric contradiction, cleared of denominators:
`8 * (1585 * o + 1000) * 25^o <= 3000 * 64^o` for `o >= 13`.
This is `8 * (1.585 * o + 1) <= 3 * (64/25)^o`. -/
theorem numeric_o_gt_twelve {o : ℕ} (ho : 13 ≤ o) :
    8 * (1585 * o + 1000) * 25 ^ o ≤ 3000 * 64 ^ o := by
  induction o, ho using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hstep : 8 * (1585 * (n + 1) + 1000) * 25 ^ (n + 1)
        ≤ 25 * (8 * (1585 * n + 1000) * 25 ^ n)
          + 8 * 1585 * 25 ^ (n + 1) := by
      rw [pow_succ]
      nlinarith [Nat.zero_le (25 ^ n)]
    have hgrow : 25 * (3000 * 64 ^ n) + 8 * 1585 * 25 ^ (n + 1)
        ≤ 3000 * 64 ^ (n + 1) := by
      rw [pow_succ, pow_succ]
      have hle : 25 ^ n ≤ 64 ^ n :=
        Nat.pow_le_pow_left (by norm_num) n
      nlinarith [hle, Nat.zero_le (64 ^ n)]
    calc 8 * (1585 * (n + 1) + 1000) * 25 ^ (n + 1)
        ≤ 25 * (8 * (1585 * n + 1000) * 25 ^ n)
          + 8 * 1585 * 25 ^ (n + 1) := hstep
      _ ≤ 25 * (3000 * 64 ^ n) + 8 * 1585 * 25 ^ (n + 1) := by
          have := Nat.mul_le_mul_left 25 ih
          omega
      _ ≤ 3000 * 64 ^ (n + 1) := hgrow

/-- The 12 admissible pairs `(j, o)` with `o <= 12`. -/
def admissiblePairs : List (ℕ × ℕ) :=
  [(2, 1), (4, 2), (5, 3), (7, 4), (8, 5), (10, 6), (12, 7),
   (13, 8), (15, 9), (16, 10), (18, 11), (20, 12)]

/-- Completeness of the finite list, by exact decision over the
bounded range `j <= 20, o <= 12`. -/
theorem admissible_mem_pairs {j o : ℕ} (hj : j ≤ 20) (ho : o ≤ 12)
    (h1 : 2 ^ (j - 1) < 3 ^ o) (h2 : 3 ^ o < 2 ^ j) :
    (j, o) ∈ admissiblePairs := by
  have key : ∀ j ∈ Finset.range 21, ∀ o ∈ Finset.range 13,
      2 ^ (j - 1) < 3 ^ o → 3 ^ o < 2 ^ j →
      (j, o) ∈ admissiblePairs := by decide
  exact key j (Finset.mem_range.mpr (by omega)) o
    (Finset.mem_range.mpr (by omega)) h1 h2

/-- Every listed pair except the survivors `(2,1), (5,3)` satisfies
the separating inequality `4 * j < 3 * (2^j - 3^o)`, i.e.
`(2^j - 3^o) / 2^j > 4 * j / (3 * 2^j)`, the rational shadow of
`D > j / (3 * 2^(j-2))`.  Smallest margin at `(8,5)`: `39 > 32`. -/
theorem pair_separates {j o : ℕ} (hmem : (j, o) ∈ admissiblePairs)
    (hns : (j, o) ≠ (2, 1) ∧ (j, o) ≠ (5, 3)) :
    4 * j < 3 * (2 ^ j - 3 ^ o) := by
  have key : ∀ p ∈ admissiblePairs, p ≠ (2, 1) → p ≠ (5, 3) →
      4 * p.1 < 3 * (2 ^ p.1 - 3 ^ p.2) := by decide
  exact key (j, o) hmem hns.1 hns.2

/-- Conditional B1 slack finite core.  Given `Ellison24`, an
admissible pair satisfying the rational B1 consequence
`3 * (2^j - 3^o) < 4 * j` (the consumer supplies this from
`D > 1 - 3^o/2^j` and the B1 bound on `D`) is one of the two
survivors `(2,1), (5,3)`.  No large-`j` threshold is needed. -/
theorem b1_slack_finite_core (hEll : Ellison24) {j o : ℕ}
    (hj : 1 ≤ j) (h1 : 2 ^ (j - 1) < 3 ^ o) (h2 : 3 ^ o < 2 ^ j)
    (hB1 : 3 * (2 ^ j - 3 ^ o) < 4 * j) :
    (j, o) = (2, 1) ∨ (j, o) = (5, 3) := by
  by_cases ho : 12 < o
  · exfalso
    have hInt := ellison24_iff_int.mp hEll j o ho
    have hdiff : |(2 : ℤ) ^ j - 3 ^ o| = (2 : ℤ) ^ j - 3 ^ o := by
      rw [abs_of_pos]
      have h2' : (3 : ℤ) ^ o < (2 : ℤ) ^ j := by exact_mod_cast h2
      linarith
    rw [hdiff] at hInt
    have hjbound := j_lt_of_admissible hj h1
    have hnum := numeric_o_gt_twelve (o := o) (by omega)
    have hB1z : 3 * ((2 : ℤ) ^ j - 3 ^ o) < 4 * j := by
      have h3 : (3 : ℤ) ^ o ≤ (2 : ℤ) ^ j := by
        have h2' : (3 : ℤ) ^ o < (2 : ℤ) ^ j := by exact_mod_cast h2
        linarith
      have hcast : ((3 * (2 ^ j - 3 ^ o) : ℕ) : ℤ) < ((4 * j : ℕ) : ℤ) := by
        exact_mod_cast hB1
      push_cast at hcast
      have hsub : ((2 ^ j - 3 ^ o : ℕ) : ℤ) = (2 : ℤ) ^ j - 3 ^ o := by
        rw [Nat.cast_sub (by omega : 3 ^ o ≤ 2 ^ j)]
        push_cast
        ring
      rw [hsub] at hcast
      linarith
    have h25 : (0 : ℤ) < 25 ^ o := by positivity
    have hA : 3000 * (64 : ℤ) ^ o < 8000 * j * 25 ^ o := by
      have s1 := mul_lt_mul_of_pos_left hInt (by norm_num : (0 : ℤ) < 3000)
      have s2 := mul_lt_mul_of_pos_left hB1z
        (by positivity : (0 : ℤ) < 2000 * 25 ^ o)
      nlinarith [s1, s2]
    have hB : 8000 * (j : ℤ) * 25 ^ o
        ≤ 8 * (1585 * o + 1000) * 25 ^ o := by
      have hjz : 1000 * (j : ℤ) ≤ 1585 * o + 1000 := by
        have hcast : (1000 * (j - 1) : ℤ) < 1585 * o := by
          have h1 : ((1000 * (j - 1) : ℕ) : ℤ) < ((1585 * o : ℕ) : ℤ) := by
            exact_mod_cast hjbound
          push_cast at h1
          have hsub : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by
            rw [Nat.cast_sub hj]
            push_cast
            ring
          rw [hsub] at h1
          linarith
        linarith
      have := mul_le_mul_of_nonneg_right hjz (le_of_lt h25)
      nlinarith [this]
    have hnumz : 8 * (1585 * (o : ℤ) + 1000) * 25 ^ o
        ≤ 3000 * (64 : ℤ) ^ o := by
      have hcast : ((8 * (1585 * o + 1000) * 25 ^ o : ℕ) : ℤ)
          ≤ ((3000 * 64 ^ o : ℕ) : ℤ) := by exact_mod_cast hnum
      push_cast at hcast
      convert hcast using 1 <;> ring
    linarith
  · have ho12 : o ≤ 12 := by omega
    have hj20 : j ≤ 20 := by
      by_contra hgt
      push_neg at hgt
      have h3 : (3 : ℕ) ^ o ≤ 3 ^ 12 :=
        Nat.pow_le_pow_right (by norm_num) ho12
      have h4 : (2 : ℕ) ^ 20 ≤ 2 ^ (j - 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h5 : (2 : ℕ) ^ 20 < 3 ^ 12 := by
        calc (2 : ℕ) ^ 20 ≤ 2 ^ (j - 1) := h4
          _ < 3 ^ o := h1
          _ ≤ 3 ^ 12 := h3
      exact (by decide : ¬ (2 : ℕ) ^ 20 < 3 ^ 12) h5
    have hmem := admissible_mem_pairs hj20 ho12 h1 h2
    by_cases hsurv : (j, o) = (2, 1) ∨ (j, o) = (5, 3)
    · exact hsurv
    · exfalso
      push_neg at hsurv
      have hsep := pair_separates hmem hsurv
      omega

end CollatzConjecture.Ellison24FiniteCore
