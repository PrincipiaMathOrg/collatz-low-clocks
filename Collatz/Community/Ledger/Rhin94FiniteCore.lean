import Mathlib

set_option maxRecDepth 10000
set_option maxHeartbeats 800000

/-!
# Rhin threshold algebra and the B1 slack finite core `j <= 94`

Source: literature note `n-85e6a6a0fa` sections 1-2 and 5(i)
(Rhin bound `D >= j^(-13.3)` for `j >= 2`, `o <= j`, as quoted in
Rozier-Terracol Proposition 6.3; slack empty for `j >= 95`, finite
check `j <= 94` with 59 admissible pairs, survivors `(2,1)`,
`(5,3)`), with the homogeneous-corollary guard from `n-f98c98f936`
section 4(ii): the `j^(-13.3)` form needs `o <= j`, in general it
is `max(j,o)^(-13.3)`. This is the fallback finite core if the
Ellison24 hypothesis (lean-30858049672c) is not accepted, e.g.
because of the Ellison S exclusions in `n-501c66abff`; it is
distinct from that file (different hypothesis, larger core).
Rhin's theorem itself is not proved or cited as proved here: it
enters only through the explicit consequence hypothesis
`RhinSlack95` below, which a consumer derives from Rhin plus the
logarithmic steps `D > 1 - 3^o/2^j` and the B1 bound
`D <= j/(3*2^(j-2))` together with `rhin_threshold`. Those log
steps are not proved here. Knight Lemma 3.3 is not cited
(do-not-cite-literal, `n-501c66abff`).

What is proved, all exact integer arithmetic:

1. `rhin_threshold`: for `j >= 95`,
   `j^143 < 3^10 * 2^(10*(j-2))`, the cleared-denominator form of
   `3 * 2^(j-2) > j^(14.3)`, i.e. of `j^(-13.3) > j/(3*2^(j-2))`.
   False at `j = 94`, true at `j = 95`, and the step uses
   `95*(j+1) <= 96*j` with `96^143 < 1024 * 95^143`.
2. The 59 admissible pairs `2^(j-1) < 3^o < 2^j` with `j <= 94`:
   completeness (`admissible94_mem_pairs`) and the separating
   inequality `4*j < 3*(2^j - 3^o)` for every listed pair except
   the survivors `(2,1), (5,3)` (`pair94_separates`, smallest
   margin at `(4,2)`: `3*(16-9) = 21 > 16`),
   both exact `decide` checks.
3. `rhin_b1_slack_finite_core`: conditional on `RhinSlack95`, an
   admissible pair satisfying the rational B1 consequence
   `3 * (2^j - 3^o) < 4 * j` is `(2,1)` or `(5,3)`.

Not claimed: Rhin's theorem, the log inequalities, survivor
exclusion (see SlackSurvivors, lean-bcf2af2ae0df), S cover /
StepOnS, or Collatz. No axioms beyond the standard ones.
-/

namespace CollatzConjecture.Rhin94FiniteCore

/-- The Rhin consequence a consumer must supply for `j >= 95`:
the rational B1 consequence fails. Derived by the consumer from
Rhin `D >= j^(-13.3)` (`o <= j` guard, `n-f98c98f936` sec.4(ii)),
the B1 bound on `D`, and `rhin_threshold`; not proved here. -/
def RhinSlack95 : Prop :=
  ∀ j o : ℕ, 95 ≤ j → o ≤ j → 2 ^ (j - 1) < 3 ^ o → 3 ^ o < 2 ^ j →
    ¬ 3 * (2 ^ j - 3 ^ o) < 4 * j

/-- Threshold algebra: `j^143 < 3^10 * 2^(10*(j-2))` for
`j >= 95`, the exact integer form of `3 * 2^(j-2) > j^(14.3)`. -/
theorem rhin_threshold {j : ℕ} (hj : 95 ≤ j) :
    j ^ 143 < 3 ^ 10 * 2 ^ (10 * (j - 2)) := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hstep : (n + 1) ^ 143 ≤ 1024 * n ^ 143 := by
      have hle : 95 * (n + 1) ≤ 96 * n := by omega
      have hpow : (95 * (n + 1)) ^ 143 ≤ (96 * n) ^ 143 :=
        Nat.pow_le_pow_left hle 143
      rw [mul_pow, mul_pow] at hpow
      have h96 : (96 : ℕ) ^ 143 < 1024 * 95 ^ 143 := by decide
      have hpos : 0 < n ^ 143 := by positivity
      have hlt : 95 ^ 143 * (n + 1) ^ 143
          < 95 ^ 143 * (1024 * n ^ 143) := by
        calc 95 ^ 143 * (n + 1) ^ 143
            ≤ 96 ^ 143 * n ^ 143 := hpow
          _ < (1024 * 95 ^ 143) * n ^ 143 :=
              (Nat.mul_lt_mul_right hpos).mpr h96
          _ = 95 ^ 143 * (1024 * n ^ 143) := by ring
      exact ((Nat.mul_lt_mul_left
        (by positivity : 0 < 95 ^ 143)).mp hlt).le
    have hexp : 10 * (n + 1 - 2) = 10 * (n - 2) + 10 := by omega
    rw [hexp, pow_add]
    calc (n + 1) ^ 143 ≤ 1024 * n ^ 143 := hstep
      _ < 1024 * (3 ^ 10 * 2 ^ (10 * (n - 2))) :=
          (Nat.mul_lt_mul_left (by norm_num : 0 < 1024)).mpr ih
      _ = 3 ^ 10 * (2 ^ (10 * (n - 2)) * 2 ^ 10) := by ring

/-- The 59 admissible pairs `(j, o)` with `j <= 94`. -/
def admissiblePairs94 : List (ℕ × ℕ) :=
  [(2, 1), (4, 2), (5, 3), (7, 4), (8, 5), (10, 6), (12, 7),
   (13, 8), (15, 9), (16, 10), (18, 11), (20, 12), (21, 13),
   (23, 14), (24, 15), (26, 16), (27, 17), (29, 18), (31, 19),
   (32, 20), (34, 21), (35, 22), (37, 23), (39, 24), (40, 25),
   (42, 26), (43, 27), (45, 28), (46, 29), (48, 30), (50, 31),
   (51, 32), (53, 33), (54, 34), (56, 35), (58, 36), (59, 37),
   (61, 38), (62, 39), (64, 40), (65, 41), (67, 42), (69, 43),
   (70, 44), (72, 45), (73, 46), (75, 47), (77, 48), (78, 49),
   (80, 50), (81, 51), (83, 52), (85, 53), (86, 54), (88, 55),
   (89, 56), (91, 57), (92, 58), (94, 59)]

/-- Completeness of the finite list, by exact decision over the
bounded range `j <= 94, o <= 59`. -/
theorem admissible94_mem_pairs {j o : ℕ} (hj : j ≤ 94)
    (h1 : 2 ^ (j - 1) < 3 ^ o) (h2 : 3 ^ o < 2 ^ j) :
    (j, o) ∈ admissiblePairs94 := by
  have ho : o ≤ 59 := by
    by_contra hgt
    push_neg at hgt
    have h3 : (3 : ℕ) ^ 60 ≤ 3 ^ o :=
      Nat.pow_le_pow_right (by norm_num) hgt
    have h4 : (2 : ℕ) ^ j ≤ 2 ^ 94 :=
      Nat.pow_le_pow_right (by norm_num) hj
    have h5 : (3 : ℕ) ^ 60 < 2 ^ 94 := by
      calc (3 : ℕ) ^ 60 ≤ 3 ^ o := h3
        _ < 2 ^ j := h2
        _ ≤ 2 ^ 94 := h4
    exact (by decide : ¬ (3 : ℕ) ^ 60 < 2 ^ 94) h5
  have key : ∀ j ∈ Finset.range 95, ∀ o ∈ Finset.range 60,
      2 ^ (j - 1) < 3 ^ o → 3 ^ o < 2 ^ j →
      (j, o) ∈ admissiblePairs94 := by decide
  exact key j (Finset.mem_range.mpr (by omega)) o
    (Finset.mem_range.mpr (by omega)) h1 h2

/-- Every listed pair except the survivors `(2,1), (5,3)` satisfies
the separating inequality `4 * j < 3 * (2^j - 3^o)`. -/
theorem pair94_separates {j o : ℕ} (hmem : (j, o) ∈ admissiblePairs94)
    (hns : (j, o) ≠ (2, 1) ∧ (j, o) ≠ (5, 3)) :
    4 * j < 3 * (2 ^ j - 3 ^ o) := by
  have key : ∀ p ∈ admissiblePairs94, p ≠ (2, 1) → p ≠ (5, 3) →
      4 * p.1 < 3 * (2 ^ p.1 - 3 ^ p.2) := by decide
  exact key (j, o) hmem hns.1 hns.2

/-- Conditional B1 slack finite core via Rhin: given `RhinSlack95`,
an admissible pair satisfying the rational B1 consequence
`3 * (2^j - 3^o) < 4 * j` is one of the two survivors. -/
theorem rhin_b1_slack_finite_core (hRhin : RhinSlack95) {j o : ℕ}
    (hoj : o ≤ j) (h1 : 2 ^ (j - 1) < 3 ^ o) (h2 : 3 ^ o < 2 ^ j)
    (hB1 : 3 * (2 ^ j - 3 ^ o) < 4 * j) :
    (j, o) = (2, 1) ∨ (j, o) = (5, 3) := by
  by_cases hj : 95 ≤ j
  · exact absurd hB1 (hRhin j o hj hoj h1 h2)
  · have hj94 : j ≤ 94 := by omega
    have hmem := admissible94_mem_pairs hj94 h1 h2
    by_cases hsurv : (j, o) = (2, 1) ∨ (j, o) = (5, 3)
    · exact hsurv
    · exfalso
      push_neg at hsurv
      have hsep := pair94_separates hmem hsurv
      omega

end CollatzConjecture.Rhin94FiniteCore
