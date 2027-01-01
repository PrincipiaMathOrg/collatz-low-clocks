import Mathlib

/-!
# Finite homogeneous-state skeletons: abstract core

Part `lean-57076abfb464`.  Abstract core of the bounded-exception
state reduction: for a fixed target grade with constant `c ≠ 0`,
every free run of length `r` with `2^r ∣ c` satisfies
`r ≤ v₂(c)` (`c.factorization 2`), so free runs are bounded; the
`c = 0` case is the removable `O/O` exception.  Insertion
exponents clipped at `p` stay feasible, so skeleton states
(run length, clipped exponent) form a finite type of cardinality
at most `(v₂(c)+1)(p+1)`.  Combined with a uniform all-odd upper
witness (explicit hypothesis), the best donor clock price is
eventually exactly `A·(2/3)^j`, geometric with ratio `2/3`,
tending to `0`.

Explicit remaining, not proved here: identification of the two
remaining physical families, the uniform all-odd witness
instantiation, and the row-314 callbacks toward
`noDivergentOrbit` / `noNontrivialCycle`.  Collatz is not proved.
-/

namespace HomogeneousSkeletonCore

/-- Free-run bound: if `2^r ∣ c` and `c ≠ 0` then `r ≤ v₂(c)`. -/
theorem free_run_le_v2 {c r : ℕ} (hc : c ≠ 0) (h : 2 ^ r ∣ c) :
    r ≤ c.factorization 2 := by
  have hle := (Nat.factorization_le_iff_dvd
    (pow_ne_zero r (by norm_num : (2 : ℕ) ≠ 0)) hc).mpr h
  have h2 := hle 2
  simpa [Nat.Prime.factorization_pow, Nat.Prime.factorization_self
    (by norm_num : Nat.Prime 2)] using h2

/-- The `c = 0` exception is exactly the case with no finite
free-run bound: every `2^r` divides `0`. -/
theorem zero_exception (r : ℕ) : 2 ^ r ∣ 0 := dvd_zero _

/-- Contrapositive form used for pruning: a run longer than
`v₂(c)` cannot occur when `c ≠ 0`. -/
theorem no_long_run {c r : ℕ} (hc : c ≠ 0)
    (hr : c.factorization 2 < r) : ¬ 2 ^ r ∣ c :=
  fun h => absurd (free_run_le_v2 hc h) (not_le.mpr hr)

/-- Clipping an insertion exponent at `p` is feasible and
idempotent, and does not increase the exponent. -/
theorem clip_le (e p : ℕ) : min e p ≤ p := min_le_right e p

theorem clip_idem (e p : ℕ) : min (min e p) p = min e p := by
  rw [min_assoc, min_self]

theorem clip_eq_of_le {e p : ℕ} (h : e ≤ p) : min e p = e :=
  min_eq_left h

/-- Skeleton states: bounded run length paired with a clipped
exponent.  This is a finite type. -/
abbrev SkeletonState (V p : ℕ) := Fin (V + 1) × Fin (p + 1)

theorem skeleton_card (V p : ℕ) :
    Fintype.card (SkeletonState V p) = (V + 1) * (p + 1) := by
  simp [SkeletonState]

/-- Every actual skeleton (run `r ≤ v₂(c)`, exponent clipped at
`p`) is represented by a state of the finite skeleton type. -/
theorem skeleton_representable {c r e p : ℕ} (hc : c ≠ 0)
    (h : 2 ^ r ∣ c) :
    ∃ s : SkeletonState (c.factorization 2) p,
      (s.1 : ℕ) = r ∧ (s.2 : ℕ) = min e p :=
  ⟨(⟨r, Nat.lt_succ_of_le (free_run_le_v2 hc h)⟩,
    ⟨min e p, Nat.lt_succ_of_le (clip_le e p)⟩), rfl, rfl⟩

/-- Eventual best donor clock price from the uniform all-odd
upper witness, taken as an explicit hypothesis: price at clock
`j` is `A·(2/3)^j`. -/
noncomputable def bestPrice (A : ℝ) (j : ℕ) : ℝ := A * (2 / 3) ^ j

theorem bestPrice_ratio (A : ℝ) (j : ℕ) :
    bestPrice A (j + 1) = (2 / 3) * bestPrice A j := by
  unfold bestPrice
  rw [pow_succ]
  ring

theorem bestPrice_pos {A : ℝ} (hA : 0 < A) (j : ℕ) :
    0 < bestPrice A j :=
  mul_pos hA (pow_pos (by norm_num) j)

theorem bestPrice_antitone {A : ℝ} (hA : 0 ≤ A) :
    Antitone (bestPrice A) := by
  intro i j hij
  unfold bestPrice
  apply mul_le_mul_of_nonneg_left _ hA
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hij

theorem bestPrice_tendsto_zero (A : ℝ) :
    Filter.Tendsto (bestPrice A) Filter.atTop (nhds 0) := by
  unfold bestPrice
  have h : Filter.Tendsto (fun j : ℕ => (2 / 3 : ℝ) ^ j)
      Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using h.const_mul A

/-- Eventual smallness: for every `ε > 0` the best price is
eventually below `ε` (the geometric clock price beats any fixed
positive tariff eventually). -/
theorem bestPrice_eventually_lt (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in Filter.atTop, bestPrice A j < ε :=
  (bestPrice_tendsto_zero A).eventually (gt_mem_nhds hε)

end HomogeneousSkeletonCore
