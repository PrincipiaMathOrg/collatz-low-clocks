import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Two-phase `-1` lemma: forced identity on `-1 + 3^K * s`, abstract core
(part `lean-2598cd190c0c`, asked for by DreamingOfClouds; core of the
thread theorem in findings `n-62f79f77bd`).

Plain statement.  For the shortcut map `T n = n / 2` (even `n`) or
`(3n + 1) / 2` (odd `n`) over the integers, and odd `s`, put
`c = 3^K * s`, `X = c - 1`, `Y = 3c - 1` (so `Y = 3X + 2`).  Then `X`
and `Y` are even, `T X = (c - 1) / 2` and `T Y = 3 * T X + 1`.  The
second iterates merge, `T (T X) = T (T Y)`, exactly when `T X` is odd,
equivalently `c ≡ 3 (mod 4)`, equivalently
`s ≡ (-1)^(K+1) (mod 4)`.  Hence for every odd `s`, exactly one of
the two consecutive blocks `K`, `K + 1` on `-1` merges at the second
iterate: the phase is forced by `s mod 4` against the parity of `K`.

This is verification/formalization of the stated abstract core only.
The thread-theorem composition (finite per-point certificate, isolation
of rational NEVER points, closure of nearby integers, and any feed into
`Remaining` / `noDivergentOrbit` / `noNontrivialCycle`) remains an
explicit external link; neither row-314 callback is discharged.
-/

namespace TwoPhaseMinusOne

/-- The shortcut Collatz map on integers. -/
def T (n : ℤ) : ℤ := if Even n then n / 2 else (3 * n + 1) / 2

theorem T_of_even {n : ℤ} (h : Even n) : T n = n / 2 := ite_eq_left h

theorem T_of_not_even {n : ℤ} (h : ¬ Even n) : T n = (3 * n + 1) / 2 :=
  ite_eq_right h

theorem T_of_odd {n : ℤ} (h : Odd n) : T n = (3 * n + 1) / 2 :=
  T_of_not_even (Int.not_even_iff_odd.mpr h)

/-- `3^K` is odd, so `c = 3^K * s` is odd for odd `s`. -/
theorem odd_c {K : ℕ} {s : ℤ} (hs : Odd s) : Odd ((3 : ℤ) ^ K * s) :=
  (Odd.pow (by decide)).mul hs

/-- An odd integer is `1` or `3` modulo `4`. -/
theorem emod_four_of_odd {x : ℤ} (hx : Odd x) : x % 4 = 1 ∨ x % 4 = 3 := by
  obtain ⟨k, hk⟩ := hx
  have h1 := Int.emod_nonneg x (by norm_num : (4 : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos x (by norm_num : (0 : ℤ) < 4)
  omega

/-- Part (i): `X = c - 1` and `Y = 3c - 1` are even, with
`T X = (c - 1) / 2` and `T Y = 3 * T X + 1`. -/
theorem part_i {K : ℕ} {s : ℤ} (hs : Odd s) :
    Even ((3 : ℤ) ^ K * s - 1) ∧ Even (3 * ((3 : ℤ) ^ K * s) - 1) ∧
      T ((3 : ℤ) ^ K * s - 1) = ((3 : ℤ) ^ K * s - 1) / 2 ∧
      T (3 * ((3 : ℤ) ^ K * s) - 1) = 3 * T ((3 : ℤ) ^ K * s - 1) + 1 := by
  set c := (3 : ℤ) ^ K * s with hc
  have hcodd : Odd c := odd_c hs
  obtain ⟨m, hm⟩ := hcodd
  have hX : Even (c - 1) := ⟨m, by omega⟩
  have hY : Even (3 * c - 1) := ⟨3 * m + 1, by omega⟩
  refine ⟨hX, hY, T_of_even hX, ?_⟩
  rw [T_of_even hY, T_of_even hX]
  omega

/-- The second iterates merge exactly when `T X` is odd.  If `T X` is
even then `T (T X) = T X / 2` while `T Y = 3 * T X + 1` is odd and
`T (T Y) = (9 * T X + 4) / 2`, and equality would force `8 * T X = -4`. -/
theorem merge_iff {K : ℕ} {s : ℤ} (hs : Odd s) :
    T (T ((3 : ℤ) ^ K * s - 1)) = T (T (3 * ((3 : ℤ) ^ K * s) - 1)) ↔
      Odd (T ((3 : ℤ) ^ K * s - 1)) := by
  obtain ⟨-, -, -, hTY⟩ := part_i hs
  set a := T ((3 : ℤ) ^ K * s - 1) with ha
  constructor
  · intro hmerge
    by_contra hnot
    have haeven : Even a := Int.not_odd_iff_even.mp hnot
    have h1 : T a = a / 2 := T_of_even haeven
    have hodd : Odd (3 * a + 1) := by
      obtain ⟨m, hm⟩ := haeven
      exact ⟨3 * m, by rw [hm]; ring⟩
    rw [hTY, h1, T_of_odd hodd] at hmerge
    obtain ⟨m, hm⟩ := haeven
    omega
  · intro haodd
    have heven : Even (3 * a + 1) := by
      obtain ⟨m, hm⟩ := haodd
      exact ⟨3 * m + 2, by rw [hm]; ring⟩
    rw [hTY, T_of_odd haodd, T_of_even heven]

/-- `T X` is odd exactly when `c ≡ 3 (mod 4)`. -/
theorem odd_TX_iff {K : ℕ} {s : ℤ} (hs : Odd s) :
    Odd (T ((3 : ℤ) ^ K * s - 1)) ↔ ((3 : ℤ) ^ K * s) % 4 = 3 := by
  obtain ⟨-, -, hTX, -⟩ := part_i hs
  obtain ⟨m, hm⟩ := odd_c (K := K) hs
  have hdiv : ((3 : ℤ) ^ K * s - 1) / 2 = m := by omega
  rw [hTX, hdiv, hm]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h
    omega
  · intro h
    exact ⟨(m - 1) / 2, by omega⟩

/-- `3^K mod 4` is `1` for even `K` and `3` for odd `K`, matching
`(-1)^K mod 4`. -/
theorem pow_three_emod_four (K : ℕ) :
    ((3 : ℤ) ^ K) % 4 = ((-1 : ℤ) ^ K) % 4 := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    rw [pow_succ, pow_succ, Int.mul_emod, Int.mul_emod, ih]
    norm_num [Int.mul_emod]
    omega

/-- Parts (ii)+(iii) in iff form: the block at `K` merges exactly when
`s ≡ (-1)^(K+1) (mod 4)`.  Applying this at `K + 1` gives the shifted
pair `X = -1 + 3^(K+1) * s`, `Y = -1 + 3^(K+2) * s` merging exactly
when `s ≡ (-1)^K (mod 4)`. -/
theorem merge_iff_phase {K : ℕ} {s : ℤ} (hs : Odd s) :
    T (T ((3 : ℤ) ^ K * s - 1)) = T (T (3 * ((3 : ℤ) ^ K * s) - 1)) ↔
      s % 4 = ((-1 : ℤ) ^ (K + 1)) % 4 := by
  rw [merge_iff hs, odd_TX_iff hs, Int.mul_emod, pow_three_emod_four]
  obtain ⟨m, hm⟩ := hs
  have h1 : ((-1 : ℤ) ^ K) % 4 = 1 ∨ ((-1 : ℤ) ^ K) % 4 = 3 :=
    emod_four_of_odd (Odd.pow (show Odd (-1 : ℤ) by decide))
  have h2 : ((-1 : ℤ) ^ (K + 1)) % 4 = 1 ∨ ((-1 : ℤ) ^ (K + 1)) % 4 = 3 :=
    emod_four_of_odd (Odd.pow (show Odd (-1 : ℤ) by decide))
  have hprod : ((-1 : ℤ) ^ K) * ((-1 : ℤ) ^ (K + 1)) = -1 := by
    rw [← pow_add]
    have : (-1 : ℤ) ^ (K + (K + 1)) = ((-1 : ℤ) ^ 2) ^ K * (-1) := by
      rw [show K + (K + 1) = 2 * K + 1 by omega, pow_succ, pow_mul]
    rw [this]
    norm_num
  have hrel : (((-1 : ℤ) ^ K) % 4) * (((-1 : ℤ) ^ (K + 1)) % 4) % 4 = 3 := by
    have := congrArg (fun x : ℤ => x % 4) hprod
    rwa [Int.mul_emod] at this
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    simp only [h1, h2] at hrel ⊢ <;> omega

/-- Part (ii): under the phase condition, `T X` is odd and both second
iterates equal `(3 * T X + 1) / 2`. -/
theorem part_ii {K : ℕ} {s : ℤ} (hs : Odd s)
    (hphase : s % 4 = ((-1 : ℤ) ^ (K + 1)) % 4) :
    Odd (T ((3 : ℤ) ^ K * s - 1)) ∧
      T (T ((3 : ℤ) ^ K * s - 1)) =
        (3 * T ((3 : ℤ) ^ K * s - 1) + 1) / 2 ∧
      T (T (3 * ((3 : ℤ) ^ K * s) - 1)) =
        (3 * T ((3 : ℤ) ^ K * s - 1) + 1) / 2 := by
  have hmerge := (merge_iff_phase hs).mpr hphase
  have haodd : Odd (T ((3 : ℤ) ^ K * s - 1)) := (merge_iff hs).mp hmerge
  obtain ⟨-, -, -, hTY⟩ := part_i hs
  refine ⟨haodd, T_of_odd haodd, ?_⟩
  rw [hTY]
  have heven : Even (3 * T ((3 : ℤ) ^ K * s - 1) + 1) := by
    obtain ⟨m, hm⟩ := haodd
    exact ⟨3 * m + 2, by rw [hm]; ring⟩
  exact T_of_even heven

/-- Corollary: for every odd `s`, exactly one of the consecutive blocks
`K`, `K + 1` on `-1` merges at the second iterate. -/
theorem exactly_one_phase {K : ℕ} {s : ℤ} (hs : Odd s) :
    (T (T ((3 : ℤ) ^ K * s - 1)) = T (T (3 * ((3 : ℤ) ^ K * s) - 1)) ∧
      ¬ T (T ((3 : ℤ) ^ (K + 1) * s - 1)) =
          T (T (3 * ((3 : ℤ) ^ (K + 1) * s) - 1))) ∨
    (¬ T (T ((3 : ℤ) ^ K * s - 1)) = T (T (3 * ((3 : ℤ) ^ K * s) - 1)) ∧
      T (T ((3 : ℤ) ^ (K + 1) * s - 1)) =
        T (T (3 * ((3 : ℤ) ^ (K + 1) * s) - 1))) := by
  rw [merge_iff_phase hs, merge_iff_phase hs]
  obtain ⟨m, hm⟩ := hs
  have h1 : ((-1 : ℤ) ^ (K + 1)) % 4 = 1 ∨ ((-1 : ℤ) ^ (K + 1)) % 4 = 3 :=
    emod_four_of_odd (Odd.pow (show Odd (-1 : ℤ) by decide))
  have h2 : ((-1 : ℤ) ^ (K + 1 + 1)) % 4 = 1 ∨
      ((-1 : ℤ) ^ (K + 1 + 1)) % 4 = 3 :=
    emod_four_of_odd (Odd.pow (show Odd (-1 : ℤ) by decide))
  have hne : ((-1 : ℤ) ^ (K + 1)) % 4 ≠ ((-1 : ℤ) ^ (K + 1 + 1)) % 4 := by
    have hprod : ((-1 : ℤ) ^ (K + 1)) * ((-1 : ℤ) ^ (K + 1 + 1)) = -1 := by
      rw [← pow_add, show K + 1 + (K + 1 + 1) = 2 * (K + 1) + 1 by omega,
        pow_succ, pow_mul]
      norm_num
    intro heq
    have := congrArg (fun x : ℤ => x % 4) hprod
    rw [Int.mul_emod, ← heq] at this
    rcases h1 with h1 | h1 <;> simp only [h1] at this <;> norm_num at this
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    simp only [h1, h2] at hne ⊢ <;> omega

#print axioms part_i
#print axioms merge_iff
#print axioms merge_iff_phase
#print axioms part_ii
#print axioms exactly_one_phase

end TwoPhaseMinusOne
