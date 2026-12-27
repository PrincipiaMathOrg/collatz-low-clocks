import Mathlib
import Collatz.Community.Ledger.CycleLemmaSurvivors

/-!
# Rotation lower bound `binom(H, o) ≤ H * W_H` for `o` least with `2^H < 3^o`
(n-8256a2b7db (e), delegate lean-a24f3beda527)

A binary word of length `H` is its set of one-positions `R ⊆ [0, H)`.
`W_H` counts *all* strict-survivor words of length `H`: every nonempty
prefix with `o_j` ones in `j` letters satisfies `2^j < 3^(o_j)`
(`CycleLemmaSurvivors.Survive`, with `pc R j = o_j`).  This is not
`CycleLemmaSurvivors.W H o`, which counts only the survivors with
exactly `o` ones; the exactly-`o` survivors are a subset of all
survivors, so `W H o ≤ W_H`.

The rotation argument itself is the landed
`CycleLemmaSurvivors.cycle_lemma`: `H.choose o ≤ H * W H o` whenever
`2^H < 3^o`.  Combining the two gives `H.choose o ≤ H * W_H` for every
such `o`, in particular for the least such `o` (the integer formulation
of `o = ceil(pH)`, `p = log 2 / log 3`: leastness plus `2^H < 3^o` is
exactly `0 < o - pH < 1`, since `2^H < 3^(o-1)` would fail).
No statement is weakened: the bound is proved for all `o` with
`2^H < 3^o`, and the least-`o` form is a corollary.
-/

namespace CollatzConjecture.RotationLowerBound

open Finset CollatzConjecture.CycleLemmaSurvivors

/-- All strict-survivor words of length `H` (any number of ones). -/
def WHset (H : ℕ) : Finset (Finset ℕ) := (range H).powerset.filter (Survive H)

/-- `W_H`: number of strict-survivor binary words of length `H`. -/
def WH (H : ℕ) : ℕ := (WHset H).card

theorem mem_WHset {H : ℕ} {R : Finset ℕ} :
    R ∈ WHset H ↔ R ⊆ range H ∧ Survive H R := by
  simp [WHset, Finset.mem_powerset]

/-- Survivors with exactly `o` ones are survivors: `W H o ≤ W_H`. -/
theorem W_le_WH (H o : ℕ) : W H o ≤ WH H := by
  unfold W WH
  apply Finset.card_le_card
  intro R hR
  rw [mem_WHset]
  unfold Wset at hR
  rw [Finset.mem_filter, Finset.mem_powersetCard] at hR
  exact ⟨hR.1.1, hR.2⟩

/-- Rotation lower bound, for every `o` with `2^H < 3^o`:
`binom(H, o) ≤ H * W_H`. -/
theorem choose_le_mul_WH {H o : ℕ} (h : 2 ^ H < 3 ^ o) :
    H.choose o ≤ H * WH H :=
  le_trans (cycle_lemma H o h) (Nat.mul_le_mul_left H (W_le_WH H o))

/-- A least `o` with `2^H < 3^o` exists (e.g. `o = H` works for `H ≥ 1`,
since `2^H < 3^H`; the bound below needs only existence). -/
theorem exists_least (H : ℕ) :
    ∃ o, 2 ^ H < 3 ^ o ∧ ∀ k, 2 ^ H < 3 ^ k → o ≤ k := by
  have hex : ∃ o, 2 ^ H < 3 ^ o := by
    refine ⟨H + 1, ?_⟩
    calc 2 ^ H ≤ 3 ^ H := Nat.pow_le_pow_left (by norm_num) H
      _ < 3 ^ (H + 1) := by
          rw [pow_succ]
          have : 0 < 3 ^ H := pow_pos (by norm_num) H
          omega
  exact ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min' hex hk⟩

/-- The delegated statement: for `H ≥ 1` and `o` the least natural with
`2^H < 3^o`, `binom(H, o) ≤ H * W_H`, i.e. `W_H ≥ binom(H, o) / H`. -/
theorem choose_le_mul_WH_of_least {H o : ℕ} (_hH : 1 ≤ H)
    (ho : 2 ^ H < 3 ^ o) (_hleast : ∀ k, 2 ^ H < 3 ^ k → o ≤ k) :
    H.choose o ≤ H * WH H :=
  choose_le_mul_WH ho

/-- Least-`o` bounds: `1 ≤ o ≤ H` for `H ≥ 1` (so `o = ceil(pH)` is a
genuine ones-count for a length-`H` word), and `2^H ≥ 3^(o-1)`. -/
theorem least_bounds {H o : ℕ} (hH : 1 ≤ H)
    (ho : 2 ^ H < 3 ^ o) (hleast : ∀ k, 2 ^ H < 3 ^ k → o ≤ k) :
    1 ≤ o ∧ o ≤ H ∧ 3 ^ (o - 1) ≤ 2 ^ H := by
  have ho1 : 1 ≤ o := by
    rcases Nat.eq_zero_or_pos o with rfl | h
    · rw [pow_zero] at ho
      have : 2 ≤ 2 ^ H := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ H := Nat.pow_le_pow_right (by norm_num) hH
      omega
    · exact h
  have hoH : o ≤ H := by
    apply hleast
    exact Nat.pow_lt_pow_left (by norm_num) (by omega : H ≠ 0)
  have hprev : 3 ^ (o - 1) ≤ 2 ^ H := by
    by_contra hc
    have hc' : 2 ^ H < 3 ^ (o - 1) := Nat.lt_of_not_le hc
    have := hleast (o - 1) hc'
    omega
  exact ⟨ho1, hoH, hprev⟩

#print axioms choose_le_mul_WH
#print axioms choose_le_mul_WH_of_least
#print axioms least_bounds

end CollatzConjecture.RotationLowerBound
