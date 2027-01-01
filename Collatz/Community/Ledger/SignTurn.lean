import Mathlib
import Collatz.Community.Ledger.TerrasRounds

/-!
# Forced sign turns and sign-preserving fillers

The two combinatorial facts behind the sign-change cycle test (general chat msg de6fd161).

* `sign_turn`: an `n`-periodic integer sequence with no zero term and zero sum over a period
  has a turn `0 < d i`, `d (i+1) < 0` with `i < n`.
* `filler_sign`: a common parity string preserves order: `T^ℓ y < T^ℓ (y + 2^ℓ w)` for `w ≥ 1`,
  and the difference becomes exactly `3^J w`.

With `TurnClass.turn_class` (every turn across a five-odd eight-step tile is `(A, B, 1, 4)`) and
`TurnGap` (neither kind of gap delivers difference `1`), these are the pieces of the
"broader family" exclusion in that post.
-/

namespace CollatzConjecture.SignTurn


open Finset CollatzConjecture.SignedPrefixGate

theorem sign_turn (n : ℕ) (hn : 0 < n) (d : ℕ → ℤ) (hper : ∀ i, d (i + n) = d i)
    (hsum : ∑ i ∈ range n, d i = 0) (hne : ∀ i, d i ≠ 0) :
    ∃ i < n, 0 < d i ∧ d (i + 1) < 0 := by
  by_contra hno
  push_neg at hno
  -- every positive term is followed by a positive term (for indices below n, then all)
  have hmod : ∀ i, d i = d (i % n) := by
    intro i
    conv_lhs => rw [← Nat.mod_add_div i n]
    generalize i / n = q
    induction q with
    | zero => simp
    | succ q ih => rw [show i % n + n * (q + 1) = (i % n + n * q) + n by ring, hper, ih]
  have step : ∀ i, 0 < d i → 0 < d (i + 1) := by
    intro i hi
    have h1 := hno (i % n) (Nat.mod_lt _ hn) (by rwa [← hmod])
    have h2 : d (i + 1) = d (i % n + 1) := by
      rw [hmod (i + 1), hmod (i % n + 1), Nat.mod_add_mod]
    rw [h2]
    rcases lt_trichotomy (d (i % n + 1)) 0 with h | h | h
    · exact absurd h (not_lt.mpr h1)
    · exact absurd h (hne _)
    · exact h
  -- some term is positive
  obtain ⟨j, hj⟩ : ∃ j, 0 < d j := by
    by_contra hneg
    push_neg at hneg
    have : ∑ i ∈ range n, d i < 0 := by
      apply sum_neg (fun i _ => lt_of_le_of_ne (hneg i) (hne i))
      exact ⟨0, mem_range.mpr hn⟩
    linarith
  have all : ∀ k, 0 < d (j + k) := by
    intro k
    induction k with
    | zero => simpa using hj
    | succ k ih => rw [← add_assoc]; exact step _ ih
  have : 0 < ∑ i ∈ range n, d i := by
    apply sum_pos (fun i _ => ?_) ⟨0, mem_range.mpr hn⟩
    rw [hmod i]
    have hk := all (n - j % n + i % n)
    rw [hmod] at hk
    have e : (j + (n - j % n + i % n)) % n = i % n := by
      have hjn := Nat.mod_lt j hn
      have : j + (n - j % n + i % n) = n * (j / n + 1) + i % n := by
        have := Nat.mod_add_div j n
        zify [hjn.le] at this ⊢
        linarith
      rw [this, Nat.mul_add_mod, Nat.mod_mod]
    rwa [e] at hk
  linarith

theorem filler_sign (ℓ y w : ℕ) :
    shortcutStep^[ℓ] (y + 2 ^ ℓ * w) = shortcutStep^[ℓ] y + 3 ^ oddCount ℓ y * w :=
  TerrasRounds.shift ℓ y w

theorem filler_lt {ℓ y w : ℕ} (hw : 1 ≤ w) :
    shortcutStep^[ℓ] y < shortcutStep^[ℓ] (y + 2 ^ ℓ * w) := by
  rw [filler_sign]
  have : 0 < 3 ^ oddCount ℓ y * w := Nat.mul_pos (by positivity) hw
  omega

end CollatzConjecture.SignTurn
