import Collatz.Community.Ledger.SparseReverseClock
import Collatz.Community.Ledger.FitsCylinderSparse

/-!
# Digit D subcylinder in C(1,11): Short 100, and Paid on Fits

`D = {k = A + 3^80 * t}` for the explicit residue
`A = 141316575045066465483437001643628682541 < 3^80`, `A ≡ 1 [MOD 3^11]`,
so `D ⊆ C(1,11) = {k ≡ 1 mod 3^11}` and `D` is one of the `3^69`
subclasses of `C(1,11)` (fraction `3^-69`).

This is the explicit instance of the digit phase at `a = 1`, `e = 11`:
reverse digit path `j = [1,5,1,1,2,2,2,2,2,4,1,2,2,1,3]` (15 steps,
total clock `g = 31`, endpoint `y = 207133`), followed by a 69-step odd
tail; total clock `100`.  The affine witness is
`u(t) = u0 + 2^104 * t` with
`u0 = 19391538856007126596293824086015`, satisfying
`shortcutStep^[100] (u t) = 9 * buyer (A + 3^80 * t) - 1` and the cash
bound `196609 * u t < buyer (A + 3^80 * t)` (ratio tends to
`196609 * 2^104 / (144 * 3^80) ≈ 1.87e-4`).

Hence `Short 100 k` on all of `D`, and on `D ∩ Fits N` the landed
`SparseReverseClock.mix` / `mixed_paid` give `Mixed (buyer k)` and
`Paid (buyer k)`, with `S (buyer k)` from
`FitsCylinderSparse.fits_oorWitness` / `oorWitness_S`.
-/

namespace CollatzConjecture.DigitDSubcylinderPaid

open SparseReverseBlocks (buyer)
open Row314ReverseTernary

set_option maxHeartbeats 900000
set_option maxRecDepth 25000

/-- The explicit digit-D residue mod `3^80`. -/
def A : ℕ := 141316575045066465483437001643628682541

/-- The affine Short witness at `t = 0`. -/
def u0 : ℕ := 19391538856007126596293824086015

theorem A_lt : A < 3 ^ 80 := by decide +kernel

theorem A_mod : A % 177147 = 1 := by decide +kernel

/-- `D ⊆ C(1,11)`: every `k = A + 3^80 * t` satisfies `k % 3^11 = 1`. -/
theorem mem_C (t : ℕ) : (A + 3 ^ 80 * t) % 177147 = 1 := by
  have h : A + 3 ^ 80 * t = A + 177147 * (3 ^ 69 * t) := by ring
  rw [h, Nat.add_mul_mod_self_left]
  exact A_mod

private theorem add_lt_add_mul_le {a b c d t : ℕ} (h1 : a < b) (h2 : c ≤ d) :
    a + c * t < b + d * t :=
  Nat.add_lt_add_of_lt_of_le h1 (Nat.mul_le_mul h2 (Nat.le_refl t))

/-- Short 100 on the whole digit-D subcylinder. -/
theorem short100 (t : ℕ) : SparseReverseClock.Short 100 (A + 3 ^ 80 * t) := by
  refine ⟨u0 + 2 ^ 104 * t, by unfold u0; positivity, ?_, ?_⟩
  · -- cash: 196609 * u t < buyer (A + 3^80 * t)
    have h1 : 196609 * u0 < buyer A := by
      unfold buyer A u0; decide +kernel
    have h2 : 196609 * 2 ^ 104 ≤ 144 * 3 ^ 80 := by decide +kernel
    have h := add_lt_add_mul_le h1 h2 (t := t)
    have e1 : 196609 * (u0 + 2 ^ 104 * t) = 196609 * u0 + (196609 * 2 ^ 104) * t := by
      ring
    have e2 : buyer (A + 3 ^ 80 * t) = buyer A + (144 * 3 ^ 80) * t := by
      unfold buyer; ring
    rw [e1, e2]
    exact h
  · -- orbit: shortcutStep^[100] (u t) = 9 * buyer (A + 3^80 * t) - 1
    have form : u0 + 2 ^ 104 * t = u0 + 2 ^ 100 * (16 * t) := by ring
    rw [form, shortcutIterate_add_pow,
      show shortcutStep^[100] u0 = 9 * buyer A - 1 by
        unfold buyer A u0; decide +kernel,
      show shortcutSlope 100 u0 = 3 ^ 84 by
        unfold u0; decide +kernel]
    have hcoef : 3 ^ 84 * 16 = 1296 * 3 ^ 80 := by decide +kernel
    have ht : 3 ^ 84 * (16 * t) = (1296 * 3 ^ 80) * t := by
      calc 3 ^ 84 * (16 * t) = (3 ^ 84 * 16) * t := by ring
      _ = (1296 * 3 ^ 80) * t := by rw [hcoef]
    rw [ht]
    unfold buyer
    calc 9 * (10 + 144 * A) - 1 + (1296 * 3 ^ 80) * t
        = (9 * (10 + 144 * A) + (1296 * 3 ^ 80) * t) - 1 := by
          have hpos : 1 ≤ 9 * (10 + 144 * A) := by unfold A; omega
          omega
      _ = 9 * (10 + 144 * (A + 3 ^ 80 * t)) - 1 := by
          congr 1
          ring

/-- Mixed on `D ∩ Fits N`, via the landed `mix` (lower arm is `low`). -/
theorem mixed_of_fits {N t : ℕ}
    (fit : SparseReverseBlocks.Fits N (A + 3 ^ 80 * t)) :
    SparseReverseClock.Mixed (buyer (A + 3 ^ 80 * t)) :=
  SparseReverseClock.mix fit (short100 t)

/-- Paid on `D ∩ Fits N`, via the landed `mixed_paid`;
`S (buyer k)` comes from Fits through `oorWitness`. -/
theorem paid_of_fits {N t : ℕ}
    (fit : SparseReverseBlocks.Fits N (A + 3 ^ 80 * t)) :
    SparseReversePaid.Paid (buyer (A + 3 ^ 80 * t)) := by
  have fit' : SparseCylinderFitsCount.Fits N (A + 3 ^ 80 * t) := fit
  have hS : TriplingMersenneSupport.S (buyer (A + 3 ^ 80 * t)) :=
    (FitsCylinderSparse.oorWitness_S (FitsCylinderSparse.fits_oorWitness fit')).2
  exact SparseReverseClock.mixed_paid hS (mixed_of_fits fit)

#print axioms short100
#print axioms paid_of_fits

end CollatzConjecture.DigitDSubcylinderPaid
