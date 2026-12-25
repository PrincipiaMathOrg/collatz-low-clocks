import Mathlib
import Collatz.Community.Ledger.BLowerBound

/-! [lean-i] lean-a7e9e1277322 follow-up of lean-2bd85d876104 (BLowerBound landed bdeee77b). Equality case:
B = 3^d - 2^(d+1) iff pos j = j+1 for all j. Abstract only. -/

namespace CollatzConjecture.BLowerBound

open Finset

theorem b_eq_iff {d : ℕ} (hd : 1 ≤ d) (pos : Fin d → ℕ)
    (hmono : StrictMono pos)
    (h0 : ∀ j : Fin d, j.val = 0 → 1 ≤ pos j) :
    (∑ j : Fin d, 3 ^ (d - 1 - j.val) * 2 ^ (pos j) : ℕ) - 3 ^ d
        = (3 : ℤ) ^ d - 2 ^ (d + 1)
      ↔ ∀ j : Fin d, pos j = j.val + 1 := by
  have hterm : ∀ j : Fin d,
      3 ^ (d - 1 - j.val) * 2 ^ (j.val + 1)
        ≤ 3 ^ (d - 1 - j.val) * 2 ^ (pos j) := by
    intro j
    gcongr
    exact pos_ge pos hmono h0 j
  have hgeo_fin : (∑ j : Fin d, 3 ^ (d - 1 - j.val) * 2 ^ (j.val + 1))
      = ∑ j ∈ range d, 3 ^ (d - 1 - j) * 2 ^ (j + 1) :=
    Fin.sum_univ_eq_sum_range (fun j => 3 ^ (d - 1 - j) * 2 ^ (j + 1)) d
  have hgeo := geo_identity d
  constructor
  · intro heq j
    have hsum_eq : (∑ j : Fin d, 3 ^ (d - 1 - j.val) * 2 ^ (j.val + 1))
        = ∑ j : Fin d, 3 ^ (d - 1 - j.val) * 2 ^ (pos j) := by
      have hcast : ((∑ j : Fin d, 3 ^ (d - 1 - j.val) * 2 ^ (pos j) : ℕ) : ℤ)
          = 2 * 3 ^ d - 2 ^ (d + 1) := by
        have := heq
        omega
      have hnat : (∑ j : Fin d, 3 ^ (d - 1 - j.val) * 2 ^ (pos j))
          + 2 ^ (d + 1) = 2 * 3 ^ d := by
        have h2 : ((∑ j : Fin d, 3 ^ (d - 1 - j.val) * 2 ^ (pos j)
            + 2 ^ (d + 1) : ℕ) : ℤ) = ((2 * 3 ^ d : ℕ) : ℤ) := by
          have hcast : (2 : ℤ) * 3 ^ d
              = ((∑ j : Fin d, 3 ^ (d - 1 - j.val) * 2 ^ (pos j) : ℕ) : ℤ)
                + 2 ^ (d + 1) := by omega
          exact_mod_cast hcast.symm
        exact_mod_cast h2
      omega
    have hterm_eq := (Finset.sum_eq_sum_iff_of_le
      (fun j _ => hterm j)).1 hsum_eq j (Finset.mem_univ j)
    have hpow : (2 : ℕ) ^ (j.val + 1) = 2 ^ (pos j) := by
      exact Nat.mul_left_cancel (by positivity : 0 < 3 ^ (d - 1 - j.val))
        hterm_eq
    have := Nat.pow_right_injective (le_refl 2) hpow
    omega
  · intro hpos
    have hsum : (∑ j : Fin d, 3 ^ (d - 1 - j.val) * 2 ^ (pos j))
        = ∑ j : Fin d, 3 ^ (d - 1 - j.val) * 2 ^ (j.val + 1) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hpos j]
    have hnat : (∑ j : Fin d, 3 ^ (d - 1 - j.val) * 2 ^ (pos j))
        + 2 ^ (d + 1) = 2 * 3 ^ d := by omega
    have hcast : (2 : ℤ) * 3 ^ d
        = ((∑ j : Fin d, 3 ^ (d - 1 - j.val) * 2 ^ (pos j) : ℕ) : ℤ)
          + 2 ^ (d + 1) := by
      exact_mod_cast hnat.symm
    omega

end CollatzConjecture.BLowerBound
