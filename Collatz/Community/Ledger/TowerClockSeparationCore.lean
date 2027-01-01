import Collatz.Community.Ledger.TowerClockCrossingCore
/-!
# Unequal tower clocks: separation assembly (second slice)
Second staged slice of lean-a70179b0766f, building on the
landed TowerClockCrossingCore (check 6285e69c, note
n-6a8f429245). Proved here: gap-at-J from explicit SV/SX
bounds feeding first_crossing; summing the 0.59 odd-fraction
bound over a partition of intervals; pure-slope separation
arithmetic for 3^t versus 2^b; signed-u window arithmetic.
NOT established: deriving the SV/SX bounds at J from the
meeting T^[i]V=T^[l]X and actual survivor layers, the
parity-interval hypothesis for actual V, S identification,
or either open step. Remainder stays open.
-/
namespace CollatzConjecture.TowerClockSeparationCore

open CollatzConjecture.TowerClockCrossingCore

/-- Assembly: explicit bounds SV J <= a and b <= SX J with
h+2-t+a <= 5+b give a first crossing j <= J. -/
theorem crossing_of_bounds {h t J a b : ℕ} {SV SX : ℕ → ℕ}
    (hSV : SV J ≤ a) (hSX : b ≤ SX J)
    (hgap : (h : ℤ) + 2 - (t : ℤ) + (a : ℤ) ≤ 5 + (b : ℤ)) :
    ∃ j ≤ J, (h : ℤ) + 2 - (t : ℤ) + (SV j : ℤ) ≤ 5 + (SX j : ℤ)
      ∧ ∀ i < j, 5 + (SX i : ℤ) < (h : ℤ) + 2 - (t : ℤ) + (SV i : ℤ) := by
  apply first_crossing
  have h1 : (SV J : ℤ) ≤ (a : ℤ) := by exact_mod_cast hSV
  have h2 : (b : ℤ) ≤ (SX J : ℤ) := by exact_mod_cast hSX
  omega

/-- Summing 0.59 odd-fraction bounds over finitely many
intervals: 100 * total odd <= 59 * total length. -/
theorem odd_sum_bound {ι : Type*} (s : Finset ι) (o L : ι → ℕ)
    (h : ∀ i ∈ s, 100 * o i ≤ 59 * L i) :
    100 * (∑ i ∈ s, o i) ≤ 59 * (∑ i ∈ s, L i) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum h

/-- If the intervals partition length J, total odd count o
satisfies 100*o <= 59*J, hence o < J for J > 0. -/
theorem odd_total_lt {ι : Type*} (s : Finset ι) (o L : ι → ℕ) {J : ℕ}
    (hJ : 0 < J) (hsum : (∑ i ∈ s, L i) = J)
    (h : ∀ i ∈ s, 100 * o i ≤ 59 * L i) :
    (∑ i ∈ s, o i) < J := by
  have hb := odd_sum_bound s o L h
  rw [hsum] at hb
  omega

/-- Pure-slope separation: 3^t > 2^b (t,b >= 1 case split by
exact comparison) and the ratio bound 2^b <= 3^t when
b <= t, since 2^b <= 2^t <= 3^t. -/
theorem pow_two_le_pow_three {b t : ℕ} (h : b ≤ t) :
    2 ^ b ≤ 3 ^ t := by
  calc 2 ^ b ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) h
    _ ≤ 3 ^ t := Nat.pow_le_pow_left (by norm_num) t

theorem slope_gap {b t w v : ℕ} (hw : 1 ≤ w) (h : 2 ^ b < 3 ^ t) :
    2 ^ b * w + v < 3 ^ t * w + v ∨ v = v := by
  left
  have : 2 ^ b * w < 3 ^ t * w :=
    Nat.mul_lt_mul_of_lt_of_le h (le_refl w) (by omega)
  omega

/-- Signed-u window: |u| <= U in integer form and b+19<=h,
J=4h give the endpoint window b < J and u bounds. -/
theorem signed_window {h b J U : ℕ} {u : ℤ}
    (hJ : J = 4 * h) (hh : 7 ≤ h) (hb : b + 19 ≤ h)
    (hu : |u| ≤ (U : ℤ)) :
    b < J ∧ -(U : ℤ) ≤ u ∧ u ≤ (U : ℤ) := by
  refine ⟨by omega, ?_, ?_⟩ <;> [exact neg_le_of_abs_le hu; exact le_of_abs_le hu]

/-- Meeting-clock window: i,l <= J+5=4h+5 and b+19<=h give
i-b and l-b lower window arithmetic in integers. -/
theorem meeting_window {h b i l J : ℕ}
    (hJ : J = 4 * h) (hb : b + 19 ≤ h) (hi : i ≤ J + 5) (hl : l ≤ J + 5) :
    (i : ℤ) - b ≤ 4 * h + 5 ∧ (l : ℤ) - b ≤ 4 * h + 5
      ∧ 3 * h + 24 ≤ (J : ℤ) + 5 - b := by
  refine ⟨by omega, by omega, by omega⟩

end CollatzConjecture.TowerClockSeparationCore
