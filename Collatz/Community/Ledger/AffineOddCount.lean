import Mathlib
import Collatz.Community.Ledger.SignedPrefixGate
import Collatz.Community.Ledger.TenHalvingMerger

/-!
# Binomial count of odd letters along an affine progression

`T = shortcutStep`. For `y` odd and any `x`, `u`, exactly `ℓ.choose a` of the `2^ℓ` values
`x + y t`, `u ≤ t < u + 2^ℓ`, have `a` odd letters among their first `ℓ` shortcut steps.

This is the exact counting claim of n-b7df0be760 ("the t with a given a have cardinal
ℓ.choose a"), for part lean-74fca00539ef. There `T^[F+r] X` at `j = z + 2^r t` is affine in `t`
with odd slope, so `exact_count_window` applies to it directly.
-/

namespace CollatzConjecture.AffineOddCount

open Finset CollatzConjecture.SignedPrefixGate

/-- Number of `t < 2^ℓ` with `a` odd letters among the first `ℓ` steps of `x + y t`. -/
def cnt (ℓ x y a : ℕ) : ℕ :=
  ∑ t ∈ range (2 ^ ℓ), if oddCount ℓ (x + y * t) = a then 1 else 0

theorem sum_two (f : ℕ → ℕ) : ∀ N : ℕ,
    ∑ t ∈ range (2 * N), f t = ∑ s ∈ range N, (f (2 * s) + f (2 * s + 1))
  | 0 => by simp
  | N + 1 => by
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_two f N, sum_range_succ]
    ring

theorem ev (ℓ n y s : ℕ) (hn : n % 2 = 0) :
    oddCount (ℓ + 1) (n + 2 * (y * s)) = oddCount ℓ (n / 2 + y * s) := by
  have h : (n + 2 * (y * s)) % 2 = 0 := by omega
  have e1 : oddCount (ℓ + 1) (n + 2 * (y * s)) =
      oddCount ℓ (shortcutStep (n + 2 * (y * s))) := by
    rw [oddCount, if_pos (Nat.even_iff.mpr h)]; omega
  rw [e1, TenHalvingMerger.step_of_even h]
  congr 1; omega

theorem od (ℓ n y s : ℕ) (hn : n % 2 = 1) :
    oddCount (ℓ + 1) (n + 2 * (y * s)) = oddCount ℓ ((3 * n + 1) / 2 + 3 * y * s) + 1 := by
  have h : (n + 2 * (y * s)) % 2 = 1 := by omega
  have ne : ¬ Even (n + 2 * (y * s)) := by rw [Nat.even_iff]; omega
  have e1 : oddCount (ℓ + 1) (n + 2 * (y * s)) =
      oddCount ℓ (shortcutStep (n + 2 * (y * s))) + 1 := by
    rw [oddCount, if_neg ne]; omega
  rw [e1, TenHalvingMerger.step_of_odd h, mul_assoc 3 y s]
  congr 2; omega

theorem odd_part (ℓ B y a : ℕ) :
    (∑ s ∈ range (2 ^ ℓ), if oddCount ℓ (B + 3 * y * s) + 1 = a then 1 else 0) =
      if a = 0 then 0 else cnt ℓ B (3 * y) (a - 1) := by
  rcases a with _ | b
  · simp
  · simp only [Nat.add_right_cancel_iff, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, cnt]

/-- **Exact count.** For `y` odd: `#{t < 2^ℓ : oddCount ℓ (x + y t) = a} = ℓ.choose a`. -/
theorem cnt_eq : ∀ (ℓ x y a : ℕ), y % 2 = 1 → cnt ℓ x y a = ℓ.choose a
  | 0, x, y, a, _ => by
    rcases a with _ | b <;> simp [cnt, oddCount]
  | ℓ + 1, x, y, a, hy => by
    have h3 : (3 * y) % 2 = 1 := by omega
    have ih1 := fun z b => cnt_eq ℓ z y b hy
    have ih3 := fun z b => cnt_eq ℓ z (3 * y) b h3
    have pas : (ℓ + 1).choose a = ℓ.choose a + if a = 0 then 0 else ℓ.choose (a - 1) := by
      rcases a with _ | b
      · simp
      · simp [Nat.choose_succ_succ', add_comm]
    rw [cnt, pow_succ, mul_comm, sum_two]
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx
    · have hxy : (x + y) % 2 = 1 := by omega
      have : ∀ s ∈ range (2 ^ ℓ),
          ((if oddCount (ℓ + 1) (x + y * (2 * s)) = a then 1 else 0) +
            (if oddCount (ℓ + 1) (x + y * (2 * s + 1)) = a then 1 else 0)) =
          (if oddCount ℓ (x / 2 + y * s) = a then 1 else 0) +
            (if oddCount ℓ ((3 * (x + y) + 1) / 2 + 3 * y * s) + 1 = a then 1 else 0) := by
        intro s _
        rw [show x + y * (2 * s) = x + 2 * (y * s) by ring,
          show x + y * (2 * s + 1) = (x + y) + 2 * (y * s) by ring, ev ℓ x y s hx,
          od ℓ (x + y) y s hxy]
      rw [sum_congr rfl this, sum_add_distrib, odd_part]
      have e := ih1 (x / 2) a
      rw [cnt] at e
      rw [e, pas]
      rcases a with _ | b
      · simp
      · simp only [Nat.succ_ne_zero, if_false, ih3]
    · have hxy : (x + y) % 2 = 0 := by omega
      have : ∀ s ∈ range (2 ^ ℓ),
          ((if oddCount (ℓ + 1) (x + y * (2 * s)) = a then 1 else 0) +
            (if oddCount (ℓ + 1) (x + y * (2 * s + 1)) = a then 1 else 0)) =
          (if oddCount ℓ ((x + y) / 2 + y * s) = a then 1 else 0) +
            (if oddCount ℓ ((3 * x + 1) / 2 + 3 * y * s) + 1 = a then 1 else 0) := by
        intro s _
        rw [show x + y * (2 * s) = x + 2 * (y * s) by ring,
          show x + y * (2 * s + 1) = (x + y) + 2 * (y * s) by ring, od ℓ x y s hx,
          ev ℓ (x + y) y s hxy, add_comm]
      rw [sum_congr rfl this, sum_add_distrib, odd_part]
      have e := ih1 ((x + y) / 2) a
      rw [cnt] at e
      rw [e, pas]
      rcases a with _ | b
      · simp
      · simp only [Nat.succ_ne_zero, if_false, ih3]

/-- The same count over any window `u ≤ t < u + 2^ℓ`, as a `Finset` cardinality. -/
theorem exact_count_window (ℓ x y u a : ℕ) (hy : y % 2 = 1) :
    ((Finset.Ico u (u + 2 ^ ℓ)).filter (fun t => oddCount ℓ (x + y * t) = a)).card =
      ℓ.choose a := by
  rw [Finset.card_filter, ← cnt_eq ℓ (x + y * u) y a hy, cnt,
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  refine sum_congr rfl fun t _ => ?_
  rw [show x + y * (u + t) = x + y * u + y * t by ring]

/-- `ℓ = 289`, the instance named in lean-74fca00539ef (with `r = 600`, window `2^ℓ ≤ t`). -/
theorem count_289 (x y a : ℕ) (hy : y % 2 = 1) :
    ((Finset.Ico (2 ^ 289) (2 ^ 290)).filter (fun t => oddCount 289 (x + y * t) = a)).card =
      Nat.choose 289 a := by
  have := exact_count_window 289 x y (2 ^ 289) a hy
  rwa [show 2 ^ 289 + 2 ^ 289 = 2 ^ 290 by rw [pow_succ 2 289]; ring] at this

end CollatzConjecture.AffineOddCount
