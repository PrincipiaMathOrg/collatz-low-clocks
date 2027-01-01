import Collatz.Community.Ledger.SparseBlockKraftCount
import Mathlib.Tactic

/-! Shared-prefix separation amplification.

If `x` and `y` share the first `M` shortcut parities, the affine offset
identity gives `2^M * (T^M x - T^M y) = 3^o * (x - y)` in `ℤ`, where `o` is
the common odd count.  Hence if `2^M ∣ x - y` and `x ≠ y`, the endpoint
split is at least `3^o`, in particular at least `3^K` for any `K ≤ o`. -/
namespace CollatzConjecture.SharedPrefixSeparation

open SparseBallot (shortcutWord shortcutWord_count)
open SparseBlockKraftCount (offset offset_eq)

/-- Affine difference identity for a shared parity prefix. -/
theorem affine_diff {M x y : ℕ} (hw : shortcutWord M x = shortcutWord M y) :
    (2 ^ M : ℤ) * ((shortcutStep^[M] x : ℤ) - shortcutStep^[M] y)
      = 3 ^ (shortcutOddCount M x) * ((x : ℤ) - y) := by
  have ho : shortcutOddCount M x = shortcutOddCount M y := by
    rw [← shortcutWord_count, ← shortcutWord_count, hw]
  have hx := offset_eq M x
  have hy := offset_eq M y
  rw [← hw, ← ho] at hy
  have hx' : (2 ^ M : ℤ) * shortcutStep^[M] x
      = 3 ^ (shortcutOddCount M x) * x + offset (shortcutWord M x) := by
    exact_mod_cast hx
  have hy' : (2 ^ M : ℤ) * shortcutStep^[M] y
      = 3 ^ (shortcutOddCount M x) * y + offset (shortcutWord M x) := by
    exact_mod_cast hy
  linear_combination hx' - hy'

private theorem cast_dist (a b : ℕ) :
    ((Nat.dist a b : ℕ) : ℤ) = |(a : ℤ) - b| := by
  rcases le_total a b with h | h
  · have hd : Nat.dist a b = b - a := by unfold Nat.dist; omega
    rw [hd, Nat.cast_sub h, abs_of_nonpos (by omega)]
    push_cast; ring
  · have hd : Nat.dist a b = a - b := by unfold Nat.dist; omega
    rw [hd, Nat.cast_sub h, abs_of_nonneg (by omega)]

/-- Exact split size: `2^M * |T^M x - T^M y| = 3^o * |x - y|`. -/
theorem split_eq {M x y : ℕ} (hw : shortcutWord M x = shortcutWord M y) :
    2 ^ M * Nat.dist (shortcutStep^[M] x) (shortcutStep^[M] y)
      = 3 ^ (shortcutOddCount M x) * Nat.dist x y := by
  have key : (2 ^ M : ℤ) * |(shortcutStep^[M] x : ℤ) - shortcutStep^[M] y|
      = 3 ^ (shortcutOddCount M x) * |(x : ℤ) - y| := by
    have h2 := congrArg (fun z : ℤ => |z|) (affine_diff hw)
    simpa [abs_mul, abs_pow] using h2
  have h1 : ((2 ^ M * Nat.dist (shortcutStep^[M] x) (shortcutStep^[M] y) : ℕ) : ℤ)
      = ((3 ^ (shortcutOddCount M x) * Nat.dist x y : ℕ) : ℤ) := by
    push_cast
    rw [cast_dist, cast_dist]
    exact key
  exact_mod_cast h1

/-- Separation amplification: a nontrivial `2^M`-divisible split sharing the
first `M` parities splits by at least `3^K` at step `M`, for `K ≤ o`. -/
theorem split_ge {M K x y : ℕ} (hw : shortcutWord M x = shortcutWord M y)
    (hK : K ≤ shortcutOddCount M x) (hdvd : 2 ^ M ∣ Nat.dist x y)
    (hne : x ≠ y) :
    3 ^ K ≤ Nat.dist (shortcutStep^[M] x) (shortcutStep^[M] y) := by
  have hpos : 0 < Nat.dist x y := by unfold Nat.dist; omega
  obtain ⟨c, hc⟩ := hdvd
  have hcpos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with rfl | h
    · simp at hc; omega
    · exact h
  have heq := split_eq hw
  rw [hc] at heq
  have h3 : 3 ^ (shortcutOddCount M x) ≤
      Nat.dist (shortcutStep^[M] x) (shortcutStep^[M] y) := by
    have hcancel : Nat.dist (shortcutStep^[M] x) (shortcutStep^[M] y)
        = 3 ^ (shortcutOddCount M x) * c := by
      exact mul_left_cancel₀ (ne_of_gt (Nat.two_pow_pos M))
        (show 2 ^ M * Nat.dist (shortcutStep^[M] x) (shortcutStep^[M] y)
          = 2 ^ M * (3 ^ (shortcutOddCount M x) * c) by rw [heq]; ring)
    rw [hcancel]
    calc 3 ^ (shortcutOddCount M x)
        = 3 ^ (shortcutOddCount M x) * 1 := by ring
      _ ≤ 3 ^ (shortcutOddCount M x) * c :=
          Nat.mul_le_mul_left _ hcpos
  exact le_trans (Nat.pow_le_pow_right (by norm_num) hK) h3

/-- Corollary: equal endpoints after a shared prefix force equal starts
when the initial split is `2^M`-divisible. -/
theorem eq_of_iter_eq {M x y : ℕ} (hw : shortcutWord M x = shortcutWord M y)
    (hdvd : 2 ^ M ∣ Nat.dist x y)
    (hiter : shortcutStep^[M] x = shortcutStep^[M] y) : x = y := by
  by_contra hne
  have h := split_ge hw (K := 0) (Nat.zero_le _) hdvd hne
  rw [hiter] at h
  simp at h

end CollatzConjecture.SharedPrefixSeparation
