import Mathlib
import Collatz.Community.Ledger.ShieldIntercept
import Collatz.Community.Ledger.ShieldAffineMidpoint
import Collatz.Community.Ledger.ShieldAffineSecondMoment

/- Shield affine variance closed-form companion (lean-f).
   Consumer: the lean-0906d98fb6c4 ShieldIntercept handoff
   (tree enumeration / absorption stage): the window second moment
   has the exact closed form slope^2 * m(m+1)(m+2)/12, with the
   corresponding mean-square and positivity consequences.
   Abstract rational algebra only; word realization, tree
   enumeration and absorption NOT asserted. -/

namespace Collatz.Community.Ledger.ShieldAffineVariance

open Collatz.Community.Ledger.ShieldIntercept
open Collatz.Community.Ledger.ShieldAffineSecondMoment

/-- Centred index squares sum to m(m+1)(m+2)/12. -/
theorem sum_centred_sq_eq (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), ((k : ℚ) - m / 2) ^ 2)
      = (m : ℚ) * (m + 1) * (m + 2) / 12 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hshift : ∀ k : ℕ, ((k : ℚ) - ((m : ℚ) + 1) / 2) ^ 2
        = ((k : ℚ) - m / 2) ^ 2 - ((k : ℚ) - m / 2) + 1 / 4 := by
      intro k
      ring
    have hsum : (∑ k ∈ Finset.range (m + 1),
        ((k : ℚ) - ((m : ℚ) + 1) / 2) ^ 2)
        = (∑ k ∈ Finset.range (m + 1), ((k : ℚ) - m / 2) ^ 2)
          + (m + 1 : ℚ) / 4 := by
      rw [Finset.sum_congr rfl (fun k _ => hshift k),
        Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hcent : (∑ k ∈ Finset.range (m + 1), ((k : ℚ) - m / 2)) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        have hid : (∑ k ∈ Finset.range (m + 1), (k : ℚ))
            = m * (m + 1) / 2 := by
          have h := Finset.sum_range_id_mul_two (m + 1)
          have hq : ((∑ k ∈ Finset.range (m + 1), k : ℕ) : ℚ) * 2
              = (m + 1) * m := by
            have h2 : ((∑ k ∈ Finset.range (m + 1), k) * 2 : ℕ)
                = (m + 1) * m := by
              rw [h, Nat.add_sub_cancel]
            exact_mod_cast h2
          rw [Nat.cast_sum] at hq
          push_cast at hq ⊢
          linarith
        rw [hid]
        push_cast
        ring
      rw [hcent]
      push_cast
      ring
    push_cast
    rw [hsum, ih]
    ring

/-- Window second moment in closed form. -/
theorem sum_sq_deviation_eq_closed (f c : ℚ) (lo m : ℕ) :
    (∑ k ∈ Finset.range (m + 1),
      (affine f c (lo + k) - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)
      = c ^ 2 * (m * (m + 1) * (m + 2) / 12) := by
  rw [sum_sq_deviation_eq, sum_centred_sq_eq]

/-- Mean squared deviation in closed form. -/
theorem mean_sq_deviation_eq (f c : ℚ) (lo m : ℕ) :
    (∑ k ∈ Finset.range (m + 1),
      (affine f c (lo + k) - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)
        / (m + 1)
      = c ^ 2 * (m * (m + 2) / 12) := by
  rw [sum_sq_deviation_eq_closed]
  have hm : ((m : ℚ) + 1) ≠ 0 := by positivity
  rw [div_eq_iff hm]
  ring

/-- Positive window and nonzero slope give positive second moment. -/
theorem sum_sq_deviation_pos (f c : ℚ) (lo m : ℕ)
    (hm : m ≠ 0) (hc : c ≠ 0) :
    0 < (∑ k ∈ Finset.range (m + 1),
      (affine f c (lo + k) - ShieldAffineMidpoint.midpoint f c lo m) ^ 2) := by
  rw [sum_sq_deviation_eq_closed]
  have hm' : (0 : ℚ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  apply mul_pos (sq_pos_of_ne_zero hc)
  apply div_pos _ (by norm_num)
  exact mul_pos (mul_pos hm' (by positivity)) (by positivity)

end Collatz.Community.Ledger.ShieldAffineVariance
