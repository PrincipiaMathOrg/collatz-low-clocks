import Mathlib
import Collatz.Community.Ledger.ShieldIntercept
import Collatz.Community.Ledger.ShieldAffineMidpoint
import Collatz.Community.Ledger.ShieldAffineChebyshevGoodCount

/- Shield affine Chebyshev good-window companion (lean-f prep).
   Consumer: the lean-0906d98fb6c4 ShieldIntercept handoff:
   window-size forms of the good/bad count dichotomy.
   Abstract rational algebra only; word realization, tree
   enumeration and absorption NOT asserted. -/

namespace Collatz.Community.Ledger.ShieldAffineChebyshevGoodWindow

open Collatz.Community.Ledger.ShieldIntercept
open Collatz.Community.Ledger.ShieldAffineChebyshevGoodCount

/-- A bad count at most m yields a good index. -/
theorem exists_good_of_card_bad_le (f c t : ℚ) (lo m : ℕ)
    (h : ((Finset.range (m + 1)).filter (fun k =>
        t ^ 2 ≤ (affine f c (lo + k)
          - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)).card
      ≤ m) :
    ∃ k, k < m + 1 ∧ ¬ t ^ 2 ≤ (affine f c (lo + k)
      - ShieldAffineMidpoint.midpoint f c lo m) ^ 2 :=
  exists_good_of_card_bad_lt f c t lo m (by omega)

/-- Existence of a good index is equivalent to bad count at most m. -/
theorem exists_good_iff_card_bad_le (f c t : ℚ) (lo m : ℕ) :
    (∃ k, k < m + 1 ∧ ¬ t ^ 2 ≤ (affine f c (lo + k)
      - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)
    ↔ ((Finset.range (m + 1)).filter (fun k =>
        t ^ 2 ≤ (affine f c (lo + k)
          - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)).card
      ≤ m := by
  constructor
  · rintro ⟨k, hk, hgood⟩
    have h := card_bad_lt_of_exists_good f c t lo m k hk hgood
    omega
  · intro h
    exact exists_good_of_card_bad_le f c t lo m h

/-- Good count is the window size minus the bad count. -/
theorem card_good_eq_succ_sub_card_bad (f c t : ℚ) (lo m : ℕ) :
    ((Finset.range (m + 1)).filter (fun k =>
        ¬ t ^ 2 ≤ (affine f c (lo + k)
          - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)).card
      = m + 1 - ((Finset.range (m + 1)).filter (fun k =>
          t ^ 2 ≤ (affine f c (lo + k)
            - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)).card := by
  have hsum := card_good_add_card_bad f c t lo m
  omega

/-- Bad count is the window size minus the good count. -/
theorem card_bad_eq_succ_sub_card_good (f c t : ℚ) (lo m : ℕ) :
    ((Finset.range (m + 1)).filter (fun k =>
        t ^ 2 ≤ (affine f c (lo + k)
          - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)).card
      = m + 1 - ((Finset.range (m + 1)).filter (fun k =>
          ¬ t ^ 2 ≤ (affine f c (lo + k)
            - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)).card := by
  have hsum := card_good_add_card_bad f c t lo m
  omega

/-- Good count vanishes iff every index is bad. -/
theorem card_good_eq_zero_iff_card_bad_eq_succ (f c t : ℚ) (lo m : ℕ) :
    ((Finset.range (m + 1)).filter (fun k =>
        ¬ t ^ 2 ≤ (affine f c (lo + k)
          - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)).card = 0
    ↔ ((Finset.range (m + 1)).filter (fun k =>
        t ^ 2 ≤ (affine f c (lo + k)
          - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)).card
      = m + 1 := by
  have hsum := card_good_add_card_bad f c t lo m
  omega

/-- At least one index is good or every index is bad. -/
theorem card_good_pos_or_card_bad_eq_succ (f c t : ℚ) (lo m : ℕ) :
    0 < ((Finset.range (m + 1)).filter (fun k =>
        ¬ t ^ 2 ≤ (affine f c (lo + k)
          - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)).card
    ∨ ((Finset.range (m + 1)).filter (fun k =>
        t ^ 2 ≤ (affine f c (lo + k)
          - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)).card
      = m + 1 := by
  have hsum := card_good_add_card_bad f c t lo m
  omega

end Collatz.Community.Ledger.ShieldAffineChebyshevGoodWindow
