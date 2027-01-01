import Mathlib
import Collatz.Community.Ledger.ShieldIntercept
import Collatz.Community.Ledger.ShieldAffineMidpoint
import Collatz.Community.Ledger.ShieldAffineChebyshev
import Collatz.Community.Ledger.ShieldAffineChebyshevMonotonicity

/- Shield affine Chebyshev good-count companion (lean-f prep).
   Consumer: the lean-0906d98fb6c4 ShieldIntercept handoff:
   good indices are the complement of bad indices in the window,
   so a bad count below the window size yields a good index.
   Abstract rational algebra only; word realization, tree
   enumeration and absorption NOT asserted. -/

namespace Collatz.Community.Ledger.ShieldAffineChebyshevGoodCount

open Collatz.Community.Ledger.ShieldIntercept

/-- Good plus bad counts exhaust the window. -/
theorem card_good_add_card_bad (f c t : ℚ) (lo m : ℕ) :
    ((Finset.range (m + 1)).filter (fun k =>
        ¬ t ^ 2 ≤ (affine f c (lo + k)
          - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)).card
      + ((Finset.range (m + 1)).filter (fun k =>
          t ^ 2 ≤ (affine f c (lo + k)
            - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)).card
      = m + 1 := by
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.range (m + 1))
    (fun k => t ^ 2 ≤ (affine f c (lo + k)
      - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)
  rw [Finset.card_range] at h
  rw [add_comm]
  exact h

/-- A bad count below the window size yields a good index. -/
theorem exists_good_of_card_bad_lt (f c t : ℚ) (lo m : ℕ)
    (h : ((Finset.range (m + 1)).filter (fun k =>
        t ^ 2 ≤ (affine f c (lo + k)
          - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)).card
      < m + 1) :
    ∃ k, k < m + 1 ∧ ¬ t ^ 2 ≤ (affine f c (lo + k)
      - ShieldAffineMidpoint.midpoint f c lo m) ^ 2 := by
  by_contra hcon
  push_neg at hcon
  have heq := (ShieldAffineChebyshevMonotonicity.card_bad_eq_succ_iff
    f c t lo m).mpr hcon
  omega

/-- A bad count below the window size makes the good count positive. -/
theorem card_good_pos_of_card_bad_lt (f c t : ℚ) (lo m : ℕ)
    (h : ((Finset.range (m + 1)).filter (fun k =>
        t ^ 2 ≤ (affine f c (lo + k)
          - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)).card
      < m + 1) :
    0 < ((Finset.range (m + 1)).filter (fun k =>
        ¬ t ^ 2 ≤ (affine f c (lo + k)
          - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)).card := by
  have hsum := card_good_add_card_bad f c t lo m
  omega

/-- Good-index set grows as the squared threshold grows. -/
theorem filter_good_subset_of_sq_le (f c s t : ℚ) (lo m : ℕ)
    (h : s ^ 2 ≤ t ^ 2) :
    (Finset.range (m + 1)).filter (fun k =>
        ¬ s ^ 2 ≤ (affine f c (lo + k)
          - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)
      ⊆ (Finset.range (m + 1)).filter (fun k =>
          ¬ t ^ 2 ≤ (affine f c (lo + k)
            - ShieldAffineMidpoint.midpoint f c lo m) ^ 2) := by
  intro k hk
  rw [Finset.mem_filter] at hk ⊢
  exact ⟨hk.1, fun ht => hk.2 (le_trans h ht)⟩

/-- Good-index count is monotone in the squared threshold. -/
theorem card_good_mono_sq (f c s t : ℚ) (lo m : ℕ)
    (h : s ^ 2 ≤ t ^ 2) :
    ((Finset.range (m + 1)).filter (fun k =>
        ¬ s ^ 2 ≤ (affine f c (lo + k)
          - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)).card
      ≤ ((Finset.range (m + 1)).filter (fun k =>
          ¬ t ^ 2 ≤ (affine f c (lo + k)
            - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)).card :=
  Finset.card_le_card (filter_good_subset_of_sq_le f c s t lo m h)

/-- A good index forces the bad count below the window size. -/
theorem card_bad_lt_of_exists_good (f c t : ℚ) (lo m k : ℕ)
    (hk : k < m + 1)
    (hgood : ¬ t ^ 2 ≤ (affine f c (lo + k)
      - ShieldAffineMidpoint.midpoint f c lo m) ^ 2) :
    ((Finset.range (m + 1)).filter (fun k =>
        t ^ 2 ≤ (affine f c (lo + k)
          - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)).card
      < m + 1 := by
  have hpos : 0 < ((Finset.range (m + 1)).filter (fun k =>
        ¬ t ^ 2 ≤ (affine f c (lo + k)
          - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)).card := by
    apply Finset.card_pos.mpr
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hgood⟩⟩
  have hsum := card_good_add_card_bad f c t lo m
  omega

end Collatz.Community.Ledger.ShieldAffineChebyshevGoodCount
