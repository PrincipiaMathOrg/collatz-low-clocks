import Mathlib
import Collatz.Community.Ledger.ShieldIntercept
import Collatz.Community.Ledger.ShieldAffineMidpoint
import Collatz.Community.Ledger.ShieldAffineChebyshev

/- Shield affine Chebyshev monotonicity companion (lean-f prep).
   Consumer: the lean-0906d98fb6c4 ShieldIntercept handoff:
   the Chebyshev bad-index set shrinks as the squared threshold
   grows, its count is at most the window size, and it is the
   whole window exactly when every index is bad. Abstract
   rational algebra only; word realization, tree enumeration
   and absorption NOT asserted. -/

namespace Collatz.Community.Ledger.ShieldAffineChebyshevMonotonicity

open Collatz.Community.Ledger.ShieldIntercept

/-- Bad-index set shrinks as the squared threshold grows. -/
theorem filter_bad_subset_of_sq_le (f c s t : ℚ) (lo m : ℕ)
    (h : s ^ 2 ≤ t ^ 2) :
    (Finset.range (m + 1)).filter (fun k =>
        t ^ 2 ≤ (affine f c (lo + k)
          - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)
      ⊆ (Finset.range (m + 1)).filter (fun k =>
          s ^ 2 ≤ (affine f c (lo + k)
            - ShieldAffineMidpoint.midpoint f c lo m) ^ 2) := by
  intro k hk
  rw [Finset.mem_filter] at hk ⊢
  exact ⟨hk.1, le_trans h hk.2⟩

/-- Bad-index count is antitone in the squared threshold. -/
theorem card_bad_antitone_sq (f c s t : ℚ) (lo m : ℕ)
    (h : s ^ 2 ≤ t ^ 2) :
    ((Finset.range (m + 1)).filter (fun k =>
        t ^ 2 ≤ (affine f c (lo + k)
          - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)).card
      ≤ ((Finset.range (m + 1)).filter (fun k =>
          s ^ 2 ≤ (affine f c (lo + k)
            - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)).card :=
  Finset.card_le_card (filter_bad_subset_of_sq_le f c s t lo m h)

/-- Bad-index count is at most the window size. -/
theorem card_bad_le_succ (f c t : ℚ) (lo m : ℕ) :
    ((Finset.range (m + 1)).filter (fun k =>
        t ^ 2 ≤ (affine f c (lo + k)
          - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)).card
      ≤ m + 1 := by
  have h := Finset.card_filter_le (Finset.range (m + 1))
    (fun k => t ^ 2 ≤ (affine f c (lo + k)
      - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)
  rwa [Finset.card_range] at h

/-- A bad index makes the bad count positive. -/
theorem card_bad_pos_of_mem (f c t : ℚ) (lo m k : ℕ)
    (hk : k < m + 1)
    (hbad : t ^ 2 ≤ (affine f c (lo + k)
      - ShieldAffineMidpoint.midpoint f c lo m) ^ 2) :
    0 < ((Finset.range (m + 1)).filter (fun k =>
        t ^ 2 ≤ (affine f c (lo + k)
          - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)).card := by
  apply Finset.card_pos.mpr
  exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hbad⟩⟩

/-- Bad count is the whole window iff every index is bad. -/
theorem card_bad_eq_succ_iff (f c t : ℚ) (lo m : ℕ) :
    ((Finset.range (m + 1)).filter (fun k =>
        t ^ 2 ≤ (affine f c (lo + k)
          - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)).card = m + 1
      ↔ ∀ k, k < m + 1 → t ^ 2 ≤ (affine f c (lo + k)
          - ShieldAffineMidpoint.midpoint f c lo m) ^ 2 := by
  constructor
  · intro h k hk
    by_contra hbad
    have hsub := Finset.filter_subset (fun k =>
      t ^ 2 ≤ (affine f c (lo + k)
        - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)
      (Finset.range (m + 1))
    have hss : (Finset.range (m + 1)).filter (fun k =>
          t ^ 2 ≤ (affine f c (lo + k)
            - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)
        ⊂ Finset.range (m + 1) := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨hsub, ?_⟩
      intro heq
      have hmem : k ∈ (Finset.range (m + 1)).filter (fun k =>
          t ^ 2 ≤ (affine f c (lo + k)
            - ShieldAffineMidpoint.midpoint f c lo m) ^ 2) := by
        rw [heq]
        exact Finset.mem_range.mpr hk
      exact hbad (Finset.mem_filter.mp hmem).2
    have hlt := Finset.card_lt_card hss
    rw [Finset.card_range, h] at hlt
    exact lt_irrefl _ hlt
  · intro h
    have heq : (Finset.range (m + 1)).filter (fun k =>
          t ^ 2 ≤ (affine f c (lo + k)
            - ShieldAffineMidpoint.midpoint f c lo m) ^ 2)
        = Finset.range (m + 1) := by
      apply Finset.filter_true_of_mem
      intro k hk
      exact h k (Finset.mem_range.mp hk)
    rw [heq, Finset.card_range]

end Collatz.Community.Ledger.ShieldAffineChebyshevMonotonicity
