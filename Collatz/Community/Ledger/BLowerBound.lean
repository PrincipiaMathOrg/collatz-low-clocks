import Mathlib

/-! [lean-i] lean-2bd85d876104 (thinking-c n-c2b31bb05d companion):
for strictly monotone pos : Fin d → ℕ with 1 ≤ pos 0 (first step
even), c = ∑ j, 3^(d-1-j) * 2^(pos j) and B = c - 3^d satisfy
B ≥ 3^d - 2^(d+1) for d ≥ 1, termwise from pos j ≥ j+1 and the
geometric identity ∑_{j<d} 3^(d-1-j) 2^(j+1) + 2^(d+1) = 2 * 3^d.
Abstract arithmetic only; no Step/S/Q(B) claim, Collatz not proved.
Consumer: bridge item (e) actual e=0 sibling joins. -/

namespace CollatzConjecture.BLowerBound

open Finset

/-- Geometric identity in ℕ form (no subtraction). -/
lemma geo_identity (d : ℕ) :
    (∑ j ∈ range d, 3 ^ (d - 1 - j) * 2 ^ (j + 1)) + 2 ^ (d + 1)
      = 2 * 3 ^ d := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [sum_range_succ]
    have hfactor : (∑ j ∈ range d, 3 ^ (d + 1 - 1 - j) * 2 ^ (j + 1))
        = 3 * ∑ j ∈ range d, 3 ^ (d - 1 - j) * 2 ^ (j + 1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [mem_range] at hj
      have h1 : d + 1 - 1 - j = (d - 1 - j) + 1 := by omega
      rw [h1, pow_succ]
      ring
    have hlast : 3 ^ (d + 1 - 1 - d) * 2 ^ (d + 1) = 2 ^ (d + 1) := by
      have h2 : d + 1 - 1 - d = 0 := by omega
      rw [h2]
      norm_num
    rw [hfactor, hlast]
    have h3 : (2 : ℕ) ^ (d + 1 + 1) = 2 * 2 ^ (d + 1) := by
      rw [pow_succ]
      ring
    have h4 : (3 : ℕ) ^ (d + 1) = 3 * 3 ^ d := by
      rw [pow_succ]
      ring
    rw [h3, h4]
    omega

/-- Strictly monotone positions with pos 0 ≥ 1 satisfy pos j ≥ j+1. -/
lemma pos_ge {d : ℕ} (pos : Fin d → ℕ) (hmono : StrictMono pos)
    (h0 : ∀ j : Fin d, j.val = 0 → 1 ≤ pos j) (j : Fin d) :
    j.val + 1 ≤ pos j := by
  have key : ∀ k : ℕ, ∀ h : k < d, k + 1 ≤ pos ⟨k, h⟩ := by
    intro k
    induction k with
    | zero =>
      intro h
      exact h0 ⟨0, h⟩ rfl
    | succ k ih =>
      intro h
      have hk : k < d := by omega
      have hlt : (⟨k, hk⟩ : Fin d) < ⟨k + 1, h⟩ :=
        Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)
      have hstep : pos ⟨k, hk⟩ < pos ⟨k + 1, h⟩ := hmono hlt
      have := ih hk
      omega
  have := key j.val j.isLt
  rwa [Fin.eta] at this

/-- Main bound: B = c - 3^d ≥ 3^d - 2^(d+1) in ℤ. -/
theorem b_lower_bound {d : ℕ} (hd : 1 ≤ d) (pos : Fin d → ℕ)
    (hmono : StrictMono pos)
    (h0 : ∀ j : Fin d, j.val = 0 → 1 ≤ pos j) :
    (3 : ℤ) ^ d - 2 ^ (d + 1)
      ≤ (∑ j : Fin d, 3 ^ (d - 1 - j.val) * 2 ^ (pos j) : ℕ) - 3 ^ d := by
  have hterm : (∑ j : Fin d, 3 ^ (d - 1 - j.val) * 2 ^ (j.val + 1))
      ≤ ∑ j : Fin d, 3 ^ (d - 1 - j.val) * 2 ^ (pos j) := by
    apply Finset.sum_le_sum
    intro j _
    gcongr
    exact pos_ge pos hmono h0 j
  have hgeo_fin : (∑ j : Fin d, 3 ^ (d - 1 - j.val) * 2 ^ (j.val + 1))
      = ∑ j ∈ range d, 3 ^ (d - 1 - j) * 2 ^ (j + 1) :=
    Fin.sum_univ_eq_sum_range (fun j => 3 ^ (d - 1 - j) * 2 ^ (j + 1)) d
  have hgeo := geo_identity d
  have hnat : 2 * 3 ^ d
      ≤ (∑ j : Fin d, 3 ^ (d - 1 - j.val) * 2 ^ (pos j)) + 2 ^ (d + 1) := by
    omega
  have hcast : (2 : ℤ) * 3 ^ d
      ≤ ((∑ j : Fin d, 3 ^ (d - 1 - j.val) * 2 ^ (pos j) : ℕ) : ℤ)
        + 2 ^ (d + 1) := by
    exact_mod_cast hnat
  omega

end CollatzConjecture.BLowerBound
