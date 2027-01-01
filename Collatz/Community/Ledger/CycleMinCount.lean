import Mathlib
import Collatz.Community.Ledger.CycleCommonResidue

/-!
# The minimum of a cycle halves exactly once; common residues without extra hypotheses

* `min_count_one`: in a set of odd naturals mapped into itself by `f` with `3z+1 = 2^(e z) f z`,
  the minimum `m > 1` has `e m = 1` (since `e m ≥ 2` would give `f m ≤ (3m+1)/4 < m`).
* `common_residue`: if all odd states lie in one class modulo `g`, then all are `≡ -1 (mod g)`
  and `g ∣ 2^(e x) - 2` for all `x` (Rossi n-981bf06d26 §2), with no hypothesis on the minimum.
* `odd_part_order`: for odd `g`, also `g ∣ 2^(e x - 1) - 1`, so `ord_g 2 ∣ e x - 1`.
-/

namespace CollatzConjecture.CycleMinCount

open Finset

theorem min_count_one {A : Finset ℕ} {f e : ℕ → ℕ} {m : ℕ}
    (hA : ∀ x ∈ A, f x ∈ A) (he : ∀ x ∈ A, 3 * x + 1 = 2 ^ e x * f x)
    (hodd : ∀ x ∈ A, x % 2 = 1) (hm : m ∈ A) (hmin : ∀ x ∈ A, m ≤ x) (hm1 : 1 < m) :
    e m = 1 := by
  have hf := hA m hm
  have hle := hmin (f m) hf
  have hfo := hodd (f m) hf
  have hmo := hodd m hm
  have hex := he m hm
  rcases Nat.lt_or_ge (e m) 2 with hlt | hge
  · interval_cases hk : e m
    · simp at hex; omega
    · rfl
  · exfalso
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hge
    rw [hk, pow_add] at hex
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have : 4 * f m ≤ 3 * m + 1 := by
      calc 4 * f m ≤ 4 * (2 ^ k * f m) := by nlinarith
        _ = 2 ^ 2 * 2 ^ k * f m := by ring
        _ = 3 * m + 1 := hex.symm
    omega

theorem common_residue {A : Finset ℕ} {f e : ℕ → ℕ} {g c : ℤ}
    (hA : ∀ x ∈ A, f x ∈ A) (he : ∀ x ∈ A, 3 * x + 1 = 2 ^ e x * f x)
    (hodd : ∀ x ∈ A, x % 2 = 1) (hne : A.Nonempty) (h1 : ∀ x ∈ A, 1 < x)
    (hc : ∀ x ∈ A, g ∣ (x : ℤ) - c) :
    ∀ x ∈ A, g ∣ (x : ℤ) + 1 ∧ g ∣ (2 : ℤ) ^ e x - 2 := by
  obtain ⟨m, hm, hmin⟩ := A.exists_min_image id hne
  exact CycleCommonResidue.residue_neg_one hA he hc hm
    (min_count_one hA he hodd hm hmin (h1 m hm))

theorem odd_part_order {A : Finset ℕ} {f e : ℕ → ℕ} {g c : ℤ}
    (hA : ∀ x ∈ A, f x ∈ A) (he : ∀ x ∈ A, 3 * x + 1 = 2 ^ e x * f x)
    (hodd : ∀ x ∈ A, x % 2 = 1) (hne : A.Nonempty) (h1 : ∀ x ∈ A, 1 < x)
    (hc : ∀ x ∈ A, g ∣ (x : ℤ) - c) (hg : Odd g) :
    ∀ x ∈ A, 1 ≤ e x ∧ g ∣ (2 : ℤ) ^ (e x - 1) - 1 := by
  intro x hx
  have h := (common_residue hA he hodd hne h1 hc x hx).2
  have hpos : 1 ≤ e x := by
    have hex := he x hx
    have := hodd (f x) (hA x hx)
    have := hodd x hx
    rcases Nat.eq_zero_or_pos (e x) with h0 | h0
    · rw [h0] at hex; simp at hex; omega
    · exact h0
  refine ⟨hpos, ?_⟩
  have h2 : (2 : ℤ) ^ e x - 2 = 2 * (2 ^ (e x - 1) - 1) := by
    conv_lhs => rw [show e x = (e x - 1) + 1 by omega, pow_succ]
    ring
  rw [h2] at h
  have hcop : IsCoprime g 2 := by
    obtain ⟨k, rfl⟩ := hg
    exact ⟨1, -k, by ring⟩
  exact hcop.dvd_of_dvd_mul_left h

end CollatzConjecture.CycleMinCount
