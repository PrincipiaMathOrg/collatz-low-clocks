import Mathlib

/-!
# Valuation-aware atom loss (n-74fedbfcab §1)

Pair increments `Δ_j = 3^(R+i+j) u_j` (`j < t`, any integers `u_j`).

* `no_change`: for `s ≤ i`, every `Δ_j` is `0 mod 3^(R+s)`.
* `affecting_card`: at most `min t (s - i)` indices `j < t` have `3^(R+s) ∤ Δ_j`
  (`s - i` is truncated subtraction, i.e. `max(0, s - i)`).
* `residue_eq`: `w + Σ_{j∈S} Δ_j mod 3^(R+s)` depends only on `S ∩ [0, s - i)`.
* `atom_loss`: as `S` ranges over subsets of `[0, t)`, `w + Σ_{j∈S} Δ_j` takes at most
  `2^ℓ` residues mod `3^(R+s)`, `ℓ = min t (s - i)` — loss factor `2^ℓ`, not `2^t`.
-/

namespace CollatzConjecture.ValuationAtomLoss

open Finset

/-- Pair increment `Δ_j = 3^(R+i+j) u_j`. -/
def Δ (R i : ℕ) (u : ℕ → ℤ) (j : ℕ) : ℤ := 3 ^ (R + i + j) * u j

theorem dvd_of_le (R i s j : ℕ) (u : ℕ → ℤ) (h : s ≤ i + j) :
    (3:ℤ) ^ (R + s) ∣ Δ R i u j :=
  Dvd.dvd.mul_right (pow_dvd_pow 3 (by omega)) _

theorem no_change (R i s : ℕ) (u : ℕ → ℤ) (hs : s ≤ i) (j : ℕ) :
    (3:ℤ) ^ (R + s) ∣ Δ R i u j :=
  dvd_of_le R i s j u (by omega)

theorem affecting_card (R i s t : ℕ) (u : ℕ → ℤ) :
    ((range t).filter (fun j => ¬ (3:ℤ) ^ (R + s) ∣ Δ R i u j)).card ≤ min t (s - i) := by
  have hsub : (range t).filter (fun j => ¬ (3:ℤ) ^ (R + s) ∣ Δ R i u j)
      ⊆ range (min t (s - i)) := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    rw [Finset.mem_range]
    by_contra hc
    exact hj.2 (dvd_of_le R i s j u (by omega))
  exact (Finset.card_le_card hsub).trans (by simp)

theorem residue_eq (R i s : ℕ) (u : ℕ → ℤ) (w : ℤ) (S : Finset ℕ) :
    (w + ∑ j ∈ S, Δ R i u j) % 3 ^ (R + s)
      = (w + ∑ j ∈ S.filter (fun j => j < s - i), Δ R i u j) % 3 ^ (R + s) := by
  rw [← Finset.sum_filter_add_sum_filter_not S (fun j => j < s - i)]
  have hd : (3:ℤ) ^ (R + s) ∣ ∑ j ∈ S.filter (fun j => ¬ j < s - i), Δ R i u j :=
    Finset.dvd_sum fun j hj => dvd_of_le R i s j u (by
      have := (Finset.mem_filter.mp hj).2
      omega)
  obtain ⟨k, hk⟩ := hd
  rw [← add_assoc, hk, Int.add_mul_emod_self_left]

theorem atom_loss (R i s t : ℕ) (u : ℕ → ℤ) (w : ℤ) :
    ((range t).powerset.image
      (fun S => (w + ∑ j ∈ S, Δ R i u j) % 3 ^ (R + s))).card ≤ 2 ^ (min t (s - i)) := by
  have hsub : (range t).powerset.image (fun S => (w + ∑ j ∈ S, Δ R i u j) % 3 ^ (R + s))
      ⊆ (range (min t (s - i))).powerset.image
        (fun S => (w + ∑ j ∈ S, Δ R i u j) % 3 ^ (R + s)) := by
    intro x hx
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_image.mpr ⟨S.filter (fun j => j < s - i), ?_,
      (residue_eq R i s u w S).symm⟩
    rw [Finset.mem_powerset] at hS ⊢
    intro j hj
    rw [Finset.mem_filter] at hj
    have := Finset.mem_range.mp (hS hj.1)
    exact Finset.mem_range.mpr (by omega)
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range (min t (s - i))).powerset.card := Finset.card_image_le
    _ = 2 ^ (min t (s - i)) := by rw [Finset.card_powerset, Finset.card_range]

end CollatzConjecture.ValuationAtomLoss
