import Mathlib

/-!
# Finite-horizon CRT independence of an address class and a 2-adic prefix condition

Let `P` be any condition on `k` that depends only on `k mod 2^H` (for example a forced parity prefix
of length `H` of an affine image `n(k)`; this dependence is taken here as the hypothesis `hP`).
Then on one full period `k < 2^H · 3^D`, the points satisfying `P` that lie in the address class
`k ≡ k0 (mod 3^D)` are counted exactly by the `P`-points modulo `2^H` (`card_eq`).

The frequency over the combined class is therefore the product of the two frequencies
(`freq_eq`): `#{P ∧ k ≡ k0} / (2^H 3^D) = (#{P mod 2^H} / 2^H) · (1 / 3^D)`.

This is only the finite-horizon part of address neutrality. Diagonal equidistribution (horizon
growing with the size) is NOT claimed.
-/

namespace CollatzConjecture.CrtAddressIndependence

theorem card_eq (H D k0 : ℕ) (hk0 : k0 < 3 ^ D) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ k, P k ↔ P (k % 2 ^ H)) :
    ((Finset.range (2 ^ H * 3 ^ D)).filter (fun k => P k ∧ k % 3 ^ D = k0)).card =
      ((Finset.range (2 ^ H)).filter P).card := by
  have co : Nat.Coprime (2 ^ H) (3 ^ D) := Nat.Coprime.pow H D (by norm_num)
  have h2 : 0 < 2 ^ H := pow_pos (by norm_num) H
  have h3 : 0 < 3 ^ D := pow_pos (by norm_num) D
  let j : ℕ → ℕ := fun r => (Nat.chineseRemainder co r k0 : ℕ)
  have jlt : ∀ r, j r < 2 ^ H * 3 ^ D := fun r =>
    Nat.chineseRemainder_lt_mul co r k0 h2.ne' h3.ne'
  have j2 : ∀ r, j r % 2 ^ H = r % 2 ^ H := fun r => (Nat.chineseRemainder co r k0).prop.1
  have j3 : ∀ r, j r % 3 ^ D = k0 := fun r =>
    Eq.trans (Nat.chineseRemainder co r k0).prop.2 (Nat.mod_eq_of_lt hk0)
  apply Finset.card_nbij' (fun k => k % 2 ^ H) j
  · intro k hk
    simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_range,
      Set.mem_setOf_eq] at hk ⊢
    exact ⟨Nat.mod_lt _ h2, (hP k).mp hk.2.1⟩
  · intro r hr
    simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_range,
      Set.mem_setOf_eq] at hr ⊢
    refine ⟨jlt r, ?_, j3 r⟩
    rw [hP, j2, Nat.mod_eq_of_lt hr.1]
    exact hr.2
  · intro k hk
    simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_range,
      Set.mem_setOf_eq] at hk
    have hm : k ≡ j (k % 2 ^ H) [MOD 2 ^ H * 3 ^ D] :=
      Nat.chineseRemainder_modEq_unique co (Nat.mod_modEq k _).symm
        (by unfold Nat.ModEq; rw [hk.2.2, Nat.mod_eq_of_lt hk0])
    unfold Nat.ModEq at hm
    rw [Nat.mod_eq_of_lt hk.1, Nat.mod_eq_of_lt (jlt _)] at hm
    exact hm.symm
  · intro r hr
    simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_range,
      Set.mem_setOf_eq] at hr
    show j r % 2 ^ H = r
    rw [j2, Nat.mod_eq_of_lt hr.1]

/-- Product of frequencies over one full period. -/
theorem freq_eq (H D k0 : ℕ) (hk0 : k0 < 3 ^ D) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ k, P k ↔ P (k % 2 ^ H)) :
    (((Finset.range (2 ^ H * 3 ^ D)).filter (fun k => P k ∧ k % 3 ^ D = k0)).card : ℚ) /
        (2 ^ H * 3 ^ D) =
      (((Finset.range (2 ^ H)).filter P).card / 2 ^ H) * (1 / 3 ^ D) := by
  rw [card_eq H D k0 hk0 P hP, div_mul_div_comm, mul_one]

end CollatzConjecture.CrtAddressIndependence
