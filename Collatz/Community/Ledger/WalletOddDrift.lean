import Collatz.Community.Ledger.WalletAffineCashCount
namespace CollatzConjecture.WalletOddDrift
open Finset
open WalletPairedWords (Arm val)
abbrev odds (p : Arm) (d r : ℕ) := shortcutOddCount d (val p r)

theorem moment (p : Arm) (d : ℕ) :
    (∑ r ∈ range (2^d), odds p d r) = ∑ r ∈ range (2^d), shortcutOddCount d r := by
  let N := 2^d
  let f := fun r => val p r % N
  have maps : ∀ r ∈ range N, f r ∈ range N := fun r _ => mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))
  have inject : Set.InjOn f (range N : Set ℕ) := by
    intro a ha b hb same
    have mod : p.base+p.slope*a≡p.base+p.slope*b [MOD N] := same
    have cop : N.Coprime p.slope := (Nat.coprime_two_right.mpr p.odd).symm.pow_left _
    exact ((Nat.ModEq.add_left_cancel' p.base mod).cancel_left_of_coprime cop).eq_of_lt_of_lt (mem_range.mp ha) (mem_range.mp hb)
  have image : (range N).image f = range N := by
    apply eq_of_subset_of_card_le (by intro r h;obtain ⟨a,ha,rfl⟩:=mem_image.mp h;exact maps a ha)
    exact (card_image_of_injOn inject).ge
  calc
    _ = ∑ r ∈ range N, shortcutOddCount d (f r) := by
      apply sum_congr rfl; intro r _; exact (shortcutOddCount_mod_pow d (val p r)).symm
    _ = ∑ r ∈ (range N).image f, shortcutOddCount d r := (sum_image inject).symm
    _ = _ := by rw [image]

theorem find {p q : Arm} {k d : ℕ} (bad : Finset ℕ)
    (room : bad.card*(k+d)<2^d*k) :
    ∃ r<2^d, r∉bad ∧ odds p d r < k+odds q d r := by
  classical
  by_contra! no
  have point (r : ℕ) (small : r<2^d) :
      k+odds q d r ≤ odds p d r + (if r∈bad then k+d else 0) := by
    by_cases badr : r∈bad
    · rw [if_pos badr]; have := shortcutOddCount_le d (val q r); dsimp [odds] at *;omega
    · rw [if_neg badr,Nat.add_zero];exact no r small badr
  have h:=Finset.sum_le_sum (s:=range (2^d)) (fun r hr => point r (mem_range.mp hr))
  have eval : (∑ r ∈ range (2^d), if r∈bad then k+d else 0) ≤ bad.card*(k+d) := by
    rw [←sum_filter];simp only [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_le_card (by intro r hr;exact (mem_filter.mp hr).2))
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,smul_eq_mul,moment p,moment q] at h
  omega

#print axioms find
end CollatzConjecture.WalletOddDrift
