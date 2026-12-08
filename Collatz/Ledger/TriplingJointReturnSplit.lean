import Collatz.Ledger.TriplingFiniteUpperComplement

namespace CollatzConjecture

private theorem jointReturnDepth_of_lt {a s g z w v : ℕ}
    (hw : Odd w) (hv : Odd v) (hlt : s < a)
    (h : 2 ^ g * v = 2 ^ a * z + 2 ^ s * w) : g = s := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show s + 1 ≤ a by omega)
  have he : 2 ^ g * v = 2 ^ s * (2 * (2 ^ k * z) + w) := by
    rw [h, hk, pow_add 2 (s + 1) k, pow_succ 2 s]
    ring
  have ho : Odd (2 * (2 ^ k * z) + w) := by
    rw [Nat.odd_iff] at hw ⊢
    omega
  exact (Erdos1135.Tao.two_pow_mul_odd_cancel hv ho he).1

/-- Exact return depths are coupled by the upper depth of the lower arm's reference. -/
theorem triplingJointReturnSplit {u r A a s g z w v : ℕ}
    (hA : Odd A) (hz : Odd z) (hw : Odd w) (hv : Odd v)
    (ha : A * r = 1 + 2 ^ a * z) (hs : u = r + 2 ^ s * w)
    (hg : A * u = 1 + 2 ^ g * v) :
    (g < a ∧ s = g) ∨ (g = a ∧ a < s) ∨ (a < g ∧ s = a) := by
  have he : 2 ^ g * v = 2 ^ a * z + 2 ^ s * (A * w) := by
    have ht : A * u = 1 + (2 ^ a * z + 2 ^ s * (A * w)) := calc
      A * u = A * r + 2 ^ s * (A * w) := by rw [hs]; ring
      _ = 1 + (2 ^ a * z + 2 ^ s * (A * w)) := by rw [← add_assoc, ← ha]
    exact Nat.add_left_cancel (hg.symm.trans ht)
  rcases lt_trichotomy s a with hlt | heq | hgt
  · have hgs := jointReturnDepth_of_lt (hA.mul hw) hv hlt he
    exact Or.inl ⟨by omega, hgs.symm⟩
  · subst a
    have hzmod := Nat.odd_iff.mp hz
    have hwmod := Nat.odd_iff.mp (hA.mul hw)
    have heven : 2 ∣ z + A * w := by
      have hm := Nat.add_mod z (A * w) 2
      rw [hzmod, hwmod] at hm
      exact Nat.dvd_of_mod_eq_zero hm
    obtain ⟨k, hk⟩ := heven
    have hd : 2 ^ (s + 1) ∣ 2 ^ g * v := by
      refine ⟨k, ?_⟩
      rw [he, ← Nat.mul_add, hk, pow_succ 2 s, Nat.mul_assoc]
    have hsg : s < g := by
      by_contra! hle
      exact (adaptive_not_dvd_of_short (show g < s + 1 by omega) hv) hd
    exact Or.inr (Or.inr ⟨hsg, rfl⟩)
  · have hga := jointReturnDepth_of_lt hz hv hgt (he.trans (Nat.add_comm _ _))
    exact Or.inr (Or.inl ⟨hga, hgt⟩)

#print axioms triplingJointReturnSplit

end CollatzConjecture
