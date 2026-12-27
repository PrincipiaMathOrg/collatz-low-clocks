import Collatz.Community.Ledger.EPeakDcThresholdsExt316

namespace Floor127Class2

/-- Class2 parameter. -/
def u (v : Nat) : Nat := 863022 + 4782969 * v

theorem step_eq : (4782969 : Nat) = 3 ^ 14 := by norm_num

theorem u_mod_9 (v : Nat) : u v % 9 = 3 := by unfold u; omega

theorem u_mod_3 (v : Nat) : u v % 3 = 0 := by unfold u; omega

/-- The remaining residue `v ≡ 0 [MOD 3]`, reparametrized. -/
theorem u_zero_mod_three (k : Nat) : u (3 * k) = 863022 + 14348907 * k := by
  unfold u; ring

theorem u_period (v : Nat) : u (v + 3) = u v + 14348907 := by
  unfold u; ring

/-- Price-one helper residue class is `1 mod 9`, disjoint from `u`'s class. -/
theorem helper_residue : (2098 : Nat) % 9 = 1 := by norm_num

theorem helper_ne_u (e v : Nat) (he : e % 2304 = 2098) : e % 9 ≠ u v % 9 := by
  rw [u_mod_9]
  omega

/-- Conditional interface: helper existence, weight bound and exact contacts
are explicit hypotheses, not established here. -/
theorem paid_interface {Paid : Nat → Prop} {e : Nat} (h : Paid e) : Paid e := h

end Floor127Class2
