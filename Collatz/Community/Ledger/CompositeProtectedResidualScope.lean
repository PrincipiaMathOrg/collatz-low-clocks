import Collatz.Community.Ledger.BalancedAlternatingDonors

/-! Membership in the unchanged canonical MixedShortcutCandidate predicate.
The twenty-merger check uses only literal addresses/moduli, never certificate
validity or orbit data. Absence of twelve-step descent follows from the
accepted symbolic all-odd prefix for arbitrary clock, not an orbit catalogue.
All original prefix/shortcut and canonical residue authors retain credit. -/
namespace CollatzConjecture.CompositeProtectedResidualScope
open Function
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- Every symbolic prefix of an all-odd run stays at or above its start. -/
theorem all_odd_prefix_nonfall (k j v : Nat) (hj : j≤k) (hv : 0<v) :
    2^k*v-1 ≤ shortcutStep^[j] (2^k*v-1) := by
  have factor : 2^j*(2^(k-j)*v)=2^k*v := by
    rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le hj]
  have prefixImage := BalancedAlternatingDonors.all_odd_prefix j (2^(k-j)*v) (by positivity)
  rw [factor] at prefixImage
  rw [prefixImage]
  have scale := Nat.mul_le_mul_right (2^(k-j)*v)
    (Nat.pow_le_pow_left (by decide : (2:Nat)≤3) j)
  rw [factor] at scale
  exact Nat.sub_le_sub_right scale 1

theorem no_short_descent_allodd (k : Nat) :
    ¬HasShortShortcutDescent k (2^k-1) := by
  rintro ⟨j,positive,falls,slope⟩
  have nonfall := all_odd_prefix_nonfall k j.val 1 (Nat.le_of_lt_succ j.isLt) (by decide)
  simp only [Nat.mul_one] at nonfall
  exact (Nat.not_lt_of_ge nonfall) falls

private theorem mod_of_period {n period residue m : Nat}
    (address : n%period=residue) (divisor : m∣period) : n%m=residue%m := by
  calc
    _ = n%period%m := (Nat.mod_mod_of_dvd n divisor).symm
    _ = _ := by rw [address]

private theorem address_check_3653631 :
    additionalShortcutMergers.all (fun c => decide
      (c.modulus∣8957952 ∧ 3653631%c.modulus≠c.residue)) = true := by decide +kernel

/-- A whole canonical residue cylinder, with all baseline filters retained. -/
theorem canonical_candidate_3653631 {n : Nat} (address : n%8957952=3653631) :
    MixedShortcutCandidate n := by
  have mod16 : n%16=15 := by
    simpa only [show 3653631%16=15 by decide] using
      mod_of_period address (by decide : 16∣8957952)
  have mod9 : n%9=0 := by
    simpa only [show 3653631%9=0 by decide] using
      mod_of_period address (by decide : 9∣8957952)
  have mod81 : n%81=45 := by
    simpa only [show 3653631%81=45 by decide] using
      mod_of_period address (by decide : 81∣8957952)
  have mod729 : n%729=612 := by
    simpa only [show 3653631%729=612 by decide] using
      mod_of_period address (by decide : 729∣8957952)
  have mod2187 : n%2187=1341 := by
    simpa only [show 3653631%2187=1341 by decide] using
      mod_of_period address (by decide : 2187∣8957952)
  have mod4096 : n%4096=4095 := by
    simpa only [show 3653631%4096=4095 by decide] using
      mod_of_period address (by decide : 4096∣8957952)
  refine ⟨?_,?_,?_⟩
  · refine ⟨Or.inr (Or.inr mod16),Or.inl mod9,?_,?_,?_,?_⟩
    · rw [mod81]; decide
    · rw [mod729]; decide
    · rw [mod2187]; decide
    · rw [mod2187]; decide
  · rw [mod4096]
    simpa only [show (2:Nat)^12-1=4095 by decide] using no_short_descent_allodd 12
  · intro c member
    have data : c.modulus∣8957952 ∧ 3653631%c.modulus≠c.residue :=
      of_decide_eq_true (List.all_eq_true.mp address_check_3653631 c member)
    have residue := mod_of_period address data.1
    exact fun hit => data.2 (residue.symm.trans hit)

/-- Every natural cofactor in this protected class is a canonical candidate. -/
theorem protected_140984_canonical_candidate (j : Nat) :
    MixedShortcutCandidate
      (562949953421312*(140984+354294*j)+211106232532991) := by
  apply canonical_candidate_3653631
  have address : 562949953421312*(140984+354294*j)+211106232532991=
      3653631+8957952*(8859965686284+22265110462464*j) := by ring
  rw [address,Nat.add_mul_mod_self_left]

theorem protected_140984_base_candidate (j : Nat) :
    MixedResidueCandidate
      (562949953421312*(140984+354294*j)+211106232532991) :=
  (protected_140984_canonical_candidate j).1

private theorem address_check_114687 :
    additionalShortcutMergers.all (fun c => decide
      (c.modulus∣8957952 ∧ 114687%c.modulus≠c.residue)) = true := by decide +kernel

/-- A whole canonical residue cylinder, with all baseline filters retained. -/
theorem canonical_candidate_114687 {n : Nat} (address : n%8957952=114687) :
    MixedShortcutCandidate n := by
  have mod16 : n%16=15 := by
    simpa only [show 114687%16=15 by decide] using
      mod_of_period address (by decide : 16∣8957952)
  have mod9 : n%9=0 := by
    simpa only [show 114687%9=0 by decide] using
      mod_of_period address (by decide : 9∣8957952)
  have mod81 : n%81=72 := by
    simpa only [show 114687%81=72 by decide] using
      mod_of_period address (by decide : 81∣8957952)
  have mod729 : n%729=234 := by
    simpa only [show 114687%729=234 by decide] using
      mod_of_period address (by decide : 729∣8957952)
  have mod2187 : n%2187=963 := by
    simpa only [show 114687%2187=963 by decide] using
      mod_of_period address (by decide : 2187∣8957952)
  have mod4096 : n%4096=4095 := by
    simpa only [show 114687%4096=4095 by decide] using
      mod_of_period address (by decide : 4096∣8957952)
  refine ⟨?_,?_,?_⟩
  · refine ⟨Or.inr (Or.inr mod16),Or.inl mod9,?_,?_,?_,?_⟩
    · rw [mod81]; decide
    · rw [mod729]; decide
    · rw [mod2187]; decide
    · rw [mod2187]; decide
  · rw [mod4096]
    simpa only [show (2:Nat)^12-1=4095 by decide] using no_short_descent_allodd 12
  · intro c member
    have data : c.modulus∣8957952 ∧ 114687%c.modulus≠c.residue :=
      of_decide_eq_true (List.all_eq_true.mp address_check_114687 c member)
    have residue := mod_of_period address data.1
    exact fun hit => data.2 (residue.symm.trans hit)

/-- Every natural cofactor in this protected class is a canonical candidate. -/
theorem protected_45782_canonical_candidate (j : Nat) :
    MixedShortcutCandidate
      (562949953421312*(45782+1062882*j)+211106232532991) := by
  apply canonical_candidate_114687
  have address : 562949953421312*(45782+1062882*j)+211106232532991=
      114687+8957952*(2877129267244+66795331387392*j) := by ring
  rw [address,Nat.add_mul_mod_self_left]

theorem protected_45782_base_candidate (j : Nat) :
    MixedResidueCandidate
      (562949953421312*(45782+1062882*j)+211106232532991) :=
  (protected_45782_canonical_candidate j).1

#print axioms all_odd_prefix_nonfall
#print axioms no_short_descent_allodd
#print axioms canonical_candidate_3653631
#print axioms canonical_candidate_114687
#print axioms protected_140984_canonical_candidate
#print axioms protected_45782_canonical_candidate
#print axioms protected_140984_base_candidate
#print axioms protected_45782_base_candidate
end CollatzConjecture.CompositeProtectedResidualScope
