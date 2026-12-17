import Collatz.Community.Ledger.Row314TermChecker
namespace CollatzConjecture.Row314MaskBridge
/-- Mask bridge: if r < m, m ∣ 729, and (k % 729) % m = r % m then k = r + m * j.
    Since r < m, r % m = r.  m ∣ 729 implies m ∣ k - (k % 729) form via Nat.mod_mod_of_dvd. -/
theorem active_of_opt {k r m : Nat} (hr : r < m) (hm : m ∣ 729)
    (hbit : (k % 729) % m = r % m) : ∃ j, k = r + m * j := by
  have hrm : r % m = r := Nat.mod_eq_of_lt hr
  have hk : k % m = r := by
    have h := Nat.mod_mod_of_dvd k hm
    rw [hbit, hrm] at h
    exact h.symm
  refine ⟨k / m, ?_⟩
  have hdm := Nat.div_add_mod k m
  rw [hk] at hdm
  omega
/-- Transport form: any property P holding on the whole progression r + m*j
    holds at k when the mask bit is active. -/
theorem active_of_opt_transport {P : Nat → Prop} {k r m : Nat} (hr : r < m)
    (hm : m ∣ 729) (hbit : (k % 729) % m = r % m)
    (hP : ∀ j, P (r + m * j)) : P k := by
  obtain ⟨j, hj⟩ := active_of_opt hr hm hbit
  rw [hj]; exact hP j
#print axioms active_of_opt
end CollatzConjecture.Row314MaskBridge
