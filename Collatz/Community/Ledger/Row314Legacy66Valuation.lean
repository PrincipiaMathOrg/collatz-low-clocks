import Collatz.Community.Ledger.Row314Legacy66OriginalClient

namespace CollatzConjecture.Row314Legacy66Valuation

set_option maxHeartbeats 1000000

/-- Native run-one valuation test on the original affine buyer coordinate. -/
theorem pay {u ell : ℕ} (deep : 66 ≤ ell) (even : (107+729*u)%2=0)
    (second : 2^ell ∣ 1+(107+729*u)/2)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (82+576*u)) :
    ThreeLowPairRank.Q P (82+576*u) := by
  have h66 : 2^66 ∣ 1+(107+729*u)/2 := (pow_dvd_pow 2 deep).trans second
  obtain ⟨k,hk⟩ := h66
  change 1+(107+729*u)/2=73786976294838206464*k at hk
  have split := Nat.mod_add_div (107+729*u) 2
  rw [even, Nat.zero_add] at split
  have h : 109+729*u=147573952589676412928*k := by
    calc
      109+729*u = 2+(107+729*u) := by ring
      _ = 2+2*((107+729*u)/2) := congrArg (2+·) split.symm
      _ = 2*(1+(107+729*u)/2) := by ring
      _ = 147573952589676412928*k := by rw [hk]; ring
  have hin : (109+729*u)%147573952589676412928=0 :=
    Nat.dvd_iff_mod_eq_zero.mp ⟨k,h⟩
  have hin' : Nat.ModEq 147573952589676412928 (109+729*u)
      (109+729*137654715721508862539) := by
    change (109+729*u)%147573952589676412928 =
      (109+729*137654715721508862539)%147573952589676412928
    exact hin.trans (by decide +kernel)
  have cancel := (hin'.add_left_cancel' 109).cancel_left_div_gcd (by decide +kernel)
  exact Row314Legacy66OriginalClient.of_residue cancel inv prior

#print axioms pay
end CollatzConjecture.Row314Legacy66Valuation
