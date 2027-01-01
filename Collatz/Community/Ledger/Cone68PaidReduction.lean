import Mathlib.Tactic

namespace CollatzConjecture.Cone68PaidReduction

/-- Paid reduction: if every `v ∈ A` outside `S` is already Paid
    (pointwise D-payment, explicit hypothesis), then Paid on all of
    `A` iff Paid on all of `S`, given `S ⊆ A`. Identification with
    Cone68/Row314 Paid is unproved. -/
theorem paid_all_iff {α : Type*} {A S : Set α} {Paid : α → Prop}
    (hSA : S ⊆ A)
    (hout : ∀ v ∈ A, v ∉ S → Paid v) :
    (∀ v ∈ A, Paid v) ↔ ∀ v ∈ S, Paid v := by
  constructor
  · intro h v hv; exact h v (hSA hv)
  · intro h v hv
    by_cases hvs : v ∈ S
    · exact h v hvs
    · exact hout v hv hvs

/-- J forced form arithmetic: `J = a * (Y + 68) - 8819` gives
    `J + 8819 = a * (Y + 68)`. -/
theorem j_add {a Y J : ℤ} (hJ : J = a * (Y + 68) - 8819) :
    J + 8819 = a * (Y + 68) := by rw [hJ]; ring

/-- Parameter congruence: `a = 81 * q + 47` gives `a % 81 = 47`.
    Note this alone does not imply `a` odd (`47 + 81 = 128`); parity
    needs the extra hypothesis that `q` is even, recorded separately. -/
theorem mod81_of_eq {a q : ℤ} (h : a = 81 * q + 47) : a % 81 = 47 := by
  omega

/-- With `q` even, `a = 81 * q + 47` is odd: `a % 2 = 1`. -/
theorem odd_of_mod81_even {a q : ℤ} (h : a = 81 * q + 47)
    (hq : ∃ r : ℤ, q = 2 * r) : a % 2 = 1 := by
  obtain ⟨r, hr⟩ := hq
  omega

end CollatzConjecture.Cone68PaidReduction
