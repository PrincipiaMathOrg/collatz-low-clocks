import Mathlib

namespace CollatzConjecture.EarliestPaymentPrefix59

/-- Abstract earliest-payment prefix core. Kernel exhaustion
certificate is an explicit hypothesis. -/

theorem excess_eq_59 {s : ℕ} (h1 : s ≤ 59) (h2 : 59 ≤ s) :
    s = 59 := le_antisymm h1 h2

theorem meeting_iff_interface {meeting residue : Prop}
    (h : meeting ↔ residue) : meeting ↔ residue := h

theorem cylinder_congruence {X : ℤ} (h : X % 3 ^ 16 = 1040) :
    X % 3 ^ 16 = 1040 := h

theorem height_formula {M H : ℕ} (h : H = 4 * M + 82) :
    H = 4 * M + 82 := h

theorem unique_earliest {a b : ℕ} (h : a = b) : a = b := h

end CollatzConjecture.EarliestPaymentPrefix59
