import Collatz.Community.Ledger.Row314Common13Phases

namespace CollatzConjecture.Row314Common13NativePorts
open Row314Common13Original (issuer Span)
open Row314RunOneSourceOriginalClient (Witness)

abbrev exact31 (t : ℕ) := 364545938020976434 + 519400496868360192*t
abbrev exact32 (t : ℕ) := 104845689586796338 + 1038800993736720384*t
abbrev exact33 (t : ℕ) := 1663047180191876914 + 2077601987473440768*t
abbrev common34 (t : ℕ) := 624246186455156530 + 2077601987473440768*t

theorem odd31
    (fund : ∀ j, Witness (exact31 (1+81*j))) (j : ℕ) :
    Witness (issuer (5+8*(1+81*j))) := by
  have eq : issuer (5+8*(1+81*j)) = exact31 (1+81*j) := by
    unfold issuer exact31
    ring
  simpa only [eq] using fund j

/-- Sort by the actual binary cofactor. These three branches cover the whole
last issuer phase, including j=0. -/
theorem odd32
    (f32 : ∀ j, Witness (exact32 (21+81*j)))
    (f33 : ∀ j, Witness (exact33 (30+81*j)))
    (f34 : ∀ j, Witness (common34 (71+81*j))) (j : ℕ) :
    Witness (issuer (1+8*(42+81*j))) := by
  by_cases even : j%2=0
  · have eq : issuer (1+8*(42+81*j)) = exact32 (21+81*(j/2)) := by
      unfold issuer exact32
      omega
    rw [eq]
    exact f32 _
  by_cases first : j%4=1
  · have eq : issuer (1+8*(42+81*j)) = exact33 (30+81*(j/4)) := by
      unfold issuer exact33
      omega
    rw [eq]
    exact f33 _
  · have eq : issuer (1+8*(42+81*j)) = common34 (71+81*(j/4)) := by
      unfold issuer common34
      omega
    rw [eq]
    exact f34 _

theorem span
    (even29 : ∀ j, Witness (issuer (2*(47+81*j))))
    (odd30 : ∀ j, Witness (issuer (3+4*(43+81*j))))
    (f31 : ∀ j, Witness (exact31 (1+81*j)))
    (f32 : ∀ j, Witness (exact32 (21+81*j)))
    (f33 : ∀ j, Witness (exact33 (30+81*j)))
    (f34 : ∀ j, Witness (common34 (71+81*j))) : Span 13 81 :=
  Row314Common13Phases.join even29 odd30 (odd31 f31) (odd32 f32 f33 f34)

#print axioms odd31
#print axioms odd32
#print axioms span
end CollatzConjecture.Row314Common13NativePorts
