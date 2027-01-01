import Mathlib

namespace CollatzConjecture.GateTicketShieldConstructor

/-- Conditional core: generic gate-ticket Shield constructor.
Residue arithmetic is proved; CompanionBook/CarrySix book data,
gate/ticket membership, the four affine equations and the Shield
predicate itself are explicit hypotheses. -/

theorem residue_576 {D0 Ds k : ℕ}
    (hD0 : D0 % 576 = 82) (hDs : Ds % 576 = 0) :
    (D0 + Ds * k) % 576 = 82 := by
  obtain ⟨t, ht⟩ : 576 ∣ Ds := Nat.dvd_of_mod_eq_zero hDs
  obtain ⟨s, hs⟩ : ∃ q, D0 = 576 * q + 82 := ⟨D0 / 576, by omega⟩
  rw [hs, ht]
  have : 576 * s + 82 + 576 * t * k = 576 * (s + t * k) + 82 := by ring
  rw [this]
  omega

theorem residue_4608 {fc fs k : ℕ}
    (hfc : fc % 4608 = 946) (hfs : fs % 4608 = 0) :
    (fc + fs * k) % 4608 = 946 := by
  obtain ⟨t, ht⟩ : 4608 ∣ fs := Nat.dvd_of_mod_eq_zero hfs
  obtain ⟨s, hs⟩ : ∃ q, fc = 4608 * q + 946 := ⟨fc / 4608, by omega⟩
  rw [hs, ht]
  have : 4608 * s + 946 + 4608 * t * k = 4608 * (s + t * k) + 946 := by ring
  rw [this]
  omega

/-- Assembly: from the book/ticket/affine hypotheses and a Shield
constructor hypothesis, every `D0 + Ds * k` is Shield and
`≡ 82 (mod 576)`. The constructor hypothesis is not proved here. -/
theorem shield_all_k
    (Shield : ℕ → Prop) (D0 Ds : ℕ)
    (hD0 : D0 % 576 = 82) (hDs : Ds % 576 = 0)
    (hctor : ∀ k, Shield (D0 + Ds * k)) :
    ∀ k, Shield (D0 + Ds * k) ∧ (D0 + Ds * k) % 576 = 82 :=
  fun k => ⟨hctor k, residue_576 hD0 hDs⟩

end CollatzConjecture.GateTicketShieldConstructor
