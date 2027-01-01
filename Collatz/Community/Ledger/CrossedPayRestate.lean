import Mathlib.Tactic

namespace CollatzConjecture.CrossedPayRestate

def Crossed (W : ℕ → ℕ) (parent : ℕ → ℕ)
    (Meets : ℕ → ℕ → Prop) (h : ℕ) : Prop :=
  ∃ c, 0 < c ∧ c % 9 = 1 ∧ W c < W (parent h) ∧
    Meets (parent h) (9 * c - 1) ∧ Meets (9 * parent h - 1) c

def PaidCrossed (Paid : Prop) (W : ℕ → ℕ) (parent : ℕ → ℕ)
    (Meets : ℕ → ℕ → Prop) (h : ℕ) : Prop :=
  Paid ∨ Crossed W parent Meets h

theorem pay_of_crossed {W parent : ℕ → ℕ} {Meets : ℕ → ℕ → Prop}
    {Q : ℕ → Prop} {h : ℕ}
    (hcross : Crossed W parent Meets h)
    (hpay : ∀ c, 0 < c → c % 9 = 1 → W c < W (parent h) →
      Meets (parent h) (9 * c - 1) → Meets (9 * parent h - 1) c →
      Q (parent h)) :
    Q (parent h) := by
  obtain ⟨c, hc0, hc9, hlt, hm1, hm2⟩ := hcross
  exact hpay c hc0 hc9 hlt hm1 hm2

end CollatzConjecture.CrossedPayRestate
