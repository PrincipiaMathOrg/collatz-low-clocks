import Collatz.Ledger.PowerPairedLogLarge
import Collatz.Ledger.PowerPairedLogRational

namespace CollatzConjecture.PowerPairedLog

private theorem small_table (b : ℕ) (h : b < 36) :
    let m := Nat.log2 (3^b)
    2^m ≤ 3^b ∧ 3^b ≤ 2^(b/2)*(2^(m+2)-3^b) ∧
    (2^(b/2)*(2^(m+1)-3^b)<3^b →
      (m+1=2 ∧ b=1) ∨ (m+1=5 ∧ b=3) ∨ (m+1=8 ∧ b=5)) := by
  interval_cases b <;> decide +kernel

/-- All one-sided exponentially close pairs of powers, with the exact
integer scale required by the two simultaneous equations at a return. -/
theorem separation {A B : ℕ} (p : 3^B < 2^A) (h : 2^(B/2)*(2^A-3^B)<3^B) :
    (A=2 ∧ B=1) ∨ (A=5 ∧ B=3) ∨ (A=8 ∧ B=5) := by
  rcases lt_or_ge B 36 with small|large
  · obtain ⟨l,u,c⟩ := small_table B small
    let m := Nat.log2 (3^B)
    have ll : m < A := lt_of_not_ge fun z =>
      p.not_ge ((Nat.pow_le_pow_right (by decide : 0<2) z).trans l)
    have uu : A < m+2 := by
      by_contra! bot
      exact h.not_ge (u.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
        (Nat.pow_le_pow_right (by decide : 0<2) bot) _)))
    rw [show A=m+1 by omega] at h ⊢
    exact c h
  obtain ⟨p₀,h₀⟩ := gap_of_powers p h
  rcases le_total B 51200 with b|b
  · exact False.elim (compare_middle large b p₀ h₀)
  obtain ⟨lo,hi⟩ := narrow large p₀ h₀
  exact False.elim (large_exclusion b lo hi p₀ h₀)

#print axioms separation
end CollatzConjecture.PowerPairedLog
