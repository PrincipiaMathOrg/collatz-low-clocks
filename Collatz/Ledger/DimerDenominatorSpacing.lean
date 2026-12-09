import Mathlib.Data.Nat.GCD.Basic

/-! # Cancellation of dimer intercepts along one orbit -/

namespace CollatzConjecture

/-- If two intercepts from a common starting phase both vanish modulo a
    factor coprime to two, the intercept between their endpoints vanishes too. -/
theorem dimerCancellation_separatingIntercept_dvd
    {m p q cFirst cMiddle cLast : ℕ} (hm : m.Coprime 2)
    (hcomp : cLast = 3 ^ q * cFirst + 2 ^ p * cMiddle)
    (hFirst : m ∣ cFirst) (hLast : m ∣ cLast) : m ∣ cMiddle := by
  have hleft : m ∣ 3 ^ q * cFirst := hFirst.trans (dvd_mul_left _ _)
  apply (hm.pow_right p).dvd_of_dvd_mul_left
  apply (Nat.dvd_add_iff_right hleft).mpr
  rwa [← hcomp]

/-- Three consecutive canceled intercepts cannot bracket a U and a V
    block in either order unless the cancellation modulus is one. -/
theorem dimerCancellation_modulus_eq_one_of_adjacentUV
    {m p c₀ c₁ c₂ : ℕ} (hm₂ : m.Coprime 2) (hm₃ : m.Coprime 3)
    (hblocks :
      (c₁ = 3 ^ 5 * c₀ + 2 ^ p * 51 ∧ c₂ = 3 ^ 7 * c₁ + 2 ^ (p + 8) * 651) ∨
      (c₁ = 3 ^ 7 * c₀ + 2 ^ p * 651 ∧ c₂ = 3 ^ 5 * c₁ + 2 ^ (p + 11) * 51))
    (h₀ : m ∣ c₀) (h₁ : m ∣ c₁) (h₂ : m ∣ c₂) : m = 1 := by
  have hboth : (m ∣ 51) ∧ (m ∣ 651) := by
    rcases hblocks with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact ⟨dimerCancellation_separatingIntercept_dvd hm₂ hu h₀ h₁,
        dimerCancellation_separatingIntercept_dvd hm₂ hv h₁ h₂⟩
    · exact ⟨dimerCancellation_separatingIntercept_dvd hm₂ hu h₁ h₂,
        dimerCancellation_separatingIntercept_dvd hm₂ hv h₀ h₁⟩
  have hthree : m ∣ 3 := by
    have hval : Nat.gcd 51 651 = 3 := by decide
    rw [← hval]
    exact Nat.dvd_gcd hboth.1 hboth.2
  have hdvd : m ∣ Nat.gcd m 3 := Nat.dvd_gcd (dvd_refl m) hthree
  rw [show Nat.gcd m 3 = 1 from hm₃] at hdvd
  exact Nat.dvd_one.mp hdvd

#print axioms dimerCancellation_separatingIntercept_dvd
#print axioms dimerCancellation_modulus_eq_one_of_adjacentUV

end CollatzConjecture
