import Collatz.Community.Ledger.SignedResonanceVanishing
import Collatz.Community.Ledger.CosSecondMoment

/-!
# Full-period mean `2^{-t}` for the corrected `φ` (item (2) of lean-113800ec664b)

Let `c_j` represent `3^j 4^{-j} 2^{-P₀}` modulo `3^N`, i.e. `U c_j ≡ 3^j 4^{t-1-j} (mod 3^N)` with
`U = 4^{t-1} 2^{P₀}`. If `4^t < 3^N` then
`(∑_{m<3^N} ∏_{j<t} cos²(π m c_j / 3^N)) / 3^N = 2^{-t}`.
The resonance input is `SignedResonanceNumerator.eq_zero_of_dvd`; the averaging is
`CosSecondMoment.mean_prod_cos_sq`.
-/

namespace CollatzConjecture.PhiSecondMoment


open Finset

/-- No nonzero `{-1,0,1}` combination of the `c_j` vanishes modulo `3^N`. -/
theorem no_resonance {t N : ℕ} (h4 : 4 ^ t < 3 ^ N) (U : ℤ) (c : Fin t → ℤ)
    (hc : ∀ j : Fin t, (3 : ℤ) ^ N ∣ U * c j - 3 ^ (j : ℕ) * 4 ^ (t - 1 - j)) :
    ∀ ε : Fin t → ℤ, (∀ j, ε j ∈ CosSecondMoment.S) →
      ((3 ^ N : ℕ) : ℤ) ∣ ∑ j, ε j * c j → ε = 0 := by
  intro ε hε hd
  let ε' : ℕ → ℤ := fun n => if h : n < t then ε ⟨n, h⟩ else 0
  have hε' : ∀ j < t, ε' j = -1 ∨ ε' j = 0 ∨ ε' j = 1 := by
    intro j hj
    have := hε ⟨j, hj⟩
    simp only [ε', dif_pos hj]
    simpa [CosSecondMoment.S] using this
  have hA : SignedResonanceNumerator.A t ε' =
      ∑ j : Fin t, ε j * (3 ^ (j : ℕ) * 4 ^ (t - 1 - j)) := by
    unfold SignedResonanceNumerator.A
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro j _
    simp [ε', j.isLt]
    ring
  have hdvd : (3 : ℤ) ^ N ∣ SignedResonanceNumerator.A t ε' := by
    rw [hA]
    have h1 : (3 : ℤ) ^ N ∣ U * ∑ j, ε j * c j := by
      push_cast at hd
      exact Dvd.dvd.mul_left hd U
    have h2 : (3 : ℤ) ^ N ∣ ∑ j : Fin t, ε j * (U * c j - 3 ^ (j : ℕ) * 4 ^ (t - 1 - j)) :=
      dvd_sum fun j _ => Dvd.dvd.mul_left (hc j) _
    have h3 : ∑ j : Fin t, ε j * (3 ^ (j : ℕ) * 4 ^ (t - 1 - j)) = U * ∑ j, ε j * c j -
        ∑ j : Fin t, ε j * (U * c j - 3 ^ (j : ℕ) * 4 ^ (t - 1 - j)) := by
      rw [mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      ring
    rw [h3]
    exact dvd_sub h1 h2
  have hz := SignedResonanceNumerator.eq_zero_of_dvd hε' h4 hdvd
  funext j
  simpa [ε', j.isLt] using hz j j.isLt

/-- `mean_{m mod 3^N} φ(m)^2 = 2^{-t}` for the corrected `φ`. -/
theorem mean_phi_sq {t N : ℕ} (h4 : 4 ^ t < 3 ^ N) (U : ℤ) (c : Fin t → ℤ)
    (hc : ∀ j : Fin t, (3 : ℤ) ^ N ∣ U * c j - 3 ^ (j : ℕ) * 4 ^ (t - 1 - j)) :
    (∑ m ∈ range (3 ^ N), ∏ j, Real.cos (Real.pi * m * c j / (3 ^ N : ℕ)) ^ 2) /
      (3 ^ N : ℕ) = 1 / 2 ^ t :=
  CosSecondMoment.mean_prod_cos_sq (by positivity) c (no_resonance h4 U c hc)

end CollatzConjecture.PhiSecondMoment
