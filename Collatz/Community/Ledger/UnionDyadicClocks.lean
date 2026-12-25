import Mathlib.Tactic

namespace CollatzConjecture.UnionDyadicClocks

/- Union dyadic collapse + canonical clocks/intercept equations,
abstract core. Contact-class, Shield and donor identifications are
explicit hypotheses here, not claimed. -/

/-- Dyadic collapse: a contact class mod `M` restricts to the
dyadic class mod `2^e` whenever `2^e ∣ M` (in particular for
`e = v2 M`). -/
theorem dyadic_collapse {a b M : ℤ} {e : ℕ}
    (h : a ≡ b [ZMOD M]) (hdvd : (2 : ℤ) ^ e ∣ M) :
    a ≡ b [ZMOD (2 : ℤ) ^ e] :=
  Int.ModEq.of_dvd hdvd h

/-- Canonical max clocks `p = 6 + v2 k + e`, `q = 5 + v2 s + e`:
their difference and sum are independent of the dyadic depth `e`
in the stated way. -/
theorem clock_arithmetic {vk vs e : ℤ} :
    (6 + vk + e) - (5 + vs + e) = 1 + vk - vs ∧
    (6 + vk + e) + (5 + vs + e) = 11 + vk + vs + 2 * e := by
  constructor <;> ring

/-- Same linked `B0`: if both arms link to `B0`, they agree;
positivity is preserved. -/
theorem same_linked_B0 {B0 x y : ℚ} (hx : x = B0) (hy : y = B0)
    (hB : 0 < B0) : x = y ∧ 0 < x ∧ 0 < y := by
  subst hx; subst hy; exact ⟨rfl, hB, hB⟩

/-- Density `D = N_E / (s * 2^E)`: positivity and the scaling
identity `D * (s * 2^E) = N_E` under explicit sign hypotheses. -/
theorem density_eq {N s D : ℚ} {E : ℕ} (hs : 0 < s) (hN : 0 ≤ N)
    (hD : D = N / (s * 2 ^ E)) :
    0 ≤ D ∧ D * (s * 2 ^ E) = N := by
  have hpos : (0 : ℚ) < s * 2 ^ E := by positivity
  constructor
  · rw [hD]; positivity
  · rw [hD]; field_simp

/-- Intercept equations: an affine lower/upper pair
`y = m₁ x + b₁`, `y = m₂ x + b₂` with distinct slopes meet at the
exact intercept abscissa, and the lower line is below the upper
exactly on the stated side. -/
theorem intercept_solve {m₁ m₂ b₁ b₂ x : ℚ} (hm : m₁ ≠ m₂)
    (h : m₁ * x + b₁ = m₂ * x + b₂) :
    x = (b₂ - b₁) / (m₁ - m₂) := by
  field_simp
  linarith [h]

theorem intercept_side {m₁ m₂ b₁ b₂ x : ℚ} (hm : m₂ < m₁) :
    m₁ * x + b₁ ≤ m₂ * x + b₂ ↔ x ≤ (b₂ - b₁) / (m₁ - m₂) := by
  rw [le_div_iff₀ (by linarith : (0 : ℚ) < m₁ - m₂)]
  constructor <;> intro h <;> nlinarith [h]

/-- Slope-pair count packaging: 430 pairs split as stated, and the
lower bound comparison `814/177147` is positive and below `1/100`. -/
theorem slope_pairs_and_bound :
    430 = 215 + 215 ∧ (0 : ℚ) < 814 / 177147 ∧
    (814 : ℚ) / 177147 < 1 / 100 := by
  norm_num

/-- Parity normalization packaging: an even contact representative
halves to an integer representative of the halved class. -/
theorem parity_halve {a b M : ℤ} (ha : Even a) (hb : Even b)
    (hM : Even M) (h : a ≡ b [ZMOD M]) :
    ∃ a' b' M' : ℤ, a = 2 * a' ∧ b = 2 * b' ∧ M = 2 * M' ∧
      a' ≡ b' [ZMOD M'] := by
  obtain ⟨a', ha'⟩ := ha
  obtain ⟨b', hb'⟩ := hb
  obtain ⟨M', hM'⟩ := hM
  refine ⟨a', b', M', by omega, by omega, by omega, ?_⟩
  rw [Int.modEq_iff_dvd] at h ⊢
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  have hM2 : M = 2 * M' := by omega
  have h2 : (2 : ℤ) * (b' - a') = 2 * (M' * k) := by
    have e1 : b - a = 2 * (b' - a') := by omega
    have e2 : M * k = 2 * (M' * k) := by rw [hM2]; ring
    rw [← e1, hk, e2]
  linarith [h2]

end CollatzConjecture.UnionDyadicClocks
