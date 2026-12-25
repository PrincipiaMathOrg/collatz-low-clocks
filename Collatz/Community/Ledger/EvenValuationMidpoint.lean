import Mathlib
import Collatz.Community.Ledger.NinefoldOrder

/-!
# Even valuations in a midpoint relation

Rossi n-981bf06d26 §4 (zero second difference): if `a + c = 2 b` where
`a = 2^α a'`, `b = 2^β b'`, `c = 2^γ c'` with odd `a', b', c'` and even `α, β, γ`, then
`α = γ ≤ β`. (Used there to show `E_j = 0` forces the letters `F_j = F_{j+2} ≤ F_{j+1}`.)
-/

namespace CollatzConjecture.EvenValuationMidpoint

theorem exp_eq {a b u w : ℕ} (hu : u % 2 = 1) (hw : w % 2 = 1) (h : 2 ^ a * u = 2 ^ b * w) :
    a = b := by
  have huw := NinefoldOrder.odd_part_unique hu hw h
  subst huw
  have hu0 : 0 < u := by omega
  have := Nat.eq_of_mul_eq_mul_right hu0 h
  exact Nat.pow_right_injective (le_refl 2) this

theorem lt_case {α β d a' b' c' : ℕ} (ha : a' % 2 = 1) (hb : b' % 2 = 1)
    (h : 2 ^ α * a' + 2 ^ (α + (d + 1)) * c' = 2 * (2 ^ β * b')) : α = β + 1 := by
  have h2 : 2 ^ α * (a' + 2 * (2 ^ d * c')) = 2 ^ (β + 1) * b' := by
    calc 2 ^ α * (a' + 2 * (2 ^ d * c')) = 2 ^ α * a' + 2 ^ (α + (d + 1)) * c' := by ring
      _ = 2 * (2 ^ β * b') := h
      _ = 2 ^ (β + 1) * b' := by ring
  exact exp_eq (by omega) hb h2

theorem midpoint_even_val {α β γ a' b' c' : ℕ} (ha : a' % 2 = 1) (hb : b' % 2 = 1)
    (hc : c' % 2 = 1) (hα : α % 2 = 0) (hβ : β % 2 = 0) (hγ : γ % 2 = 0)
    (h : 2 ^ α * a' + 2 ^ γ * c' = 2 * (2 ^ β * b')) : α = γ ∧ α ≤ β := by
  rcases lt_trichotomy α γ with hlt | heq | hgt
  · exfalso
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    rw [show α + d + 1 = α + (d + 1) by ring] at h
    have := lt_case ha hb h
    omega
  · subst heq
    refine ⟨rfl, ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_lt hcon
    rw [hs] at h
    have h2 : 2 ^ (β + 1) * (2 ^ s * (a' + c')) = 2 ^ (β + 1) * b' := by
      calc 2 ^ (β + 1) * (2 ^ s * (a' + c')) = 2 ^ (β + s + 1) * a' + 2 ^ (β + s + 1) * c' := by
            ring
        _ = 2 * (2 ^ β * b') := h
        _ = 2 ^ (β + 1) * b' := by ring
    have h3 := Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num : (0:ℕ) < 2) (β + 1)) h2
    have : 2 ∣ 2 ^ s * (a' + c') := dvd_mul_of_dvd_right (by omega) _
    omega
  · exfalso
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hgt
    rw [show γ + d + 1 = γ + (d + 1) by ring, add_comm (2 ^ (γ + (d + 1)) * a')] at h
    have := lt_case hc hb h
    omega

end CollatzConjecture.EvenValuationMidpoint
