import Mathlib

/-!
# Fee/rate/grade case table on family S

Formalizes the exact arithmetic core of Theorems 1-2 of note
n-0b59976860: the `idx` formulas for the family `S` parents, the fee
dichotomy (`2^30` if Shield, else `2^(96+32g)`), the rate dichotomy
(`1` iff Discounted, else `K * fee` with `K ≥ 2`), and the fee-ratio
criterion `fee₁ ≤ 4 * fee₂` iff not (`¬Shield₁ ∧ (Shield₂ ∨ g₁ > g₂)`).

`Shield`/`Discounted` enter as boolean inputs and the grade as a
natural number: identifying them with the route definitions
(`Row314CarrySixShield.Shield`, `Discounted`, `grade (idx b)`) and
deciding them at `B1`/`B2` are unproved inputs, as is the prev
comparison consuming this table. Conditional interface.
-/

namespace CollatzConjecture.FeeRateGradeTableS

def B1 (u : ℕ) : ℕ := 22957714 + 42467328 * u

def B2 (u : ℕ) : ℕ := 103309714 + 191102976 * u

/-- The foot index `idx b = ((b % 419904) - 82) / 576`. -/
def idx (b : ℕ) : ℕ := ((b % 419904) - 82) / 576

theorem idx_B1 (u : ℕ) : idx (B1 u) = (491 + 99 * u) % 729 := by
  unfold idx B1
  have h := Nat.div_add_mod (491 + 99 * u) 729
  have hr : (491 + 99 * u) % 729 < 729 := Nat.mod_lt _ (by norm_num)
  omega

theorem idx_B2 (u : ℕ) : idx (B2 u) = (23 + 81 * u) % 729 := by
  unfold idx B2
  have h := Nat.div_add_mod (23 + 81 * u) 729
  have hr : (23 + 81 * u) % 729 < 729 := Nat.mod_lt _ (by norm_num)
  omega

/-- Fee dichotomy: low fee `2^30` under Shield, else `2^(96+32g)`. -/
def fee (shield : Bool) (g : ℕ) : ℕ :=
  if shield then 2 ^ 30 else 2 ^ (96 + 32 * g)

theorem fee_shield (g : ℕ) : fee true g = 2 ^ 30 := rfl

theorem fee_not_shield (g : ℕ) : fee false g = 2 ^ (96 + 32 * g) := rfl

theorem fee_pos (shield : Bool) (g : ℕ) : 0 < fee shield g := by
  unfold fee
  split <;> positivity

theorem fee_ge_low (shield : Bool) (g : ℕ) : 2 ^ 30 ≤ fee shield g := by
  unfold fee
  split
  · exact le_rfl
  · apply Nat.pow_le_pow_right (by norm_num)
    omega

/-- Rate dichotomy: `1` if Discounted, else `K * fee`. -/
def rate (disc shield : Bool) (K g : ℕ) : ℕ :=
  if disc then 1 else K * fee shield g

theorem rate_of_disc (shield : Bool) (K g : ℕ) :
    rate true shield K g = 1 := rfl

theorem rate_of_not_disc (shield : Bool) (K g : ℕ) :
    rate false shield K g = K * fee shield g := rfl

theorem rate_eq_one_iff {disc shield : Bool} {K g : ℕ} (hK : 2 ≤ K) :
    rate disc shield K g = 1 ↔ disc = true := by
  cases disc with
  | true => simp [rate]
  | false =>
    simp only [rate, Bool.false_eq_true, iff_false]
    intro h
    have hdvd : K ∣ 1 := ⟨fee shield g, h.symm⟩
    have hK1 : K ≤ 1 := Nat.le_of_dvd (by norm_num) hdvd
    omega

/-- Fee-ratio criterion (Theorem 2 of n-0b59976860):
`fee₁ ≤ 4 * fee₂` iff not (`¬Shield₁ ∧ (Shield₂ ∨ g₁ > g₂)`). -/
theorem fee_le_four_mul_iff (s1 s2 : Bool) (g1 g2 : ℕ) :
    fee s1 g1 ≤ 4 * fee s2 g2 ↔
      ¬ (s1 = false ∧ (s2 = true ∨ g2 < g1)) := by
  cases s1 with
  | true =>
    simp only [fee_shield, Bool.true_eq_false, false_and, not_false_eq_true,
      iff_true]
    calc 2 ^ 30 ≤ fee s2 g2 := fee_ge_low s2 g2
      _ ≤ 4 * fee s2 g2 := by
          have := fee_pos s2 g2
          omega
  | false =>
    cases s2 with
    | true =>
      simp only [fee_not_shield, fee_shield, true_and,
        true_or, not_true_eq_false, iff_false]
      have h1 : (2 : ℕ) ^ 96 ≤ 2 ^ (96 + 32 * g1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : (4 : ℕ) * 2 ^ 30 = 2 ^ 32 := by norm_num
      have h3 : (2 : ℕ) ^ 32 < 2 ^ 96 :=
        Nat.pow_lt_pow_right (by norm_num) (by norm_num)
      omega
    | false =>
      simp only [fee_not_shield, true_and,
        Bool.false_eq_true, false_or]
      have h4 : (4 : ℕ) * 2 ^ (96 + 32 * g2) = 2 ^ (98 + 32 * g2) := by
        calc (4 : ℕ) * 2 ^ (96 + 32 * g2) = 2 ^ 2 * 2 ^ (96 + 32 * g2) := by
              norm_num
          _ = 2 ^ (98 + 32 * g2) := by
              rw [← pow_add]
              congr 1
              ring
      rw [h4, Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)]
      omega

end CollatzConjecture.FeeRateGradeTableS
