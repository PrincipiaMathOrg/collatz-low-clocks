import Mathlib.Tactic

/-! Legacy helper classification (lean-503cfd989b0c), after tcejvan19.

Plain significance: abstract formalization/verification of the exact
escape shape for whole-class legacy Floor helpers at a rank with
`W(B)=B`. It is not a new payment mechanism, exhibits no helper for
any concrete residual class, discharges no callback, and does not
prove Collatz. The catalogue facts (25 legacy classes, companion-five
Floor price 1, best non-Floor price `2^30`, slope identity with error)
are explicit hypotheses where used, because the part text does not
name their landed definitions.

Core: an affordable helper `p*c < B` is either price 1 with `c < B`,
or `p ≥ 2` and then `c/B < 1/p` (rational form `p*c < B`), in
particular if `2^k ≤ p` then `2^k*c < B`: clock excess at least `k`
in the exact integer sense. Bounded clocks give a finite exponent
bound, so any escape with unbounded excess is input-dependent. -/
namespace CollatzConjecture.Row314LegacyHelperClassification

/-- Affordable helper at weight `W(B)=B`: price times helper below buyer. -/
def Affordable (p c B : ℕ) : Prop := p * c < B

theorem classification {p c B : ℕ} (hp : 0 < p) (h : Affordable p c B) :
    (p = 1 ∧ c < B) ∨ (2 ≤ p ∧ p * c < B) := by
  unfold Affordable at h
  by_cases h1 : p = 1
  · exact Or.inl ⟨h1, by simpa [h1] using h⟩
  · exact Or.inr ⟨by omega, h⟩

/-- Rational ratio form: `c/B < 1/p` whenever `p*c < B`, `B,p > 0`. -/
theorem ratio_lt {p c B : ℕ} (hp : 0 < p) (hB : 0 < B)
    (h : Affordable p c B) : (c : ℚ) / B < 1 / p := by
  unfold Affordable at h
  rw [div_lt_div_iff₀ (by exact_mod_cast hB) (by exact_mod_cast hp)]
  simp only [one_mul]
  have h2 : c * p < B := by rw [mul_comm]; exact h
  exact_mod_cast h2

/-- Clock-excess form: price at least `2^k` forces `2^k*c < B`. -/
theorem clock_excess {p c B k : ℕ} (hk : 2 ^ k ≤ p)
    (h : Affordable p c B) : 2 ^ k * c < B :=
  lt_of_le_of_lt (Nat.mul_le_mul_right c hk) h

/-- Best non-Floor price `2^30` (hypothesis) forces ratio below `2^-30`
in integer form. -/
theorem excess_thirty {p c B : ℕ} (hp : 2 ^ 30 ≤ p)
    (h : Affordable p c B) : 2 ^ 30 * c < B :=
  clock_excess hp h

/-- Slope identity, exact integer consequence: if the affine slope
identity gives `2^j * 3^a * c ≤ 2^i * 3^a' * B`-type control in the
form `2^d * c ≤ B` with `d` the clock excess, affordability at price
`p ≤ 2^d` is the only possible regime; contrapositively price above
`2^d` with `B ≤ 2^d * c` is unaffordable. -/
theorem unaffordable_of_slope {p c B d : ℕ} (hB : B ≤ 2 ^ d * c)
    (hp : 2 ^ d ≤ p) (hc : 0 < c) : ¬ Affordable p c B := by
  intro h
  unfold Affordable at h
  have h1 : 2 ^ d * c ≤ p * c := Nat.mul_le_mul_right c hp
  omega

/-- Bounded clocks: exponents `j,a ≤ K` give slope factor at most
`2^K * 3^K`, a fixed finite bound; hence unbounded clock excess
cannot come from a bounded-clock affine subclass. -/
theorem bounded_clock_factor {j a K : ℕ} (hj : j ≤ K) (ha : a ≤ K) :
    2 ^ j * 3 ^ a ≤ 2 ^ K * 3 ^ K :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hj)
    (Nat.pow_le_pow_right (by norm_num) ha)

/-- Full dichotomy with catalogue hypotheses explicit: either Floor
price-1 helper below buyer, or non-Floor price at least `2^30` with
`2^30*c < B`. -/
theorem dichotomy {p c B : ℕ} (hp : 0 < p)
    (hcat : p = 1 ∨ 2 ^ 30 ≤ p) (h : Affordable p c B) :
    (p = 1 ∧ c < B) ∨ (2 ^ 30 ≤ p ∧ 2 ^ 30 * c < B) := by
  rcases hcat with h1 | h30
  · exact Or.inl ⟨h1, by unfold Affordable at h; simpa [h1] using h⟩
  · exact Or.inr ⟨h30, excess_thirty h30 h⟩

end CollatzConjecture.Row314LegacyHelperClassification
