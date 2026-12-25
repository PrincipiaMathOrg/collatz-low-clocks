import Collatz.Community.Ledger.H2MassMomentCore

/- H2 mass moments / physical ticket catalogue
   (lean-f4b6cae3e8bb), second staged slice. Exact
   arithmetic of the ticket class 2098 mod 2304 and of
   the grade weight y = 3^(min(i,j)-6), x = 2304/m.
   NOT established here: the deduplicated ticket set,
   CRT intersections with native Floor congruences,
   Raised exclusion, that actual tickets have grades
   i,j >= 6, the 628-row grouping, or that the printed
   A and B equal the catalogue sums Sigma x, Sigma x^2 y.
   Collatz is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.H2TicketClassCore

/-- Every member of the class 2098 mod 2304 is exactly
    twice an odd number: 2098 = 2*1049, 2304 = 2*1152,
    and 1049 + 1152k is odd. Hence v2(m) = 1. -/
theorem ticket_two_adic (k : ℕ) :
    2098 + 2304 * k = 2 * (1049 + 1152 * k) ∧
      Odd (1049 + 1152 * k) ∧
      (2098 + 2304 * k) % 4 = 2 ∧
      (2098 + 2304 * k) / 2 % 2 = 1 := by
  refine ⟨by ring, ⟨524 + 576 * k, by ring⟩, by omega, by omega⟩

/-- No member of the class is divisible by 3:
    2098 % 3 = 1 and 2304 % 3 = 0. Together with
    v2(m) = 1 and 2304 = 2^8 * 3^2, gcd(m, 2304) = 2
    at the level of the prime factors 2 and 3. -/
theorem ticket_three_adic (k : ℕ) :
    (2098 + 2304 * k) % 3 = 1 ∧
      ¬ 3 ∣ (2098 + 2304 * k) ∧
      (2098 + 2304 * k) % 2 = 0 := by
  refine ⟨by omega, by omega, by omega⟩

/-- Grouping key: (2098 + 2304k) / 2304 = k, since
    2098 < 2304. Distinct keys give distinct members,
    so grouping by k = m / 2304 separates the class. -/
theorem ticket_grouping (k : ℕ) :
    (2098 + 2304 * k) / 2304 = k ∧
      (2098 + 2304 * k) % 2304 = 2098 := by
  constructor <;> omega

theorem ticket_injective {k₁ k₂ : ℕ}
    (h : 2098 + 2304 * k₁ = 2098 + 2304 * k₂) :
    k₁ = k₂ := by
  omega

/-- Grade weight bounds: for i, j >= 6,
    y = 3^(min(i,j)-6) satisfies 1 <= y,
    y <= 3^(i-6), y <= 3^(j-6), and y is attained
    by the smaller grade. -/
theorem grade_weight {i j : ℕ} (_hi : 6 ≤ i) (_hj : 6 ≤ j) :
    1 ≤ 3 ^ (min i j - 6) ∧
      3 ^ (min i j - 6) ≤ 3 ^ (i - 6) ∧
      3 ^ (min i j - 6) ≤ 3 ^ (j - 6) ∧
      (i ≤ j → 3 ^ (min i j - 6) = 3 ^ (i - 6)) ∧
      (j ≤ i → 3 ^ (min i j - 6) = 3 ^ (j - 6)) := by
  refine ⟨Nat.one_le_pow _ _ (by norm_num), ?_, ?_, ?_, ?_⟩
  · exact Nat.pow_le_pow_right (by norm_num)
      (Nat.sub_le_sub_right (min_le_left i j) 6)
  · exact Nat.pow_le_pow_right (by norm_num)
      (Nat.sub_le_sub_right (min_le_right i j) 6)
  · intro h; rw [min_eq_left h]
  · intro h; rw [min_eq_right h]

/-- Weight x = 2304/m on the class: positive, at most
    2304/2098 = 1152/1049 (attained at k = 0), and
    x < 1 once k >= 1. -/
theorem ticket_x_bounds (k : ℕ) :
    (0 : ℚ) < 2304 / (2098 + 2304 * k : ℕ) ∧
      (2304 : ℚ) / (2098 + 2304 * k : ℕ) ≤ 1152 / 1049 ∧
      (1 ≤ k → (2304 : ℚ) / (2098 + 2304 * k : ℕ) < 1) := by
  have hm : (2098 : ℚ) ≤ (2098 + 2304 * k : ℕ) := by
    push_cast
    have hk : (0 : ℚ) ≤ k := Nat.cast_nonneg k
    linarith
  have hmpos : (0 : ℚ) < (2098 + 2304 * k : ℕ) := by positivity
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ hmpos (by norm_num : (0:ℚ) < 1049)]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℚ) k]
  · intro hk
    rw [div_lt_one hmpos]
    push_cast
    have : (1 : ℚ) ≤ k := by exact_mod_cast hk
    linarith

/-- Moment term identity: x^2 y with x = 2304/m is
    2304^2 * y / m^2, and the node-charge hypothesis
    1 <= x*y is equivalent to m <= 2304 * y. Whether
    actual catalogue rows satisfy it is NOT proved. -/
theorem moment_term {m : ℕ} (hm : 0 < m) (y : ℚ) :
    ((2304 : ℚ) / m) ^ 2 * y = 2304 ^ 2 * y / m ^ 2 ∧
      (1 ≤ (2304 : ℚ) / m * y ↔ (m : ℚ) ≤ 2304 * y) := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  constructor
  · field_simp
  · rw [div_mul_eq_mul_div, le_div_iff₀ hm']
    constructor <;> intro h <;> linarith

/-- Composition interface: ticket-class arithmetic plus
    catalogue identification giving the moment sums,
    as caller hypotheses. The identification of the
    actual ticket set and sums is NOT proved here. -/
theorem catalogue_package {tickets sums mass : Prop}
    (ht : tickets) (hs : tickets → sums)
    (hm : sums → mass) : mass :=
  hm (hs ht)

end CollatzConjecture.H2TicketClassCore
