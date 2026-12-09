import Mathlib

/-! Exact dyadic sign comparison for complementary odd-clock windows. -/


namespace CollatzConjecture.SingleWindowSigns

open scoped BigOperators

/-- Complementary dyadic normalizations of two distinct odd cores cannot agree. -/
theorem normalized_products_ne {p q x y : ℕ}
    (hx : Odd x) (hy : Odd y) (hxy : x ≠ y) (hpq : p = 0 ∨ q = 0) :
    2 ^ p * y ≠ 2 ^ q * x := by
  cases p with
  | zero =>
    cases q with
    | zero => simpa using hxy.symm
    | succ q =>
      intro he
      obtain ⟨a, ha⟩ := hy
      have hh : y = 2 * (2 ^ q * x) := by
        calc
          y = 2 ^ (q + 1) * x := by simpa using he
          _ = _ := by rw [pow_succ]; ring
      omega
  | succ p =>
    cases q with
    | zero =>
      intro he
      obtain ⟨a, ha⟩ := hx
      have hh : x = 2 * (2 ^ p * y) := by
        calc
          x = 2 ^ (p + 1) * y := by simpa using he.symm
          _ = _ := by rw [pow_succ]; ring
      omega
    | succ q => rcases hpq with hp | hq <;> omega

theorem normalized_difference_ne_zero {p q x y : ℕ}
    (hx : Odd x) (hy : Odd y) (hxy : x ≠ y) (hpq : p = 0 ∨ q = 0) :
    (2 : ℤ) ^ p * y - 2 ^ q * x ≠ 0 := by
  intro he
  apply normalized_products_ne hx hy hxy hpq
  exact_mod_cast sub_eq_zero.mp he

/-- Equality of the two total normalization exponents balances the products. -/
theorem product_balance {I : Type*} [Fintype I]
    (x : I → ℕ) (p q : I → ℕ) (tau : Equiv.Perm I)
    (hsum : (∑ i, p i) = ∑ i, q i) :
    (∏ i, (2 : ℕ) ^ p i * x (tau i)) =
      ∏ i, (2 : ℕ) ^ q i * x i := by
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Equiv.prod_comp tau x, hsum]

private theorem strict_product {I : Type*} [Fintype I] [Nonempty I]
    (A B : I → ℕ) (hA : ∀ i, 0 < A i) (hB : ∀ i, 0 < B i)
    (hlt : ∀ i, A i < B i) :
    (∏ i, A i) < ∏ i, B i := by
  let Ap : I → ℕ+ := fun i => ⟨A i, hA i⟩
  let Bp : I → ℕ+ := fun i => ⟨B i, hB i⟩
  have hp : (∏ i, Ap i) < ∏ i, Bp i :=
    Finset.prod_lt_prod_of_nonempty Finset.univ_nonempty
      (fun i _ => show Ap i < Bp i from hlt i)
  have hp' : ((∏ i, Ap i : ℕ+) : ℕ) < ((∏ i, Bp i : ℕ+) : ℕ) := hp
  rw [Finset.PNat.coe_prod, Finset.PNat.coe_prod] at hp'
  exact hp'

/-- Distinct positive factors with equal products must be ordered both ways. -/
theorem exists_both_orders_of_prod_eq {I : Type*} [Fintype I] [Nonempty I]
    (A B : I → ℕ) (hA : ∀ i, 0 < A i) (hB : ∀ i, 0 < B i)
    (hne : ∀ i, A i ≠ B i) (hprod : (∏ i, A i) = ∏ i, B i) :
    (∃ i, B i < A i) ∧ ∃ i, A i < B i := by
  constructor
  · by_contra hn
    have hlt (i : I) : A i < B i := by
      have hnot : ¬ B i < A i := fun h => hn ⟨i, h⟩
      have := hne i
      omega
    have hp := strict_product A B hA hB hlt
    omega
  · by_contra hn
    have hlt (i : I) : B i < A i := by
      have hnot : ¬ A i < B i := fun h => hn ⟨i, h⟩
      have := hne i
      omega
    have hp := strict_product B A hB hA hlt
    omega

theorem exists_positive_to_negative {I : Type*} (next : I → I)
    (hreach : ∀ i j, ∃ n : ℕ, next^[n] i = j)
    (Z : I → ℤ) (hne : ∀ i, Z i ≠ 0)
    (hpos : ∃ i, 0 < Z i) (hneg : ∃ i, Z i < 0) :
    ∃ i, 0 < Z i ∧ Z (next i) < 0 := by
  classical
  obtain ⟨i, hi⟩ := hpos
  obtain ⟨j, hj⟩ := hneg
  have hex : ∃ n : ℕ, Z (next^[n] i) < 0 := by
    obtain ⟨n, hn⟩ := hreach i j
    exact ⟨n, by simpa [hn] using hj⟩
  have hn := Nat.find_spec hex
  have hnpos : 0 < Nat.find hex := by
    by_contra hnot
    have hz : Nat.find hex = 0 := by omega
    simp only [hz, Function.iterate_zero_apply] at hn
    omega
  let t := Nat.find hex - 1
  have ht : t < Nat.find hex := by dsimp [t]; omega
  have hnot := Nat.find_min hex ht
  have hp : 0 < Z (next^[t] i) := by
    have hh := hne (next^[t] i)
    omega
  refine ⟨next^[t] i, hp, ?_⟩
  have hs : t + 1 = Nat.find hex := by dsimp [t]; omega
  rw [← Function.iterate_succ_apply' next t i]
  simpa only [Nat.succ_eq_add_one, hs] using hn

/-- A nonvanishing transitive cyclic sequence taking both signs crosses in both directions. -/
theorem exists_both_sign_changes {I : Type*} (next : I → I)
    (hreach : ∀ i j, ∃ n : ℕ, next^[n] i = j)
    (Z : I → ℤ) (hne : ∀ i, Z i ≠ 0)
    (hpos : ∃ i, 0 < Z i) (hneg : ∃ i, Z i < 0) :
    (∃ i, 0 < Z i ∧ Z (next i) < 0) ∧
      ∃ j, Z j < 0 ∧ 0 < Z (next j) := by
  refine ⟨exists_positive_to_negative next hreach Z hne hpos hneg, ?_⟩
  have hne' (i : I) : -Z i ≠ 0 := neg_ne_zero.mpr (hne i)
  have hp' : ∃ i, 0 < -Z i := by
    obtain ⟨i, hi⟩ := hneg
    exact ⟨i, by omega⟩
  have hn' : ∃ i, -Z i < 0 := by
    obtain ⟨i, hi⟩ := hpos
    exact ⟨i, by omega⟩
  obtain ⟨j, hj, ht⟩ :=
    exists_positive_to_negative next hreach (fun i => -Z i) hne' hp' hn'
  exact ⟨j, by omega, by omega⟩

/-- At a negative-to-positive transition, positive forcing exceeds the exact dyadic threshold. -/
theorem negative_to_positive {p q e : ℕ} {Z W : ℤ}
    (he : 0 < e) (hpq : p = 0 ∨ q = 0)
    (hrec : (2 : ℤ) ^ e * W = 3 * Z + 2 ^ p - 2 ^ q)
    (hZ : Z < 0) (hW : 0 < W) :
    q = 0 ∧ 3 ≤ p ∧ e < p ∧ (2 : ℤ) ^ e ≤ 2 ^ p - 4 := by
  have hE : (2 : ℤ) ≤ 2 ^ e := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2)
      (show 1 ≤ e by omega))
  have hW1 : (1 : ℤ) ≤ W := by omega
  have hmul : (2 : ℤ) ^ e ≤ 2 ^ e * W := by
    simpa using mul_le_mul_of_nonneg_left hW1 (by positivity : (0 : ℤ) ≤ 2 ^ e)
  have hforcing : (2 : ℤ) ^ e + 3 ≤ 2 ^ p - 2 ^ q := by omega
  have hpne : p ≠ 0 := by
    intro hp
    have hqpow : (1 : ℤ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
    rw [hp, pow_zero] at hforcing
    omega
  have hq : q = 0 := hpq.resolve_left hpne
  have hbound : (2 : ℤ) ^ e ≤ 2 ^ p - 4 := by
    rw [hq, pow_zero] at hforcing
    omega
  have hp3 : 3 ≤ p := by
    by_contra hnot
    have hpow : (2 : ℤ) ^ p ≤ 2 ^ 2 :=
      pow_le_pow_right₀ (by norm_num) (show p ≤ 2 by omega)
    norm_num at hpow
    omega
  have hep : e < p := by
    by_contra hnot
    have hpow : (2 : ℤ) ^ p ≤ 2 ^ e :=
      pow_le_pow_right₀ (by norm_num) (show p ≤ e by omega)
    omega
  exact ⟨hq, hp3, hep, hbound⟩

theorem positive_to_negative {p q e : ℕ} {Z W : ℤ}
    (he : 0 < e) (hpq : p = 0 ∨ q = 0)
    (hrec : (2 : ℤ) ^ e * W = 3 * Z + 2 ^ p - 2 ^ q)
    (hZ : 0 < Z) (hW : W < 0) :
    p = 0 ∧ 3 ≤ q ∧ e < q ∧ (2 : ℤ) ^ e ≤ 2 ^ q - 4 := by
  have hr : (2 : ℤ) ^ e * (-W) = 3 * (-Z) + 2 ^ q - 2 ^ p := by
    linear_combination -hrec
  exact negative_to_positive he hpq.symm hr (by omega) (by omega)

#print axioms normalized_difference_ne_zero
#print axioms product_balance
#print axioms exists_both_orders_of_prod_eq
#print axioms exists_both_sign_changes
#print axioms negative_to_positive
#print axioms positive_to_negative

end CollatzConjecture.SingleWindowSigns



namespace CollatzConjecture.SingleWindowSigns

/-- A positive dyadic clock normalizes two consecutive window comparisons. -/
theorem normalized_exponent
    {a b p r p' r' : ℕ}
    (ha : 0 < a) (hb : 0 < b)
    (hterminal : p' = 0 ∨ r' = 0)
    (hbalance : a + r + p' = b + p + r') :
    ∃ e : ℕ, 0 < e ∧ e + p' = b + p ∧ e + r' = a + r := by
  rcases hterminal with hp' | hr'
  · refine ⟨b + p, ?_, ?_, ?_⟩ <;> omega
  · refine ⟨a + r, ?_, ?_, ?_⟩ <;> omega

/-- The normalized comparison recurrence is derived from the two actual edges.
No positivity or parity of the state variables is needed for this identity. -/
theorem normalized_recurrence
    {a b p r p' r' : ℕ} {x x1 y y1 : ℤ}
    (ha : 0 < a) (hb : 0 < b)
    (hterminal : p' = 0 ∨ r' = 0)
    (hbalance : a + r + p' = b + p + r')
    (hx : (2 : ℤ) ^ a * x1 = 3 * x + 1)
    (hy : (2 : ℤ) ^ b * y1 = 3 * y + 1) :
    ∃ e : ℕ, 0 < e ∧
      (2 : ℤ) ^ e * ((2 : ℤ) ^ p' * y1 - (2 : ℤ) ^ r' * x1) =
        3 * ((2 : ℤ) ^ p * y - (2 : ℤ) ^ r * x) +
          ((2 : ℤ) ^ p - (2 : ℤ) ^ r) := by
  obtain ⟨e, he, hep, her⟩ := normalized_exponent ha hb hterminal hbalance
  refine ⟨e, he, ?_⟩
  have hEP : (2 : ℤ) ^ e * (2 : ℤ) ^ p' =
      (2 : ℤ) ^ p * (2 : ℤ) ^ b := by
    calc
      (2 : ℤ) ^ e * (2 : ℤ) ^ p' = (2 : ℤ) ^ (e + p') := by rw [pow_add]
      _ = (2 : ℤ) ^ (b + p) := by rw [hep]
      _ = (2 : ℤ) ^ p * (2 : ℤ) ^ b := by rw [pow_add]; ring
  have hER : (2 : ℤ) ^ e * (2 : ℤ) ^ r' =
      (2 : ℤ) ^ r * (2 : ℤ) ^ a := by
    calc
      (2 : ℤ) ^ e * (2 : ℤ) ^ r' = (2 : ℤ) ^ (e + r') := by rw [pow_add]
      _ = (2 : ℤ) ^ (a + r) := by rw [her]
      _ = (2 : ℤ) ^ r * (2 : ℤ) ^ a := by rw [pow_add]; ring
  calc
    (2 : ℤ) ^ e * ((2 : ℤ) ^ p' * y1 - (2 : ℤ) ^ r' * x1) =
        ((2 : ℤ) ^ e * (2 : ℤ) ^ p') * y1 -
          ((2 : ℤ) ^ e * (2 : ℤ) ^ r') * x1 := by ring
    _ = (2 : ℤ) ^ p * ((2 : ℤ) ^ b * y1) -
          (2 : ℤ) ^ r * ((2 : ℤ) ^ a * x1) := by rw [hEP, hER]; ring
    _ = (2 : ℤ) ^ p * (3 * y + 1) - (2 : ℤ) ^ r * (3 * x + 1) := by rw [hy, hx]
    _ = 3 * ((2 : ℤ) ^ p * y - (2 : ℤ) ^ r * x) +
          ((2 : ℤ) ^ p - (2 : ℤ) ^ r) := by ring

/-- Instantiation with the positive and negative parts of actual window costs. -/
theorem normalized_recurrence_of_window
    {a b S T q : ℕ} {x x1 y y1 : ℤ}
    (ha : 0 < a) (hb : 0 < b)
    (hslide : T + a = S + b)
    (hx : (2 : ℤ) ^ a * x1 = 3 * x + 1)
    (hy : (2 : ℤ) ^ b * y1 = 3 * y + 1) :
    ∃ e : ℕ, 0 < e ∧
      (2 : ℤ) ^ e *
          ((2 : ℤ) ^ (T - q) * y1 - (2 : ℤ) ^ (q - T) * x1) =
        3 * ((2 : ℤ) ^ (S - q) * y - (2 : ℤ) ^ (q - S) * x) +
          ((2 : ℤ) ^ (S - q) - (2 : ℤ) ^ (q - S)) := by
  apply normalized_recurrence ha hb
  · omega
  · omega
  · exact hx
  · exact hy

#print axioms normalized_exponent
#print axioms normalized_recurrence
#print axioms normalized_recurrence_of_window

end CollatzConjecture.SingleWindowSigns


namespace CollatzConjecture.SingleWindowSigns
open scoped BigOperators

theorem complementary_sums {I : Type*} [Fintype I]
    (S : I → ℕ) (q : ℕ) (hs : (∑ i, S i) = Fintype.card I * q) :
    (∑ i : I, (S i - q)) = (∑ i : I, (q - S i)) := by
  classical
  have h : (∑ i : I, S i) + (∑ i : I, (q - S i)) =
      (∑ _i : I, q) + (∑ i : I, (S i - q)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    omega
  have hc : (∑ _i : I, q) = Fintype.card I * q := by simp
  rw [hc, hs] at h
  omega

theorem gcd_window_parameters (k s : ℕ) (hk : 0 < k) (hg : 1 < Nat.gcd k s) :
    0 < k / Nat.gcd k s ∧ k / Nat.gcd k s < k ∧
      k * (s / Nat.gcd k s) = (k / Nat.gcd k s) * s := by
  have hkg : k / Nat.gcd k s * Nat.gcd k s = k :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left k s)
  have hsg : s / Nat.gcd k s * Nat.gcd k s = s :=
    Nat.div_mul_cancel (Nat.gcd_dvd_right k s)
  have hh : 0 < k / Nat.gcd k s := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, zero_mul] at hkg
    omega
  refine ⟨hh, ?_, ?_⟩
  · nlinarith
  · calc
      k * (s / Nat.gcd k s) =
          (k / Nat.gcd k s * Nat.gcd k s) * (s / Nat.gcd k s) := by rw [hkg]
      _ = (k / Nat.gcd k s) * (s / Nat.gcd k s * Nat.gcd k s) := by ring
      _ = (k / Nat.gcd k s) * s := by rw [hsg]

#print axioms complementary_sums
#print axioms gcd_window_parameters
end CollatzConjecture.SingleWindowSigns
