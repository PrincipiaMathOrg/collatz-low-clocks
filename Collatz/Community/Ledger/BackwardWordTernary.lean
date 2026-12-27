import Mathlib

/-!
# Backward-word classes, ternary excess, in-family congruence, 4-to-3 rigidity

Formalizes the thinking-h statements of n-ef8d98fe73 (S-cover upper-arm pricing) and
the a172 dyadic half-match note.
-/

namespace BackwardWordTernary

/-- Backward realizability of a parity word, read from the last step backwards over `ℤ`:
an even step (`false`) has preimage `2y`, an odd step (`true`) of `T n = (3n+1)/2` has
preimage `(2y-1)/3`, which must be integral. -/
def Realizable : List Bool → ℤ → Prop
  | [], _ => True
  | false :: w, y => Realizable w (2 * y)
  | true :: w, y => (3 : ℤ) ∣ 2 * y - 1 ∧ Realizable w ((2 * y - 1) / 3)

/-- Halving modulo an odd modulus `M = 2u - 1`. -/
theorem dvd_halve {M u c y : ℤ} (hu : 2 * u = M + 1) :
    M ∣ c - 2 * y ↔ M ∣ u * c - y := by
  constructor
  · intro h
    have e : u * c - y = u * (c - 2 * y) + M * y := by linear_combination y * hu
    rw [e]; exact (h.mul_left u).add (dvd_mul_right M y)
  · intro h
    have e : c - 2 * y = 2 * (u * c - y) - M * c := by linear_combination (-c) * hu
    rw [e]; exact (h.mul_left 2).sub (dvd_mul_right M c)

theorem exists_half (a : ℕ) : ∃ u : ℤ, 2 * u = 3 ^ a + 1 := by
  obtain ⟨k, hk⟩ := (Odd.pow (by decide : Odd (3 : ℤ)) : Odd ((3 : ℤ) ^ a))
  exact ⟨k + 1, by rw [hk]; ring⟩

/-- (a) The backward-realizable values of a word with `a` odd steps form exactly one
residue class modulo `3 ^ a`. -/
theorem realizable_class (w : List Bool) :
    ∃ r : ℤ, ∀ y : ℤ, Realizable w y ↔ y ≡ r [ZMOD 3 ^ w.count true] := by
  induction w with
  | nil => exact ⟨0, fun y => by simp [Realizable, Int.ModEq]⟩
  | cons b w ih =>
    obtain ⟨r, hr⟩ := ih
    cases b with
    | false =>
      obtain ⟨u, hu⟩ := exists_half (w.count true)
      refine ⟨u * r, fun y => ?_⟩
      simp only [Realizable, List.count_cons, hr, Int.modEq_iff_dvd]
      simpa using dvd_halve (c := r) (y := y) hu
    | true =>
      obtain ⟨u, hu⟩ := exists_half (w.count true + 1)
      refine ⟨u * (3 * r + 1), fun y => ?_⟩
      simp only [Realizable, List.count_cons, hr, Int.modEq_iff_dvd]
      simp only [beq_self_eq_true, ite_true]
      rw [← dvd_halve hu, pow_succ]
      constructor
      · rintro ⟨⟨q, hq⟩, hm⟩
        rw [hq, Int.mul_ediv_cancel_left q (by norm_num)] at hm
        have e : 3 * r + 1 - 2 * y = 3 * (r - q) := by linear_combination -hq
        rw [e, mul_comm]; exact mul_dvd_mul_left 3 hm
      · intro h
        have h3 : (3 : ℤ) ∣ 2 * y - 1 := by
          have e : 2 * y - 1 = 3 * r - (3 * r + 1 - 2 * y) := by ring
          rw [e]; exact (dvd_mul_right 3 r).sub ((dvd_mul_left 3 _).trans h)
        refine ⟨h3, ?_⟩
        obtain ⟨q, hq⟩ := h3
        rw [hq, Int.mul_ediv_cancel_left q (by norm_num)]
        have e : 3 * r + 1 - 2 * y = 3 * (r - q) := by linear_combination -hq
        rw [e, mul_comm] at h
        exact (mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0)).1 h

/-- (a), normalized: the class has a unique representative `0 ≤ r < 3 ^ a`. -/
theorem realizable_class_emod (w : List Bool) :
    ∃ r : ℤ, 0 ≤ r ∧ r < 3 ^ w.count true ∧
      ∀ y : ℤ, Realizable w y ↔ y % 3 ^ w.count true = r := by
  obtain ⟨r, hr⟩ := realizable_class w
  have hpos : (0 : ℤ) < 3 ^ w.count true := by positivity
  refine ⟨r % 3 ^ w.count true, Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos,
    fun y => ?_⟩
  rw [hr]; rfl

/-- (b) Ternary excess invariant: if `2^q 3^E ≤ 2^h 3^G` then the excess
`β' = β + G - E` satisfies `β' - q/log₂3 ≥ β - h/log₂3`. -/
theorem ternary_excess (β : ℝ) (q h E G : ℕ)
    (hp : 2 ^ q * 3 ^ E ≤ 2 ^ h * 3 ^ G) :
    β - h / Real.logb 2 3 ≤ (β + G - E) - q / Real.logb 2 3 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hR : ((2 : ℝ) ^ q * 3 ^ E) ≤ 2 ^ h * 3 ^ G := by exact_mod_cast hp
  have hL := Real.log_le_log (by positivity) hR
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hL
  have key : (q : ℝ) / Real.logb 2 3 - h / Real.logb 2 3 ≤ G - E := by
    rw [Real.logb, ← sub_div, div_div_eq_mul_div, div_le_iff₀ hl3]
    nlinarith
  linarith

/-- (c) In-family congruence: with `B = 10 + 144k`, the word value
`(3^a (9B-1) + C)/2^q` can equal `10 + 144j` iff `144 ∣ 10·2^q - 89·3^a - C`. -/
theorem in_family_iff (a q : ℕ) (C : ℤ) :
    (∃ k j : ℤ, 3 ^ a * (9 * (10 + 144 * k) - 1) + C = 2 ^ q * (10 + 144 * j)) ↔
      (144 : ℤ) ∣ 10 * 2 ^ q - 89 * 3 ^ a - C := by
  constructor
  · rintro ⟨k, j, h⟩
    exact ⟨9 * 3 ^ a * k - 2 ^ q * j, by linear_combination -h⟩
  · rintro ⟨e, he⟩
    have hc : IsCoprime ((3 : ℤ) ^ (a + 2)) (2 ^ q) :=
      (Int.isCoprime_iff_gcd_eq_one.2 (by decide)).pow
    obtain ⟨u, v, huv⟩ := hc
    rw [pow_add] at huv
    exact ⟨u * e, -v * e, by linear_combination (-1 : ℤ) * he + 144 * e * huv⟩

/-- (c) uniqueness: solutions `k` are unique modulo `2^q`. -/
theorem in_family_unique (a q : ℕ) (C k₁ j₁ k₂ j₂ : ℤ)
    (h₁ : 3 ^ a * (9 * (10 + 144 * k₁) - 1) + C = 2 ^ q * (10 + 144 * j₁))
    (h₂ : 3 ^ a * (9 * (10 + 144 * k₂) - 1) + C = 2 ^ q * (10 + 144 * j₂)) :
    k₁ ≡ k₂ [ZMOD 2 ^ q] := by
  have hc : IsCoprime ((2 : ℤ) ^ q) (3 ^ (a + 2)) :=
    (Int.isCoprime_iff_gcd_eq_one.2 (by decide)).pow
  rw [Int.modEq_iff_dvd]
  refine hc.dvd_of_dvd_mul_right ⟨j₂ - j₁, ?_⟩
  rw [pow_add]
  have e : (144 : ℤ) * ((k₂ - k₁) * (3 ^ a * 3 ^ 2)) = 144 * (2 ^ q * (j₂ - j₁)) := by
    linear_combination h₂ - h₁
  exact mul_left_cancel₀ (by norm_num) e

theorem two_three_eq {x y u v : ℕ} (h : 2 ^ x * 3 ^ y = 2 ^ u * 3 ^ v) : x = u ∧ y = v := by
  have f22 : (2 : ℕ).factorization 2 = 1 := Nat.prime_two.factorization_self
  have f33 : (3 : ℕ).factorization 3 = 1 := Nat.prime_three.factorization_self
  have f32 : (3 : ℕ).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  have f23 : (2 : ℕ).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  have h2 := congrArg (fun n => n.factorization 2) h
  have h3 := congrArg (fun n => n.factorization 3) h
  have n2 : ∀ k : ℕ, (2 : ℕ) ^ k ≠ 0 := fun k => pow_ne_zero k (by norm_num)
  have n3 : ∀ k : ℕ, (3 : ℕ) ^ k ≠ 0 := fun k => pow_ne_zero k (by norm_num)
  simp only [Nat.factorization_mul (n2 _) (n3 _), Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, f22, f33, f32, f23] at h2 h3
  omega

/-- (d) 4-to-3 coefficient rigidity. -/
theorem four_three_rigid {a a' i i' : ℕ} (h : 4 * 3 ^ a * 2 ^ i' = 3 * 3 ^ a' * 2 ^ i) :
    2 ≤ i ∧ 1 ≤ a ∧ i' = i - 2 ∧ a' = a - 1 := by
  have h' : 2 ^ (i' + 2) * 3 ^ a = 2 ^ i * 3 ^ (a' + 1) := by
    rw [pow_add, pow_succ 3 a']
    calc 2 ^ i' * 2 ^ 2 * 3 ^ a = 4 * 3 ^ a * 2 ^ i' := by ring
      _ = 3 * 3 ^ a' * 2 ^ i := h
      _ = 2 ^ i * (3 ^ a' * 3) := by ring
  obtain ⟨h1, h2⟩ := two_three_eq h'
  omega

end BackwardWordTernary
