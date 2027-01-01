import Collatz.Community.Ledger.RayLabelDescent

/-!
# Upper-orbit embeddings: the clock and the in-S height gap

Part lean-7239353fbebf, formalizing two parametric pieces of kelvinleung's note n-99b5def822.
`T = RayLabelDescent.shortcut` (`T n = (3n+1)/2` for odd `n`, `n/2` for even `n`).

* `clock` : if `2^e n + 1 = 3^(h+2) w` and `2^h w = 17 + 243 k`, then with
  `B = 10 + 144 k`, `U = 9B - 1 = 89 + 1296 k`, we have `T^[h+4+e] U = n`
  (three steps to `6f-1`, `h+1` odd steps to `2^e n`, `e` halvings).
* `two_pow_order` : `3^(K+1) ∣ 2^d - 1` with `d > 0` forces `2*3^K ∣ d`.
* `exponent_gap` : if `3 ∤ n` and `3^(H+2)` divides both `2^e₁ n + 1` and `2^e₂ n + 1` with
  `e₂ < e₁`, then `2*3^(H+1) ≤ e₁ - e₂`.
* `height_gap` : two embeddings of one target `n` at heights `h₁ < h₂` with exact valuation
  `ν₃(2^e₁ n + 1) = h₁ + 2`, `3^(h₂+2) ∣ 2^e₂ n + 1`, and the in-S exponent bounds
  `e_i < 6 h_i + 64`, force `2*3^(h₁+1) < 6 h₂ + 64`.

Not in this file: the exclusion `e ≥ 6h+64 → ¬ TriplingMersenneSupport.S B`, which needs
the 18,822-row request registry screen (left to an explicit-hypothesis follow-up), and the
three source paths of lengths `3h+12, 3h+9, 5h+9`.
-/

namespace CollatzConjecture.UpperOrbitEmbeddingClock
open RayLabelDescent

theorem shortcut_odd {n : ℕ} (h : n % 2 = 1) : shortcut n = (3*n+1)/2 := if_pos h

theorem shortcut_even {n : ℕ} (h : n % 2 = 0) : shortcut n = n/2 := if_neg (by omega)

theorem U_eq (k : ℕ) : 9*(10+144*k) - 1 = 89 + 1296*k := by omega

/-- The first three shortcuts from `U = 89 + 1296k` reach `6f - 1 = 101 + 1458k`. -/
theorem three_steps (k : ℕ) : shortcut^[3] (89 + 1296*k) = 101 + 1458*k := by
  show shortcut (shortcut (shortcut (89 + 1296*k))) = _
  have s1 : shortcut (89 + 1296*k) = 134 + 1944*k := by
    rw [shortcut_odd (by omega)]; omega
  have s2 : shortcut (134 + 1944*k) = 67 + 972*k := by
    rw [shortcut_even (by omega)]; omega
  have s3 : shortcut (67 + 972*k) = 101 + 1458*k := by
    rw [shortcut_odd (by omega)]; omega
  rw [s1, s2, s3]

/-- `a` odd steps from `3^c 2^a w - 1`. -/
theorem odd_run (w : ℕ) (hw : 0 < w) :
    ∀ a c : ℕ, shortcut^[a] (3^c * 2^a * w - 1) = 3^(c+a) * w - 1 := by
  intro a
  induction a with
  | zero => intro c; simp
  | succ a ih =>
    intro c
    rw [Function.iterate_succ_apply]
    have step : shortcut (3^c * 2^(a+1) * w - 1) = 3^(c+1) * 2^a * w - 1 := by
      have e1 : 3^c * 2^(a+1) * w = 2 * (3^c * 2^a * w) := by ring
      have e2 : 3^(c+1) * 2^a * w = 3 * (3^c * 2^a * w) := by ring
      have pos : 0 < 3^c * 2^a * w := by positivity
      rw [e1, e2]
      generalize 3^c * 2^a * w = M at pos ⊢
      rw [shortcut_odd (by omega)]
      omega
    rw [step, ih (c+1), show c + 1 + a = c + (a+1) by omega]

/-- `e` halvings. -/
theorem halving (n : ℕ) : ∀ e : ℕ, shortcut^[e] (2^e * n) = n := by
  intro e
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Function.iterate_succ_apply]
    have h1 : shortcut (2^(e+1) * n) = 2^e * n := by
      have e1 : 2^(e+1) * n = 2 * (2^e * n) := by ring
      rw [e1]
      generalize 2^e * n = M
      rw [shortcut_even (by omega)]
      omega
    rw [h1, ih]

/-- The clock `h + 4 + e` from `U = 9B - 1` to `n`. -/
theorem clock (h e n k w : ℕ) (hq : 2^e * n + 1 = 3^(h+2) * w)
    (hf : 2^h * w = 17 + 243*k) : shortcut^[h+4+e] (89 + 1296*k) = n := by
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · rw [h0, Nat.mul_zero] at hf; omega
    · exact h0
  have h3 : shortcut^[3] (89 + 1296*k) = 3^1 * 2^(h+1) * w - 1 := by
    rw [three_steps]
    have e1 : 3^1 * 2^(h+1) * w = 6 * (2^h * w) := by ring
    rw [e1, hf]
    omega
  have h4 : shortcut^[h+1] (3^1 * 2^(h+1) * w - 1) = 2^e * n := by
    rw [odd_run w hw, show 1 + (h+1) = h+2 by omega]
    generalize 3^(h+2) * w = Q at hq ⊢
    generalize 2^e * n = R at hq ⊢
    omega
  rw [show h + 4 + e = e + ((h+1) + 3) by omega, Function.iterate_add_apply,
    Function.iterate_add_apply, h3, h4, halving]

/-- The multiplicative order of 2 modulo `3^(K+1)` divides every exponent `d > 0`
with `3^(K+1) ∣ 2^d - 1`: `2*3^K ∣ d`. -/
theorem two_pow_order (K d : ℕ) (hd : 0 < d) (h : 3^(K+1) ∣ 2^d - 1) : 2 * 3^K ∣ d := by
  have h3 : 3 ∣ 2^d - 1 := (dvd_pow_self 3 (by omega : K+1 ≠ 0)).trans h
  obtain ⟨j, hj⟩ : ∃ j, d = 2*j := by
    rcases Nat.even_or_odd' d with ⟨j, hj | hj⟩
    · exact ⟨j, hj⟩
    · exfalso
      rw [hj, pow_succ, pow_mul] at h3
      have hm : (2^2)^j % 3 = 1 := by
        rw [Nat.pow_mod]
        norm_num
      generalize (2^2)^j = X at hm h3
      omega
  have hj0 : j ≠ 0 := by omega
  have h' : 3^(K+1) ∣ 4^j - 1 := by
    rw [hj, pow_mul] at h
    simpa using h
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have key : multiplicity 3 (4^j - 1^j) = multiplicity 3 (4 - 1) + multiplicity 3 j := by
    apply Nat.multiplicity_pow_sub_pow <;> first | exact hj0 | decide | norm_num
  rw [one_pow, show (4:ℕ) - 1 = 3 by norm_num] at key
  have m1 : 1 ≤ multiplicity 3 3 :=
    (multiplicity_dvd_iff_le (by norm_num)).mp (by decide)
  have m2 : ¬ 2 ≤ multiplicity 3 3 := fun hm =>
    absurd ((multiplicity_dvd_iff_le (by norm_num)).mpr hm) (by decide)
  have hge : 4^1 ≤ 4^j := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hne : 4^j - 1 ≠ 0 := by
    have : (4:ℕ)^1 = 4 := by norm_num
    omega
  have hle : K + 1 ≤ multiplicity 3 (4^j - 1) := (multiplicity_dvd_iff_le hne).mp h'
  have hK : 3^K ∣ j := (multiplicity_dvd_iff_le hj0).mpr (by omega)
  rw [hj]
  exact Nat.mul_dvd_mul_left 2 hK

/-- Two exponents with the same `3^(H+2)` divisibility of `2^e n + 1` differ by at least
`2*3^(H+1)`. -/
theorem exponent_gap (H e₁ e₂ n : ℕ) (hn : ¬ 3 ∣ n) (lt : e₂ < e₁)
    (d₁ : 3^(H+2) ∣ 2^e₁ * n + 1) (d₂ : 3^(H+2) ∣ 2^e₂ * n + 1) :
    2 * 3^(H+1) ≤ e₁ - e₂ := by
  obtain ⟨d, rfl⟩ : ∃ d, e₁ = e₂ + d := ⟨e₁ - e₂, by omega⟩
  have hd : 0 < d := by omega
  have eq : 2^(e₂+d) * n + 1 = (2^e₂ * n + 1) + 2^e₂ * n * (2^d - 1) := by
    rw [pow_add, Nat.mul_sub_one]
    have e3 : 2^e₂ * 2^d * n = 2^e₂ * n * 2^d := by ring
    have e4 : 2^e₂ * n ≤ 2^e₂ * n * 2^d := Nat.le_mul_of_pos_right _ (by positivity)
    rw [e3]
    generalize 2^e₂ * n * 2^d = X at e4 ⊢
    generalize 2^e₂ * n = A at e4 ⊢
    omega
  have hsub : 3^(H+2) ∣ 2^e₂ * n * (2^d - 1) := (Nat.dvd_add_right d₂).mp (eq ▸ d₁)
  have cop : Nat.Coprime (3^(H+2)) (2^e₂ * n) :=
    Nat.Coprime.pow_left _ (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by decide))
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hn))
  have hdv : 3^(H+1+1) ∣ 2^d - 1 := by
    rw [show H + 1 + 1 = H + 2 by omega]
    exact cop.dvd_of_dvd_mul_left hsub
  have := Nat.le_of_dvd hd (two_pow_order (H+1) d hd hdv)
  rw [Nat.add_sub_cancel_left]
  exact this

/-- In-S heights of one target are widely separated: exact valuation `h₁+2` at the lower
height, divisibility `3^(h₂+2)` at the higher one, and the in-S exponent bounds
`e_i < 6 h_i + 64` give `2*3^(h₁+1) < 6 h₂ + 64`. -/
theorem height_gap (n h₁ h₂ e₁ e₂ : ℕ) (hn : ¬ 3 ∣ n) (hh : h₁ < h₂)
    (v₁ : 3^(h₁+2) ∣ 2^e₁ * n + 1) (nv₁ : ¬ 3^(h₁+3) ∣ 2^e₁ * n + 1)
    (v₂ : 3^(h₂+2) ∣ 2^e₂ * n + 1) (s₁ : e₁ < 6*h₁ + 64) (s₂ : e₂ < 6*h₂ + 64) :
    2 * 3^(h₁+1) < 6*h₂ + 64 := by
  have v₂' : 3^(h₁+2) ∣ 2^e₂ * n + 1 := (pow_dvd_pow 3 (by omega)).trans v₂
  have v₂'' : 3^(h₁+3) ∣ 2^e₂ * n + 1 := (pow_dvd_pow 3 (by omega)).trans v₂
  have ne : e₁ ≠ e₂ := by
    rintro rfl
    exact nv₁ v₂''
  rcases Nat.lt_or_gt_of_ne ne with lt | lt
  · have := exponent_gap h₁ e₂ e₁ n hn lt v₂' v₁
    omega
  · have := exponent_gap h₁ e₁ e₂ n hn lt v₁ v₂'
    omega

#print axioms clock
#print axioms two_pow_order
#print axioms exponent_gap
#print axioms height_gap

end CollatzConjecture.UpperOrbitEmbeddingClock
