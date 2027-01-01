import Mathlib

/-! # The order of `3` modulo `2^n`

Leaf of the upper-arm equidistribution proof (n-da854fcc76, §1.2 "k-collapse"),
on the way to the 1/1000 share of `StepOn Residual4` and `noDivergentOrbit`.

* `orderOf_three_two_pow`: for `n ≥ 3`, `orderOf (3 : ZMod (2^n)) = 2^(n-2)`.
* `three_pow_eq_three_pow_iff`: `3^k = 3^j` in `ZMod (2^n)` iff `k ≡ j [MOD 2^(n-2)]`
  (so `{k : 3^k ≡ c (mod 2^n)}` is one residue class mod `2^(n-2)` or empty).
* `three_pow_mod_eight`: `3^k ≡ 1` or `3` in `ZMod 8`.
* `existsUnique_three_pow_pm` / `existsUnique_three_pow_pm_int`: for `n ≥ 3` and odd `s`,
  there is exactly one `k < 2^(n-2)` with `3^k ≡ s` or `3^k ≡ -s (mod 2^n)`;
  in particular `{±3^k mod 2^n}` covers all odd residues.

Source: Mathlib `ZMod.orderOf_one_add_mul_prime_pow` (with `9 = 1 + 2^3`). -/

namespace CollatzConjecture.ThreeOrderTwoPow

/-- `9` has order `2^m` modulo `2^(m+3)`. -/
theorem orderOf_nine (m : ℕ) : orderOf (9 : ZMod (2 ^ (m + 3))) = 2 ^ m := by
  have h := ZMod.orderOf_one_add_mul_prime_pow Nat.prime_two 3 (by norm_num) 1 (by norm_num) m
  convert h using 2
  norm_num

/-- `3` has order `2^(m+1)` modulo `2^(m+3)`. -/
theorem orderOf_three (m : ℕ) : orderOf (3 : ZMod (2 ^ (m + 3))) = 2 ^ (m + 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply orderOf_eq_prime_pow
  · cases m with
    | zero => decide
    | succ k =>
      rw [show 2 ^ (k + 1) = 2 * 2 ^ k by ring, pow_mul]
      norm_num
      intro h
      have hd := orderOf_dvd_of_pow_eq_one h
      rw [orderOf_nine] at hd
      have := Nat.le_of_dvd (by positivity) hd
      rw [pow_succ] at this
      have : 0 < 2 ^ k := by positivity
      omega
  · rw [show 2 ^ (m + 1) = 2 * 2 ^ m by ring, pow_mul]
    norm_num
    rw [← orderOf_nine m]
    exact pow_orderOf_eq_one _

/-- For `n ≥ 3`, `3` has order `2^(n-2)` modulo `2^n`. -/
theorem orderOf_three_two_pow (n : ℕ) (hn : 3 ≤ n) :
    orderOf (3 : ZMod (2 ^ n)) = 2 ^ (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [orderOf_three]
  congr 1

/-- `3^k = 3^j` modulo `2^n` iff `k ≡ j` modulo `2^(n-2)` (`n ≥ 3`). -/
theorem three_pow_eq_three_pow_iff (n : ℕ) (hn : 3 ≤ n) (k j : ℕ) :
    (3 : ZMod (2 ^ n)) ^ k = 3 ^ j ↔ k ≡ j [MOD 2 ^ (n - 2)] := by
  have ho := orderOf_three_two_pow n hn
  have hfin : IsOfFinOrder (3 : ZMod (2 ^ n)) := orderOf_pos_iff.mp (by rw [ho]; positivity)
  rw [hfin.pow_eq_pow_iff_modEq, ho]

theorem three_pow_mod_eight (k : ℕ) : (3 : ZMod 8) ^ k = 1 ∨ (3 : ZMod 8) ^ k = 3 := by
  induction k with
  | zero => left; rfl
  | succ k ih =>
    rw [pow_succ]
    rcases ih with h | h <;> rw [h] <;> decide

/-- `3` as a unit of `ZMod (2^n)`. -/
def unitThree (n : ℕ) : (ZMod (2 ^ n))ˣ :=
  ZMod.unitOfCoprime 3 (Nat.Coprime.pow_right n (by norm_num))

theorem coe_unitThree (n : ℕ) : ((unitThree n : (ZMod (2 ^ n))ˣ) : ZMod (2 ^ n)) = 3 := by
  simp [unitThree]

/-- The signed powers `±3^k`, `k < 2^(n-2)`, as units. -/
def signedPow (n : ℕ) (p : Bool × Fin (2 ^ (n - 2))) : (ZMod (2 ^ n))ˣ :=
  (if p.1 then -1 else 1) * unitThree n ^ (p.2 : ℕ)

theorem signedPow_injective (n : ℕ) (hn : 3 ≤ n) : Function.Injective (signedPow n) := by
  have h8 : 8 ∣ 2 ^ n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    exact ⟨2 ^ m, by ring⟩
  let φ := ZMod.castHom h8 (ZMod 8)
  have hφ3 : φ 3 = 3 := map_ofNat φ 3
  have ho : orderOf (unitThree n) = 2 ^ (n - 2) := by
    rw [← orderOf_units, coe_unitThree, orderOf_three_two_pow n hn]
  rintro ⟨e, k⟩ ⟨e', k'⟩ h
  have hv := congrArg (fun u : (ZMod (2 ^ n))ˣ => φ (u : ZMod (2 ^ n))) h
  simp only [signedPow, Units.val_mul, Units.val_pow_eq_pow_val, coe_unitThree] at hv
  have hee : e = e' := by
    have c1 := three_pow_mod_eight (k : ℕ)
    have c2 := three_pow_mod_eight (k' : ℕ)
    cases e <;> cases e' <;> simp at hv ⊢ <;> rw [hφ3] at hv <;>
      rcases c1 with h1 | h1 <;> rcases c2 with h2 | h2 <;>
      rw [h1, h2] at hv <;> revert hv <;> decide
  subst hee
  have hk : unitThree n ^ (k : ℕ) = unitThree n ^ (k' : ℕ) := by
    have := h
    simp only [signedPow] at this
    exact mul_left_cancel this
  have := pow_injOn_Iio_orderOf (x := unitThree n) (by rw [ho]; exact k.2) (by rw [ho]; exact k'.2) hk
  simp only [Prod.mk.injEq, true_and]
  exact Fin.ext this

theorem signedPow_bijective (n : ℕ) (hn : 3 ≤ n) : Function.Bijective (signedPow n) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨signedPow_injective n hn, ?_⟩
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow Nat.prime_two (by omega)]
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
  ring

/-- For `n ≥ 3` and a unit `s` of `ZMod (2^n)`, exactly one `k < 2^(n-2)` has `3^k = ±s`. -/
theorem existsUnique_three_pow_pm (n : ℕ) (hn : 3 ≤ n) (s : ZMod (2 ^ n)) (hs : IsUnit s) :
    ∃! k : ℕ, k < 2 ^ (n - 2) ∧ ((3 : ZMod (2 ^ n)) ^ k = s ∨ (3 : ZMod (2 ^ n)) ^ k = -s) := by
  -- every admissible `k` gives a signed power equal to `s`
  have key : ∀ k : ℕ, ∀ hk : k < 2 ^ (n - 2),
      ((3 : ZMod (2 ^ n)) ^ k = s ∨ (3 : ZMod (2 ^ n)) ^ k = -s) →
      ∃ e, signedPow n (e, ⟨k, hk⟩) = hs.unit := by
    intro k hk h
    rcases h with h | h
    · refine ⟨false, Units.ext ?_⟩
      simp [signedPow, coe_unitThree, h]
    · refine ⟨true, Units.ext ?_⟩
      simp [signedPow, coe_unitThree, h]
  obtain ⟨⟨e, k⟩, hek⟩ := (signedPow_bijective n hn).2 hs.unit
  refine ⟨k, ⟨k.2, ?_⟩, ?_⟩
  · have hv := congrArg (fun u : (ZMod (2 ^ n))ˣ => (u : ZMod (2 ^ n))) hek
    simp only [signedPow, Units.val_mul, Units.val_pow_eq_pow_val, coe_unitThree,
      IsUnit.unit_spec] at hv
    cases e
    · left; simpa using hv
    · right; rw [← hv]; simp
  · rintro k' ⟨hk', h'⟩
    obtain ⟨e', he'⟩ := key k' hk' h'
    have := (signedPow_bijective n hn).1 (he'.trans hek.symm)
    simp only [Prod.mk.injEq] at this
    exact congrArg Fin.val this.2

/-- Integer form: for `n ≥ 3` and odd `s`, exactly one `k < 2^(n-2)` has
`3^k ≡ s` or `3^k ≡ -s (mod 2^n)`. -/
theorem existsUnique_three_pow_pm_int (n : ℕ) (hn : 3 ≤ n) (s : ℤ) (hs : Odd s) :
    ∃! k : ℕ, k < 2 ^ (n - 2) ∧ (3 ^ k ≡ s [ZMOD 2 ^ n] ∨ 3 ^ k ≡ -s [ZMOD 2 ^ n]) := by
  have hu : IsUnit (s : ZMod (2 ^ n)) := by
    have hc : IsCoprime s (2 ^ n) := by
      apply IsCoprime.pow_right
      rw [Int.isCoprime_iff_gcd_eq_one]
      exact Int.gcd_comm _ _ ▸ (Int.isCoprime_iff_gcd_eq_one.mp
        ((Int.prime_two.coprime_iff_not_dvd).mpr (by
          rw [← even_iff_two_dvd]; exact Int.not_even_iff_odd.mpr hs)))
    obtain ⟨a, b, hab⟩ := hc
    have h := congrArg (Int.cast : ℤ → ZMod (2 ^ n)) hab
    have h0 : ((2 ^ n : ℕ) : ZMod (2 ^ n)) = 0 := ZMod.natCast_self _
    push_cast at h h0
    rw [h0, mul_zero, add_zero] at h
    exact ⟨⟨(s : ZMod (2 ^ n)), (a : ZMod (2 ^ n)), by rw [mul_comm]; exact h, h⟩, rfl⟩
  have hiff : ∀ k : ℕ, ((3 ^ k ≡ s [ZMOD 2 ^ n] ∨ 3 ^ k ≡ -s [ZMOD 2 ^ n]) ↔
      ((3 : ZMod (2 ^ n)) ^ k = (s : ZMod (2 ^ n)) ∨
        (3 : ZMod (2 ^ n)) ^ k = -(s : ZMod (2 ^ n)))) := by
    intro k
    have e1 := (ZMod.intCast_eq_intCast_iff (3 ^ k) s (2 ^ n))
    have e2 := (ZMod.intCast_eq_intCast_iff (3 ^ k) (-s) (2 ^ n))
    push_cast at e1 e2
    rw [e1, e2]
  obtain ⟨k, hk, huniq⟩ := existsUnique_three_pow_pm n hn _ hu
  refine ⟨k, ⟨hk.1, (hiff k).2 hk.2⟩, fun k' hk' => huniq k' ⟨hk'.1, (hiff k').1 hk'.2⟩⟩

#print axioms orderOf_three_two_pow
#print axioms three_pow_eq_three_pow_iff
#print axioms existsUnique_three_pow_pm
#print axioms existsUnique_three_pow_pm_int

end CollatzConjecture.ThreeOrderTwoPow
