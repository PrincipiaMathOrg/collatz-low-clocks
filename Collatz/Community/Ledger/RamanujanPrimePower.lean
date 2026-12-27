import Mathlib

/-!
# Ramanujan sums at prime powers, and the 3-adic orbit of 2

For `N = p^(s+1)` and `ψ = ZMod.stdAddChar` (`ψ x = exp(2πi x/N)`):

* `ramanujan_primePow` : `∑_{n<N, p∤n} ψ(n a) = if a = 0 then p^s(p-1) else if p a = 0 then -p^s else 0`.
* `ramanujan_primePow_int` : the same for an integer numerator `a`, using `exp(2πi n a / p^(s+1))`.
  The conditions are `p^(s+1) ∣ a` and `p^s ∣ a`.
* `orderOf_two_zmod_three_pow` : `orderOf (2 : ZMod (3^(s+1))) = 2 * 3^s`.
* `ramanujan_mean_two_pow` : `(1/(2·3^s)) ∑_{r < 2·3^s} exp(2πi 2^r a / 3^(s+1)) = ρ`, where
  `ρ = 1` if `3^(s+1) ∣ a`, `ρ = -1/2` if `3^s ∣ a` but not `3^(s+1) ∣ a`, and `ρ = 0` otherwise.

The last item is the exact Ramanujan step of the path-pair formula (n-04247b0495, eq. (1)).
There `2^r`, with `r` running over a full period `N_{s+1} = 2·3^s`, runs over `(ZMod 3^(s+1))ˣ`
exactly once, so the mean equals `c_{3^(s+1)}(a)/φ(3^(s+1))`.
-/

open Finset

namespace RamanujanPrimePower

/-- Sum over `ZMod N` as a sum over `n < N`. -/
theorem sum_zmod_eq_sum_range (N : ℕ) [NeZero N] (f : ZMod N → ℂ) :
    ∑ x : ZMod N, f x = ∑ n ∈ range N, f (n : ZMod N) := by
  symm
  refine Finset.sum_nbij' (fun n => (n : ZMod N)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
  · intro n _; exact Finset.mem_univ _
  · intro x _; exact Finset.mem_range.2 (ZMod.val_lt x)
  · intro n hn; exact ZMod.val_cast_of_lt (Finset.mem_range.1 hn)
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro n _; rfl

/-- Character sum over all residues: `∑_{n<N} ψ(n a) = N·[a = 0]`. -/
theorem sum_range_char (N : ℕ) [NeZero N] (a : ZMod N) :
    ∑ n ∈ range N, ZMod.stdAddChar ((n : ZMod N) * a) = if a = 0 then (N : ℂ) else 0 := by
  rw [← sum_zmod_eq_sum_range N (fun x => ZMod.stdAddChar (x * a)),
    AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar N), ZMod.card]
  split_ifs <;> simp

/-- Geometric character sum: `∑_{j<M} ψ(b)^j` where `M b = 0`. -/
theorem geom_char (N M : ℕ) [NeZero N] (b : ZMod N) (hb : (M : ZMod N) * b = 0) :
    ∑ j ∈ range M, (ZMod.stdAddChar b) ^ j = if b = 0 then (M : ℂ) else 0 := by
  split_ifs with h
  · subst h; simp
  · have hne : ZMod.stdAddChar b ≠ 1 := by
      intro h1
      apply h
      have : ZMod.stdAddChar b = ZMod.stdAddChar (0 : ZMod N) := by
        rw [h1, AddChar.map_zero_eq_one]
      exact ZMod.injective_stdAddChar this
    rw [geom_sum_eq hne, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, hb,
      AddChar.map_zero_eq_one, sub_self, zero_div]

variable {p : ℕ} [hp : Fact p.Prime]

instance neZeroP : NeZero p := ⟨hp.out.ne_zero⟩

theorem dvd_filter_image (s : ℕ) :
    (range (p ^ (s + 1))).filter (fun n => p ∣ n) = (range (p ^ s)).image (fun j => p * j) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨hn, j, rfl⟩
    refine ⟨j, ?_, rfl⟩
    rw [pow_succ] at hn
    have hp0 : 0 < p := hp.out.pos
    nlinarith
  · rintro ⟨j, hj, rfl⟩
    refine ⟨?_, dvd_mul_right _ _⟩
    rw [pow_succ]
    have hp0 : 0 < p := hp.out.pos
    nlinarith

/-- The non-unit part: `∑_{n<p^(s+1), p∣n} ψ(n a) = p^s·[p a = 0]`. -/
theorem nonunit_part (s : ℕ) (a : ZMod (p ^ (s + 1))) :
    ∑ n ∈ (range (p ^ (s + 1))).filter (fun n => p ∣ n),
        ZMod.stdAddChar ((n : ZMod (p ^ (s + 1))) * a)
      = if (p : ZMod (p ^ (s + 1))) * a = 0 then ((p ^ s : ℕ) : ℂ) else 0 := by
  rw [dvd_filter_image, Finset.sum_image]
  · have h1 : ∀ j ∈ range (p ^ s), ZMod.stdAddChar (((p * j : ℕ) : ZMod (p ^ (s + 1))) * a)
        = (ZMod.stdAddChar ((p : ZMod (p ^ (s + 1))) * a)) ^ j := by
      intro j _
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
      congr 1
      push_cast; ring
    rw [Finset.sum_congr rfl h1]
    apply geom_char
    have : ((p ^ s : ℕ) : ZMod (p ^ (s + 1))) * ((p : ZMod (p ^ (s + 1))) * a)
        = ((p ^ (s + 1) : ℕ) : ZMod (p ^ (s + 1))) * a := by
      push_cast; ring
    rw [this, ZMod.natCast_self, zero_mul]
  · intro x _ y _ hxy
    exact Nat.eq_of_mul_eq_mul_left hp.out.pos hxy

/-- **Ramanujan sum at a prime power.** With `N = p^(s+1)`, the sum over the units
`n < N`, `p ∤ n`, of `ψ(n a)` is `p^s(p-1)` when `a = 0`, `-p^s` when `a ≠ 0` but `p a = 0`,
and `0` otherwise. -/
theorem ramanujan_primePow (s : ℕ) (a : ZMod (p ^ (s + 1))) :
    ∑ n ∈ (range (p ^ (s + 1))).filter (fun n => ¬ p ∣ n),
        ZMod.stdAddChar ((n : ZMod (p ^ (s + 1))) * a)
      = if a = 0 then ((p ^ s * (p - 1) : ℕ) : ℂ)
        else if (p : ZMod (p ^ (s + 1))) * a = 0 then -((p ^ s : ℕ) : ℂ) else 0 := by
  have htot := sum_range_char (p ^ (s + 1)) a
  rw [← Finset.sum_filter_add_sum_filter_not (range (p ^ (s + 1))) (fun n => p ∣ n),
    nonunit_part] at htot
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  by_cases ha : a = 0
  · subst ha
    simp only [mul_zero, ite_true] at htot ⊢
    rw [eq_sub_of_add_eq' htot]
    push_cast [Nat.cast_sub hp1]
    ring
  · rw [if_neg ha] at htot
    rw [if_neg ha, eq_sub_of_add_eq' htot]
    split_ifs <;> simp


/-- Integer form: `∑_{n<p^(s+1), p∤n} exp(2πi n a/p^(s+1))`. -/
theorem ramanujan_primePow_int (s : ℕ) (a : ℤ) :
    ∑ n ∈ (range (p ^ (s + 1))).filter (fun n => ¬ p ∣ n),
        Complex.exp (2 * Real.pi * Complex.I * ((n : ℤ) * a : ℤ) / ((p ^ (s + 1) : ℕ) : ℂ))
      = if ((p ^ (s + 1) : ℕ) : ℤ) ∣ a then ((p ^ s * (p - 1) : ℕ) : ℂ)
        else if ((p ^ s : ℕ) : ℤ) ∣ a then -((p ^ s : ℕ) : ℂ) else 0 := by
  have key := ramanujan_primePow (p := p) s (a : ZMod (p ^ (s + 1)))
  have h1 : ∀ n ∈ (range (p ^ (s + 1))).filter (fun n => ¬ p ∣ n),
      Complex.exp (2 * Real.pi * Complex.I * ((n : ℤ) * a : ℤ) / ((p ^ (s + 1) : ℕ) : ℂ))
        = ZMod.stdAddChar ((n : ZMod (p ^ (s + 1))) * (a : ZMod (p ^ (s + 1)))) := by
    intro n _
    rw [show ((n : ZMod (p ^ (s + 1))) * (a : ZMod (p ^ (s + 1))))
        = (((n : ℤ) * a : ℤ) : ZMod (p ^ (s + 1))) by push_cast; ring, ZMod.stdAddChar_coe]
  rw [Finset.sum_congr rfl h1, key]
  have e1 : ((a : ZMod (p ^ (s + 1))) = 0) ↔ ((p ^ (s + 1) : ℕ) : ℤ) ∣ a :=
    ZMod.intCast_zmod_eq_zero_iff_dvd a _
  have e2 : ((p : ZMod (p ^ (s + 1))) * (a : ZMod (p ^ (s + 1))) = 0) ↔ ((p ^ s : ℕ) : ℤ) ∣ a := by
    rw [show ((p : ZMod (p ^ (s + 1))) * (a : ZMod (p ^ (s + 1)))) = (((p : ℤ) * a : ℤ) : ZMod _) by
      push_cast; ring, ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [pow_succ, mul_comm ((p : ℤ) ^ s) (p : ℤ)]
    exact mul_dvd_mul_iff_left (by exact_mod_cast hp.out.ne_zero)
  simp only [e1, e2]

/-! ## The orbit of 2 modulo `3^(s+1)` -/

/-- `2^(2·3^k) = 1 + 3^(k+1) m` with `3 ∤ m`. -/
theorem two_pow_lift (k : ℕ) : ∃ m : ℕ, 2 ^ (2 * 3 ^ k) = 1 + 3 ^ (k + 1) * m ∧ ¬ 3 ∣ m := by
  induction k with
  | zero => exact ⟨1, by norm_num, by norm_num⟩
  | succ k ih =>
    obtain ⟨m, hm, h3⟩ := ih
    refine ⟨m + 3 * (3 ^ k * m ^ 2 + 3 ^ (2 * k) * m ^ 3), ?_, ?_⟩
    · rw [pow_succ 3 k, show 2 * (3 ^ k * 3) = (2 * 3 ^ k) * 3 by ring, pow_mul, hm]
      ring
    · omega

theorem two_pow_lift_mod (k : ℕ) :
    ((2 : ZMod (3 ^ (k + 1))) ^ (2 * 3 ^ k) = 1) ∧
      ((2 : ZMod (3 ^ (k + 2))) ^ (2 * 3 ^ k) ≠ 1) := by
  obtain ⟨m, hm, h3⟩ := two_pow_lift k
  constructor
  · have : ((2 ^ (2 * 3 ^ k) : ℕ) : ZMod (3 ^ (k + 1))) = ((1 + 3 ^ (k + 1) * m : ℕ) : ZMod _) := by
      rw [hm]
    push_cast at this
    rw [this, show ((3 : ZMod (3 ^ (k + 1))) ^ (k + 1)) = ((3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 1))) by
      push_cast; rfl, ZMod.natCast_self]
    ring
  · intro h
    have : ((2 ^ (2 * 3 ^ k) : ℕ) : ZMod (3 ^ (k + 2))) = ((1 : ℕ) : ZMod _) := by
      push_cast; exact h
    rw [ZMod.natCast_eq_natCast_iff, hm] at this
    have h' : 3 ^ (k + 2) ∣ 3 ^ (k + 1) * m := by
      have := (Nat.modEq_iff_dvd' (by omega)).1 this.symm
      simpa using this
    rw [pow_succ 3 (k + 1)] at h'
    exact h3 (Nat.dvd_of_mul_dvd_mul_left (by positivity) h')

theorem two_pow_three_pow_mod_three (s : ℕ) : 2 ^ (3 ^ s) % 3 = 2 := by
  have hodd : Odd (3 ^ s) := Odd.pow (by decide)
  obtain ⟨j, hj⟩ := hodd
  rw [hj, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

/-- **The order of 2 modulo `3^(s+1)` is `2·3^s`**, so 2 generates `(ZMod 3^(s+1))ˣ`. -/
theorem orderOf_two_zmod_three_pow (s : ℕ) : orderOf (2 : ZMod (3 ^ (s + 1))) = 2 * 3 ^ s := by
  apply orderOf_eq_of_pow_and_pow_div_prime (two_pow_lift_mod s).1
  intro q hq hqd
  have hq23 : q = 2 ∨ q = 3 := by
    rcases (Nat.Prime.dvd_mul hq).1 hqd with h | h
    · left; exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h
    · right; exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 (hq.dvd_of_dvd_pow h)
  rcases hq23 with rfl | rfl
  · rw [show 2 * 3 ^ s / 2 = 3 ^ s by omega]
    intro h
    have : ((2 ^ (3 ^ s) : ℕ) : ZMod (3 ^ (s + 1))) = ((1 : ℕ) : ZMod _) := by
      push_cast; exact h
    rw [ZMod.natCast_eq_natCast_iff] at this
    have h3 : 2 ^ (3 ^ s) ≡ 1 [MOD 3] :=
      Nat.ModEq.of_dvd (dvd_pow_self 3 (by omega)) this
    unfold Nat.ModEq at h3
    rw [two_pow_three_pow_mod_three] at h3
    norm_num at h3
  · obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := by
      rcases s with _ | t
      · norm_num at hqd
      · exact ⟨t, rfl⟩
    rw [show 2 * 3 ^ (t + 1) / 3 = 2 * 3 ^ t by rw [pow_succ]; omega]
    exact (two_pow_lift_mod t).2


/-- `n < 3^(s+1)` is a unit residue iff `3 ∤ n`; there are `2·3^s` of them. -/
theorem card_filter_not_three_dvd (s : ℕ) :
    #((range (3 ^ (s + 1))).filter (fun n => ¬ 3 ∣ n)) = 2 * 3 ^ s := by
  have : (range (3 ^ (s + 1))).filter (fun n => ¬ 3 ∣ n)
      = (range (3 ^ (s + 1))).filter (fun n => (3 ^ (s + 1)).Coprime n) := by
    apply Finset.filter_congr
    intro n _
    rw [Nat.coprime_pow_left_iff (by omega), Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
  rw [this, ← Nat.totient_eq_card_coprime, Nat.totient_prime_pow Nat.prime_three (by omega)]
  simp [mul_comm]

/-- `r ↦ 2^r mod 3^(s+1)`, for `r < 2·3^s`, enumerates the unit residues exactly once. -/
theorem image_two_pow (s : ℕ) :
    (range (2 * 3 ^ s)).image (fun r => ((2 : ZMod (3 ^ (s + 1))) ^ r).val)
      = (range (3 ^ (s + 1))).filter (fun n => ¬ 3 ∣ n) := by
  have hinj : Set.InjOn (fun r => ((2 : ZMod (3 ^ (s + 1))) ^ r).val) (range (2 * 3 ^ s)) := by
    intro r hr r' hr' h
    have h2 := ZMod.val_injective _ h
    have hfin : IsOfFinOrder (2 : ZMod (3 ^ (s + 1))) :=
      orderOf_pos_iff.1 (by rw [orderOf_two_zmod_three_pow]; positivity)
    rw [hfin.pow_eq_pow_iff_modEq, orderOf_two_zmod_three_pow] at h2
    exact Nat.ModEq.eq_of_lt_of_lt h2 (Finset.mem_range.1 hr) (Finset.mem_range.1 hr')
  apply Finset.eq_of_subset_of_card_le
  · intro n hn
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 hn
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (ZMod.val_lt _), ?_⟩
    intro h3
    have hu : IsUnit ((2 : ZMod (3 ^ (s + 1))) ^ r) := by
      apply IsUnit.pow
      have : IsUnit ((2 : ℕ) : ZMod (3 ^ (s + 1))) := by
        rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega)]
        norm_num
      simpa using this
    rw [← ZMod.natCast_zmod_val ((2 : ZMod (3 ^ (s + 1))) ^ r), ZMod.isUnit_iff_coprime,
      Nat.coprime_pow_right_iff (by omega)] at hu
    have := Nat.dvd_gcd h3 (dvd_refl 3)
    rw [hu] at this
    norm_num at this
  · rw [card_filter_not_three_dvd, Finset.card_image_of_injOn hinj, Finset.card_range]

/-- The full-period sum over `2^r` equals the Ramanujan sum over units. -/
theorem sum_two_pow_eq_units (s : ℕ) (a : ZMod (3 ^ (s + 1))) :
    ∑ r ∈ range (2 * 3 ^ s), ZMod.stdAddChar ((2 : ZMod (3 ^ (s + 1))) ^ r * a)
      = ∑ n ∈ (range (3 ^ (s + 1))).filter (fun n => ¬ 3 ∣ n),
          ZMod.stdAddChar ((n : ZMod (3 ^ (s + 1))) * a) := by
  rw [← image_two_pow, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro r _
    rw [ZMod.natCast_zmod_val]
  · intro r hr r' hr' h
    have h2 := ZMod.val_injective _ h
    have hfin : IsOfFinOrder (2 : ZMod (3 ^ (s + 1))) :=
      orderOf_pos_iff.1 (by rw [orderOf_two_zmod_three_pow]; positivity)
    rw [hfin.pow_eq_pow_iff_modEq, orderOf_two_zmod_three_pow] at h2
    exact Nat.ModEq.eq_of_lt_of_lt h2 (Finset.mem_range.1 hr) (Finset.mem_range.1 hr')

/-- **Ramanujan step of the path-pair formula.** For an integer `a`,
`∑_{r < 2·3^s} exp(2πi 2^r a / 3^(s+1))` is `2·3^s` if `3^(s+1) ∣ a`, `-3^s` if
`3^s ∣ a` but not `3^(s+1) ∣ a`, and `0` otherwise. -/
theorem ramanujan_two_pow_int (s : ℕ) (a : ℤ) :
    ∑ r ∈ range (2 * 3 ^ s),
        Complex.exp (2 * Real.pi * Complex.I * ((2 ^ r * a : ℤ) : ℂ) / ((3 ^ (s + 1) : ℕ) : ℂ))
      = if ((3 ^ (s + 1) : ℕ) : ℤ) ∣ a then ((2 * 3 ^ s : ℕ) : ℂ)
        else if ((3 ^ s : ℕ) : ℤ) ∣ a then -((3 ^ s : ℕ) : ℂ) else 0 := by
  have h1 : ∀ r ∈ range (2 * 3 ^ s),
      Complex.exp (2 * Real.pi * Complex.I * ((2 ^ r * a : ℤ) : ℂ) / ((3 ^ (s + 1) : ℕ) : ℂ))
        = ZMod.stdAddChar ((2 : ZMod (3 ^ (s + 1))) ^ r * (a : ZMod (3 ^ (s + 1)))) := by
    intro r _
    rw [show ((2 : ZMod (3 ^ (s + 1))) ^ r * (a : ZMod (3 ^ (s + 1))))
        = ((2 ^ r * a : ℤ) : ZMod (3 ^ (s + 1))) by push_cast; ring, ZMod.stdAddChar_coe]
  rw [Finset.sum_congr rfl h1, sum_two_pow_eq_units]
  have key := ramanujan_primePow_int (p := 3) s a
  have h2 : ∀ n ∈ (range (3 ^ (s + 1))).filter (fun n => ¬ 3 ∣ n),
      ZMod.stdAddChar ((n : ZMod (3 ^ (s + 1))) * (a : ZMod (3 ^ (s + 1))))
        = Complex.exp (2 * Real.pi * Complex.I * ((n : ℤ) * a : ℤ) / ((3 ^ (s + 1) : ℕ) : ℂ)) := by
    intro n _
    rw [show ((n : ZMod (3 ^ (s + 1))) * (a : ZMod (3 ^ (s + 1))))
        = (((n : ℤ) * a : ℤ) : ZMod (3 ^ (s + 1))) by push_cast; ring, ZMod.stdAddChar_coe]
  rw [Finset.sum_congr rfl h2, key]
  norm_num [mul_comm]

/-- **Mean form (`ρ_{s+1}`):** with `N_{s+1} = 2·3^s`,
`(1/N_{s+1}) ∑_{r<N_{s+1}} exp(2πi 2^r a/3^(s+1)) = 1_{3^(s+1)∣a} - (1/2)·1_{v₃(a)=s}`. -/
theorem ramanujan_mean_two_pow (s : ℕ) (a : ℤ) :
    (1 / ((2 * 3 ^ s : ℕ) : ℂ)) * ∑ r ∈ range (2 * 3 ^ s),
        Complex.exp (2 * Real.pi * Complex.I * ((2 ^ r * a : ℤ) : ℂ) / ((3 ^ (s + 1) : ℕ) : ℂ))
      = if ((3 ^ (s + 1) : ℕ) : ℤ) ∣ a then 1
        else if ((3 ^ s : ℕ) : ℤ) ∣ a then -1 / 2 else 0 := by
  rw [ramanujan_two_pow_int]
  have h3 : ((3 : ℂ) ^ s) ≠ 0 := pow_ne_zero _ (by norm_num)
  split_ifs <;> push_cast <;> field_simp <;> ring

end RamanujanPrimePower
