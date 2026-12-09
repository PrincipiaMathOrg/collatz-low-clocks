import Collatz.Community.Ledger.PrimitiveWordFactorization

/-!
# Integrality-free root preservation for word powers

The rational affine fixed point is unchanged by a positive word repetition.
No integer path is inferred for a nonintegral rational root.
-/

namespace CollatzConjecture.RationalCycleWordPowers

open CycleWordPowers PrimitiveWordFactorization

theorem denominator_pos_iff (w : List ℕ) (m : ℕ) :
    0 < cycleDenominator (wordPower w m) ↔ 0 < m ∧ 0 < cycleDenominator w := by
  constructor
  · intro hd
    have hm : 0 < m := by
      cases m with
      | zero => simp [wordPower, cycleDenominator] at hd
      | succ m => omega
    have hpow : (3 : ℕ) ^ (m * w.length) < 2 ^ (m * w.sum) := by
      have h := sub_pos.mp hd
      rw [wordPower_length, wordPower_sum] at h
      exact_mod_cast h
    have hbase : (3 : ℕ) ^ w.length < 2 ^ w.sum := by
      by_contra! hle
      have hp := Nat.pow_le_pow_left hle m
      have hp' : (2 : ℕ) ^ (m * w.sum) ≤ 3 ^ (m * w.length) := by
        simpa only [← pow_mul, Nat.mul_comm] using hp
      exact (not_lt_of_ge hp') hpow
    refine ⟨hm, sub_pos.mpr ?_⟩
    exact_mod_cast hbase
  · rintro ⟨hm, hd⟩
    have hbase : (3 : ℕ) ^ w.length < 2 ^ w.sum := by exact_mod_cast sub_pos.mp hd
    have hp : ((3 : ℕ) ^ w.length) ^ m < (2 ^ w.sum) ^ m := by gcongr
    have hp' : (3 : ℕ) ^ (m * w.length) < 2 ^ (m * w.sum) := by
      simpa only [← pow_mul, Nat.mul_comm] using hp
    apply sub_pos.mpr
    rw [wordPower_length, wordPower_sum]
    exact_mod_cast hp'

/-- The old base-denominator conclusion needs no integrality or supplied nonemptiness. -/
theorem denominator_pos_base (w : List ℕ) (m : ℕ)
    (hd : 0 < cycleDenominator (wordPower w m)) : 0 < cycleDenominator w :=
  ((denominator_pos_iff w m).mp hd).2

theorem base_nonempty (w : List ℕ) (m : ℕ)
    (hd : 0 < cycleDenominator (wordPower w m)) : w ≠ [] := by
  have hb := denominator_pos_base w m hd
  rintro rfl
  simp [cycleDenominator] at hb

theorem cycleRoot_fixed (w : List ℕ) (hd : cycleDenominator w ≠ 0) :
    (2 : ℚ) ^ w.sum * cycleRoot w =
      (3 : ℚ) ^ w.length * cycleRoot w + wordNumerator w := by
  have hdq : (cycleDenominator w : ℚ) ≠ 0 := by exact_mod_cast hd
  have hx : cycleRoot w * (cycleDenominator w : ℚ) = (wordNumerator w : ℚ) :=
    div_mul_cancel₀ _ hdq
  push_cast [cycleDenominator] at hx
  linear_combination hx

theorem fixed_point_unique (w : List ℕ) (x : ℚ) (hd : cycleDenominator w ≠ 0)
    (hx : (2 : ℚ) ^ w.sum * x = (3 : ℚ) ^ w.length * x + wordNumerator w) :
    cycleRoot w = x := by
  have hdq : (cycleDenominator w : ℚ) ≠ 0 := by exact_mod_cast hd
  rw [cycleRoot, div_eq_iff hdq]
  push_cast [cycleDenominator]
  linear_combination -hx

theorem fixed_point_wordPower (w : List ℕ) (x : ℚ)
    (hx : (2 : ℚ) ^ w.sum * x = (3 : ℚ) ^ w.length * x + wordNumerator w) (m : ℕ) :
    (2 : ℚ) ^ (wordPower w m).sum * x =
      (3 : ℚ) ^ (wordPower w m).length * x + wordNumerator (wordPower w m) := by
  induction m with
  | zero => simp [wordPower, wordNumerator]
  | succ m ih =>
    simp only [wordPower, List.sum_append, List.length_append, wordNumerator_append,
      pow_add, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    linear_combination ((2 : ℚ) ^ w.sum) * ih + ((3 : ℚ) ^ (wordPower w m).length) * hx

/-- Same conclusion as the accepted word-power theorem, with both `hi` and `hw` removed. -/
theorem root_power_eq_base (w : List ℕ) (m : ℕ)
    (hd : 0 < cycleDenominator (wordPower w m)) :
    cycleRoot (wordPower w m) = cycleRoot w :=
  fixed_point_unique (wordPower w m) (cycleRoot w) hd.ne'
    (fixed_point_wordPower w (cycleRoot w)
      (cycleRoot_fixed w (denominator_pos_base w m hd).ne') m)

theorem root_power_eq_base_of_positive (w : List ℕ) (m : ℕ) (hm : 0 < m)
    (hd : 0 < cycleDenominator w) : cycleRoot (wordPower w m) = cycleRoot w :=
  root_power_eq_base w m ((denominator_pos_iff w m).mpr ⟨hm, hd⟩)

theorem den_power_eq_base (w : List ℕ) (m : ℕ)
    (hd : 0 < cycleDenominator (wordPower w m)) :
    (cycleRoot (wordPower w m)).den = (cycleRoot w).den := by
  rw [root_power_eq_base w m hd]

theorem num_power_eq_base (w : List ℕ) (m : ℕ)
    (hd : 0 < cycleDenominator (wordPower w m)) :
    (cycleRoot (wordPower w m)).num = (cycleRoot w).num := by
  rw [root_power_eq_base w m hd]

theorem cycleValue_eq_floor_root (w : List ℕ) (hd : 0 < cycleDenominator w) :
    cycleValue w = ⌊cycleRoot w⌋₊ := by
  have he : (cycleDenominatorNat w : ℚ) = (cycleDenominator w : ℚ) := by
    exact_mod_cast cycleDenominatorNat_cast w hd
  rw [cycleRoot, ← he, Nat.floor_div_eq_div]
  rfl

/-- This is equality of the natural quotients; no integer orbit is asserted. -/
theorem value_power_eq_base (w : List ℕ) (m : ℕ)
    (hd : 0 < cycleDenominator (wordPower w m)) :
    cycleValue (wordPower w m) = cycleValue w := by
  rw [cycleValue_eq_floor_root _ hd,
    cycleValue_eq_floor_root _ (denominator_pos_base w m hd), root_power_eq_base w m hd]

theorem integral_power_iff_base (w : List ℕ) (m : ℕ)
    (hd : 0 < cycleDenominator (wordPower w m)) :
    (cycleRoot (wordPower w m)).den = 1 ↔ (cycleRoot w).den = 1 := by
  rw [den_power_eq_base w m hd]

structure RationalPrimitiveFactor (w u : List ℕ) (m : ℕ) : Prop
    extends PrimitiveFactor w u m where
  denominator_pos : 0 < cycleDenominator u
  root_eq : cycleRoot u = cycleRoot w
  den_eq : (cycleRoot u).den = (cycleRoot w).den
  num_eq : (cycleRoot u).num = (cycleRoot w).num
  value_eq : cycleValue u = cycleValue w

/-- Root and reduced-fraction data no longer need an integral original root. -/
theorem exists_rational_primitive_factor (w : List ℕ) (hd : 0 < cycleDenominator w) :
    ∃ u : List ℕ, ∃ m : ℕ, RationalPrimitiveFactor w u m := by
  have hw : w ≠ [] := by rintro rfl; simp [cycleDenominator] at hd
  obtain ⟨u, m, hf⟩ := exists_primitive_factor w hw
  have hdp : 0 < cycleDenominator (wordPower u m) := by rwa [← hf.power_eq]
  have hr : cycleRoot u = cycleRoot w := by
    rw [hf.power_eq]
    exact (root_power_eq_base u m hdp).symm
  have hv : cycleValue u = cycleValue w := by
    rw [hf.power_eq]
    exact (value_power_eq_base u m hdp).symm
  exact ⟨u, m, hf, denominator_pos_base u m hdp, hr, congrArg Rat.den hr,
    congrArg Rat.num hr, hv⟩

theorem RationalPrimitiveFactor.exponents_pos {w u : List ℕ} {m : ℕ}
    (h : RationalPrimitiveFactor w u m) (hp : ∀ a ∈ w, 0 < a) : ∀ a ∈ u, 0 < a := by
  apply positive_base_of_power h.multiplicity_pos
  rwa [← h.power_eq]

theorem RationalPrimitiveFactor.integral_iff {w u : List ℕ} {m : ℕ}
    (h : RationalPrimitiveFactor w u m) : (cycleRoot u).den = 1 ↔ (cycleRoot w).den = 1 := by
  rw [h.den_eq]

theorem exists_rational_primitive_quotient (w : List ℕ) (hd : 0 < cycleDenominator w) :
    ∃ u : List ℕ, ∃ m : ℕ, RationalPrimitiveFactor w u m ∧
      m ∣ w.length.gcd w.sum ∧ w.length / m = u.length ∧ w.sum / m = u.sum ∧
      w.length + w.sum = m * (u.length + u.sum) := by
  obtain ⟨u, m, hf⟩ := exists_rational_primitive_factor w hd
  exact ⟨u, m, hf, hf.toPrimitiveFactor.multiplicity_dvd_gcd,
    hf.toPrimitiveFactor.length_quotient, hf.toPrimitiveFactor.sum_quotient,
    hf.toPrimitiveFactor.clock_eq⟩

/-- An integer-path consequence still explicitly requires integrality. -/
theorem RationalPrimitiveFactor.ordinary_return_of_integral {w u : List ℕ} {m : ℕ}
    (h : RationalPrimitiveFactor w u m) (hp : ∀ a ∈ w, 0 < a)
    (hi : (cycleRoot w).den = 1) :
    collatzStep^[u.length + u.sum] (cycleValue w) = cycleValue w := by
  have hd : 0 < cycleDenominator w := by
    rw [h.power_eq]
    exact (denominator_pos_iff u m).mpr ⟨h.multiplicity_pos, h.denominator_pos⟩
  exact h.toPrimitiveFactor.ordinary_return hp hd hi

theorem sample_denominator : cycleDenominator [1, 1, 3] = 5 := by
  change (5 : ℤ) = 5
  rfl

theorem sample_root : cycleRoot [1, 1, 3] = (19 : ℚ) / 5 := by
  change (19 : ℚ) / 5 = 19 / 5
  rfl

theorem sample_reduced_denominator : (cycleRoot [1, 1, 3]).den = 5 := by
  rw [sample_root]
  norm_num

theorem sample_value : cycleValue [1, 1, 3] = 3 := by
  change 19 / 5 = (3 : ℕ)
  decide

/-- Infinitely many positive-denominator powers lie genuinely outside the old integral domain. -/
theorem sample_positive_powers (m : ℕ) (hm : 0 < m) :
    0 < cycleDenominator (wordPower [1, 1, 3] m) ∧
      cycleRoot (wordPower [1, 1, 3] m) = (19 : ℚ) / 5 ∧
      (cycleRoot (wordPower [1, 1, 3] m)).den = 5 ∧
      cycleValue (wordPower [1, 1, 3] m) = 3 := by
  have hb : 0 < cycleDenominator [1, 1, 3] := by rw [sample_denominator]; norm_num
  have hd := (denominator_pos_iff [1, 1, 3] m).mpr ⟨hm, hb⟩
  refine ⟨hd, (root_power_eq_base _ _ hd).trans sample_root, ?_, ?_⟩
  · rw [den_power_eq_base _ _ hd, sample_reduced_denominator]
  · rw [value_power_eq_base _ _ hd, sample_value]

theorem zero_power_root (w : List ℕ) : cycleRoot (wordPower w 0) = 0 := by
  simp [wordPower, cycleRoot, cycleDenominator, wordNumerator]

theorem sample_zero_repetition_changes_root :
    cycleRoot (wordPower [1, 1, 3] 0) ≠ cycleRoot [1, 1, 3] := by
  rw [zero_power_root, sample_root]
  norm_num

/-- A floor of a rational cycle root need not follow that word as an integer cycle. -/
theorem sample_floor_not_closed_word : ¬AffineWord [1, 1, 3] 3 3 := by
  intro h
  have he := affineWord_formula h
  change (96 : ℕ) = 100 at he
  omega

theorem sample_floor_ordinary_clock : collatzStep^[8] 3 = 4 := by decide

#print axioms denominator_pos_iff
#print axioms fixed_point_wordPower
#print axioms root_power_eq_base
#print axioms value_power_eq_base
#print axioms exists_rational_primitive_factor
#print axioms exists_rational_primitive_quotient
#print axioms sample_positive_powers
#print axioms sample_floor_not_closed_word

end CollatzConjecture.RationalCycleWordPowers
