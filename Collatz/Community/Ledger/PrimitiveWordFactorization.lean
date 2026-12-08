import Collatz.Community.Ledger.CollatzCycleAdvances
import Mathlib.Data.List.PeriodicityLemma

/-!
# Exact primitive factors of cycle words

Rotation periods yield literal word powers.  A single positive multiplicity
therefore scales length, exponent sum, ordinary clock, and every letter count.
-/

namespace CollatzConjecture.PrimitiveWordFactorization

open BinaryAlphabet CycleWordPowers

theorem hasPeriod_of_rotation (w : List ℕ) (p : ℕ) (hp : p ≤ w.length)
    (hrot : w.rotate p = w) : List.HasPeriod w p := by
  have hb : w.drop p ++ w.take p = w := by
    rw [← List.rotate_eq_drop_append_take hp, hrot]
  refine ⟨w.take p, ?_⟩
  calc
    w ++ w.take p = (w.take p ++ w.drop p) ++ w.take p := by
      rw [List.take_append_drop]
    _ = w.take p ++ (w.drop p ++ w.take p) := List.append_assoc _ _ _
    _ = w.take p ++ w := by rw [hb]

theorem getElem?_wordPower (u : List ℕ) (m i : ℕ) (hi : i < m * u.length) :
    (wordPower u m)[i]? = u[i % u.length]? := by
  induction m generalizing i with
  | zero => simp at hi
  | succ m ih =>
    simp only [wordPower]
    by_cases hlt : i < u.length
    · rw [List.getElem?_append_left hlt, Nat.mod_eq_of_lt hlt]
    · rw [List.getElem?_append_right (by omega)]
      rw [ih (i - u.length) (by simp only [Nat.succ_mul] at hi; omega)]
      rw [← Nat.mod_eq_sub_mod (by omega : u.length ≤ i)]

theorem word_eq_prefix_power (w : List ℕ) (d m : ℕ) (hd : 0 < d)
    (hlen : w.length = m * d) (hrot : w.rotate d = w) :
    w = wordPower (w.take d) m := by
  cases m with
  | zero =>
    have hw : w = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    simp [hw, wordPower]
  | succ m =>
    have hdle : d ≤ w.length := by rw [hlen, Nat.succ_mul]; omega
    have hu : (w.take d).length = d := by simp [List.length_take, Nat.min_eq_left hdle]
    have hp := hasPeriod_of_rotation w d hdle hrot
    apply List.ext_getElem
    · rw [wordPower_length, hu]
      exact hlen
    · intro i hi hj
      have he : w[i]? = (wordPower (w.take d) (m + 1))[i]? := by
        rw [getElem?_wordPower _ _ _ (by rwa [hu, ← hlen])]
        rw [hu]
        rw [List.getElem?_take_of_lt (Nat.mod_lt i hd)]
        exact (List.hasPeriod_iff_forall_getElem?_mod.mp hp) i hi
      simpa only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
        Option.some.injEq] using he

theorem wordPower_add (u : List ℕ) (r s : ℕ) :
    wordPower u (r + s) = wordPower u r ++ wordPower u s := by
  induction r with
  | zero => simp [wordPower]
  | succ r ih => simp only [Nat.succ_add, wordPower, ih, List.append_assoc]

theorem wordPower_mul (u : List ℕ) (r s : ℕ) :
    wordPower (wordPower u r) s = wordPower u (s * r) := by
  induction s with
  | zero => simp [wordPower]
  | succ s ih =>
    rw [wordPower, ih, ← wordPower_add, Nat.succ_mul, Nat.add_comm r (s * r)]

structure PrimitiveFactor (w u : List ℕ) (m : ℕ) : Prop where
  nonempty : u ≠ []
  multiplicity_pos : 0 < m
  power_eq : w = wordPower u m
  primitive : PrimitiveRotations u

theorem exists_primitive_factor (w : List ℕ) (hw : w ≠ []) :
    ∃ u : List ℕ, ∃ m : ℕ, PrimitiveFactor w u m := by
  classical
  have hall (n : ℕ) : ∀ w : List ℕ, w.length = n → w ≠ [] →
      ∃ u : List ℕ, ∃ m : ℕ, PrimitiveFactor w u m := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro w hlen hw
      by_cases hp : PrimitiveRotations w
      · exact ⟨w, 1, hw, by decide, by simp [wordPower], hp⟩
      · obtain ⟨p, hp0, hpk, hrot⟩ := PrimitiveCycleReduction.period_of_not_primitive w hp
        obtain ⟨d, hd0, hdp, hdiv, hdrot⟩ :=
          DivisorPrimitiveReduction.exists_dividing_rotation_period w p hp0 hrot
        obtain ⟨m, hm⟩ := hdiv
        have hdk : d < w.length := lt_of_le_of_lt hdp hpk
        have hm0 : 0 < m := by
          by_contra! hm0
          have hmz : m = 0 := by omega
          have hz : w.length = 0 := by simpa only [hmz, Nat.mul_zero] using hm
          exact hw (List.eq_nil_of_length_eq_zero hz)
        have htlen : (w.take d).length = d := by
          simp [List.length_take, Nat.min_eq_left hdk.le]
        have htne : w.take d ≠ [] := by
          intro he
          have hh := congrArg List.length he
          simp only [htlen, List.length_nil] at hh
          omega
        obtain ⟨u, r, hr⟩ := ih d (by omega) (w.take d) htlen htne
        refine ⟨u, m * r, hr.nonempty, Nat.mul_pos hm0 hr.multiplicity_pos, ?_, hr.primitive⟩
        calc
          w = wordPower (w.take d) m :=
            word_eq_prefix_power w d m hd0 (by simpa only [Nat.mul_comm] using hm) hdrot
          _ = wordPower (wordPower u r) m := by rw [hr.power_eq]
          _ = wordPower u (m * r) := wordPower_mul u r m
  exact hall w.length w rfl hw

theorem wordPower_count (u : List ℕ) (m a : ℕ) :
    (wordPower u m).count a = m * u.count a := by
  induction m with
  | zero => simp [wordPower]
  | succ m ih => simp only [wordPower, List.count_append, ih, Nat.succ_mul]; omega

theorem PrimitiveFactor.length_eq {w u : List ℕ} {m : ℕ} (h : PrimitiveFactor w u m) :
    w.length = m * u.length := by rw [h.power_eq, wordPower_length]

theorem PrimitiveFactor.sum_eq {w u : List ℕ} {m : ℕ} (h : PrimitiveFactor w u m) :
    w.sum = m * u.sum := by rw [h.power_eq, wordPower_sum]

theorem PrimitiveFactor.clock_eq {w u : List ℕ} {m : ℕ} (h : PrimitiveFactor w u m) :
    w.length + w.sum = m * (u.length + u.sum) := by
  rw [h.length_eq, h.sum_eq, Nat.mul_add]

theorem PrimitiveFactor.count_eq {w u : List ℕ} {m a : ℕ} (h : PrimitiveFactor w u m) :
    w.count a = m * u.count a := by rw [h.power_eq, wordPower_count]

theorem PrimitiveFactor.gcd_eq {w u : List ℕ} {m : ℕ} (h : PrimitiveFactor w u m) :
    w.length.gcd w.sum = m * (u.length.gcd u.sum) := by
  rw [h.length_eq, h.sum_eq, Nat.gcd_mul_left]

theorem PrimitiveFactor.multiplicity_dvd_gcd {w u : List ℕ} {m : ℕ}
    (h : PrimitiveFactor w u m) : m ∣ w.length.gcd w.sum :=
  ⟨u.length.gcd u.sum, h.gcd_eq⟩

theorem PrimitiveFactor.multiplicity_dvd_count {w u : List ℕ} {m a : ℕ}
    (h : PrimitiveFactor w u m) : m ∣ w.count a := ⟨u.count a, h.count_eq⟩

theorem PrimitiveFactor.length_quotient {w u : List ℕ} {m : ℕ}
    (h : PrimitiveFactor w u m) : w.length / m = u.length := by
  rw [h.length_eq, Nat.mul_div_cancel_left _ h.multiplicity_pos]

theorem PrimitiveFactor.sum_quotient {w u : List ℕ} {m : ℕ}
    (h : PrimitiveFactor w u m) : w.sum / m = u.sum := by
  rw [h.sum_eq, Nat.mul_div_cancel_left _ h.multiplicity_pos]

theorem rotate_wordPower_base (u : List ℕ) (m : ℕ) :
    (wordPower u m).rotate u.length = wordPower u m := by
  cases m with
  | zero => simp [wordPower]
  | succ m => simp only [wordPower, List.rotate_append_length_eq, wordPower_append_comm]

theorem not_primitive_wordPower (u : List ℕ) (m : ℕ) (hu : u ≠ []) (hm : 2 ≤ m) :
    ¬PrimitiveRotations (wordPower u m) := by
  intro hp
  have hu0 : 0 < u.length := List.length_pos_iff.mpr hu
  have hlt : u.length < (wordPower u m).length := by
    rw [wordPower_length]
    nlinarith
  let i : Fin (wordPower u m).length := ⟨u.length, hlt⟩
  let j : Fin (wordPower u m).length := ⟨0, by omega⟩
  have he : (wordPower u m).rotate i.val = (wordPower u m).rotate j.val := by
    simpa only [i, j, List.rotate_zero] using rotate_wordPower_base u m
  have hv := congrArg Fin.val (hp he)
  dsimp only [i, j] at hv
  omega

theorem primitive_iff_powerPrimitive (w : List ℕ) :
    PrimitiveRotations w ↔ PowerPrimitive w := by
  constructor
  · intro hp
    rintro ⟨u, m, hu, hm, rfl⟩
    exact not_primitive_wordPower u m hu hm hp
  · intro hp
    by_cases hw : w = []
    · subst w
      intro i
      exact Fin.elim0 i
    obtain ⟨u, m, hf⟩ := exists_primitive_factor w hw
    have hm : m = 1 := by
      by_contra hn
      have hm0 := hf.multiplicity_pos
      exact hp ⟨u, m, hf.nonempty, by omega, hf.power_eq⟩
    have he : w = u := by simpa only [hm, wordPower, List.append_nil] using hf.power_eq
    rw [he]
    exact hf.primitive

theorem primitive_of_coprime_shape (w : List ℕ) (hcop : w.length.Coprime w.sum) :
    PrimitiveRotations w := by
  have hw : w ≠ [] := by rintro rfl; simp [Nat.Coprime] at hcop
  obtain ⟨u, m, hf⟩ := exists_primitive_factor w hw
  have hm : m = 1 := Nat.dvd_one.mp (by
    simpa only [show w.length.gcd w.sum = 1 from hcop] using hf.multiplicity_dvd_gcd)
  have he : w = u := by simpa only [hm, wordPower, List.append_nil] using hf.power_eq
  rw [he]
  exact hf.primitive

theorem PrimitiveFactor.multiplicity_one_iff {w u : List ℕ} {m : ℕ}
    (h : PrimitiveFactor w u m) : m = 1 ↔ PrimitiveRotations w := by
  constructor
  · intro hm
    have he : w = u := by simpa only [hm, wordPower, List.append_nil] using h.power_eq
    rw [he]
    exact h.primitive
  · intro hp
    by_contra hn
    have hm0 := h.multiplicity_pos
    have hb := not_primitive_wordPower u m h.nonempty (by omega)
    exact hb (by rwa [← h.power_eq])

theorem PrimitiveFactor.clock_dvd {w u : List ℕ} {m : ℕ} (h : PrimitiveFactor w u m) :
    u.length + u.sum ∣ w.length + w.sum :=
  ⟨m, by simpa only [Nat.mul_comm] using h.clock_eq⟩

theorem PrimitiveFactor.actual_data {w u : List ℕ} {m : ℕ}
    (h : PrimitiveFactor w u m) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) :
    (∀ a ∈ u, 0 < a) ∧ 0 < cycleDenominator u ∧ (cycleRoot u).den = 1 ∧
      cycleRoot u = cycleRoot w ∧ cycleValue u = cycleValue w := by
  have hp : ∀ a ∈ wordPower u m, 0 < a := by rwa [← h.power_eq]
  have hd' : 0 < cycleDenominator (wordPower u m) := by rwa [← h.power_eq]
  have hi' : (cycleRoot (wordPower u m)).den = 1 := by rwa [← h.power_eq]
  refine ⟨positive_base_of_power h.multiplicity_pos hp,
    denominator_pos_base h.nonempty m hd' hi', integral_base h.nonempty m hd' hi', ?_, ?_⟩
  · rw [h.power_eq]
    exact (root_power_eq_base h.nonempty m hd' hi').symm
  · rw [h.power_eq]
    exact (value_power_eq_base h.nonempty m hd' hi').symm

theorem PrimitiveFactor.ordinary_return {w u : List ℕ} {m : ℕ}
    (h : PrimitiveFactor w u m) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) :
    collatzStep^[u.length + u.sum] (cycleValue w) = cycleValue w := by
  have hp := (h.actual_data hpos hd hi).1
  have hd' : 0 < cycleDenominator (wordPower u m) := by rwa [← h.power_eq]
  have hi' : (cycleRoot (wordPower u m)).den = 1 := by rwa [← h.power_eq]
  simpa only [← h.power_eq] using ordinary_return_base u m hp hd' hi'

structure IntegralPrimitiveFactor (w u : List ℕ) (m : ℕ) : Prop
    extends PrimitiveFactor w u m where
  exponents_pos : ∀ a ∈ u, 0 < a
  denominator_pos : 0 < cycleDenominator u
  integral : (cycleRoot u).den = 1
  root_eq : cycleRoot u = cycleRoot w
  value_eq : cycleValue u = cycleValue w

theorem exists_integral_primitive_factor (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) :
    ∃ u : List ℕ, ∃ m : ℕ, IntegralPrimitiveFactor w u m := by
  have hw : w ≠ [] := by rintro rfl; simp [cycleDenominator] at hd
  obtain ⟨u, m, hf⟩ := exists_primitive_factor w hw
  obtain ⟨hp, hd', hi', hr, hv⟩ := hf.actual_data hpos hd hi
  exact ⟨u, m, hf, hp, hd', hi', hr, hv⟩

def PrimitiveShapeExclusion (k s : ℕ) : Prop :=
  ∀ u : List ℕ, u.length = k → u.sum = s → (∀ a ∈ u, 0 < a) →
    PrimitiveRotations u → 0 < cycleDenominator u → (cycleRoot u).den = 1 → cycleRoot u = 1

theorem root_eq_one_of_primitive_quotient_shapes (w : List ℕ)
    (hpos : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1)
    (hex : ∀ m : ℕ, 0 < m → m ∣ w.length.gcd w.sum →
      PrimitiveShapeExclusion (w.length / m) (w.sum / m)) : cycleRoot w = 1 := by
  obtain ⟨u, m, hf⟩ := exists_integral_primitive_factor w hpos hd hi
  have h := hex m hf.multiplicity_pos hf.toPrimitiveFactor.multiplicity_dvd_gcd u
    hf.toPrimitiveFactor.length_quotient.symm hf.toPrimitiveFactor.sum_quotient.symm
    hf.exponents_pos hf.primitive hf.denominator_pos hf.integral
  exact hf.root_eq.symm.trans h

theorem root_eq_one_of_proper_primitive_quotient_shapes (w : List ℕ)
    (hpos : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hnp : ¬PrimitiveRotations w)
    (hex : ∀ m : ℕ, 2 ≤ m → m ∣ w.length.gcd w.sum →
      PrimitiveShapeExclusion (w.length / m) (w.sum / m)) : cycleRoot w = 1 := by
  obtain ⟨u, m, hf⟩ := exists_integral_primitive_factor w hpos hd hi
  have hm0 := hf.multiplicity_pos
  have hm1 : m ≠ 1 := fun he => hnp (hf.toPrimitiveFactor.multiplicity_one_iff.mp he)
  have h := hex m (by omega) hf.toPrimitiveFactor.multiplicity_dvd_gcd u
    hf.toPrimitiveFactor.length_quotient.symm hf.toPrimitiveFactor.sum_quotient.symm
    hf.exponents_pos hf.primitive hf.denominator_pos hf.integral
  exact hf.root_eq.symm.trans h

theorem root_eq_one_of_nonprimitive_prime_gcd (w : List ℕ) (g : ℕ) (hg : g.Prime)
    (hgc : w.length.gcd w.sum = g) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hnp : ¬PrimitiveRotations w)
    (hex : PrimitiveShapeExclusion (w.length / g) (w.sum / g)) : cycleRoot w = 1 := by
  apply root_eq_one_of_proper_primitive_quotient_shapes w hpos hd hi hnp
  intro m hm hdiv
  rw [hgc] at hdiv
  rcases hg.eq_one_or_self_of_dvd m hdiv with he | he
  · omega
  · rwa [he]

theorem root_eq_one_nonprimitive_shape_6002_9514 (w : List ℕ)
    (hlen : w.length = 6002) (hsum : w.sum = 9514) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hnp : ¬PrimitiveRotations w) : cycleRoot w = 1 := by
  apply root_eq_one_of_nonprimitive_prime_gcd w 2 Nat.prime_two
    (by rw [hlen, hsum]; decide) hpos hd hi hnp
  intro u hul _ hupos _ hud hui
  have hu : u.length = 3001 := by simpa only [hlen] using hul
  exact DivisorPrimitiveReduction.root_eq_one_length_3001 u hu hupos hud hui

/-- A common divisor of length and sum does not force a word to be a power. -/
theorem noncoprime_primitive_example :
    PrimitiveRotations ([1, 2, 2, 3] : List ℕ) ∧
      ([1, 2, 2, 3] : List ℕ).length.gcd ([1, 2, 2, 3] : List ℕ).sum = 4 ∧
      0 < cycleDenominator [1, 2, 2, 3] := by
  constructor
  · unfold PrimitiveRotations Function.Injective
    decide
  · change Nat.gcd 4 8 = 4 ∧ (0 : ℤ) < 2 ^ 8 - 3 ^ 4
    decide

#print axioms word_eq_prefix_power
#print axioms exists_primitive_factor
#print axioms primitive_iff_powerPrimitive
#print axioms PrimitiveFactor.gcd_eq
#print axioms exists_integral_primitive_factor
#print axioms root_eq_one_of_primitive_quotient_shapes
#print axioms PrimitiveFactor.ordinary_return
#print axioms noncoprime_primitive_example
#print axioms root_eq_one_of_proper_primitive_quotient_shapes
#print axioms root_eq_one_nonprimitive_shape_6002_9514

end CollatzConjecture.PrimitiveWordFactorization
