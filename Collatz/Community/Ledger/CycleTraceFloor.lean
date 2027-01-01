import Collatz.Community.Ledger.CycleTraceBalance
import Collatz.Community.Ledger.UniformTraceFloor
import Collatz.Community.Ledger.HeightGapBasinFloor

/-!
# Cycle trace floor (critic-131 §6, corrected spine S2)

Prepared for the Principia Collatz project (@DreamingOfClouds, lean-58).
From the landed `CycleTraceBalance.cycle_balance` (C2) and
`UniformTraceFloor.unit_trace_floor`, with the odd-height bound of
`HeightGapBasinFloor.exists_height_basin_constant`:

* `cycle_root_floor_prod`: for any unit trace floor `c` and any `T`-cycle point `x₀ > 0`
  of period `L > 0`, `c · ∏_{i<L} factor(T^i x₀) ≤ rootValue x₀`
  (the even side parent `3x+1` of each odd step feeds `≥ c/(3x+1) = c(1 - factor x)`,
  and `1 - ∏ f ≤ ∑ (1 - f)`; no `3/4` loss).
* `cycle_root_floor_exp`: the same with `exp(-∑_{odd} 1/(3x_i))`.
* `exists_lap_cost_bound`: over a minimal lap of a cycle avoiding `1`,
  `∑_{odd x} 1/(3x) ≤ 17A/3` (the cycle minimum is a `collatzStep` permanent atom `≥ 5`).
* `cycle_trace_floor`: **∃ c* > 0, rootValue x ≥ c* at every point of every `T`-cycle**.
* `periodic_not_three_dvd`: no positive periodic point is divisible by 3.
* `finite_cycle_minima_of_TrP`, `finite_periodic_of_TrP`: the spine's `(Tr_P)`
  (`traceValue m ≤ ε m` for large permanent units) implies finitely many cycles,
  indeed finitely many periodic points.

No assertion of either open Collatz step.
-/

namespace CollatzConjecture.Ceiling.CycleTraceFloor
open Finset Filter Topology TaoDensity IntegerTritTrace CycleTraceBalance
open scoped Classical

lemma factor_eq (x : ℕ) : factor x = if Odd x then 3*(x:ℝ)/(3*x+1) else 1 := rfl

lemma factor_le_one (x : ℕ) : factor x ≤ 1 := by
  rw [factor_eq]; split_ifs
  · rw [div_le_one (by positivity)]; linarith
  · exact le_rfl

lemma one_sub_factor_odd {x : ℕ} (o : Odd x) : 1 - factor x = 1/(3*(x:ℝ)+1) := by
  rw [factor_eq, ite_eq_left o]; field_simp; ring

lemma one_sub_factor_even {x : ℕ} (o : ¬Odd x) : 1 - factor x = 0 := by
  rw [factor_eq, ite_eq_right o]; ring

lemma one_sub_prod_le (s : Finset ℕ) (a : ℕ → ℝ) (h0 : ∀ i ∈ s, 0 ≤ a i)
    (h1 : ∀ i ∈ s, a i ≤ 1) : 1 - ∏ i ∈ s, a i ≤ ∑ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj, sum_insert hj]
    have p0 : 0 ≤ ∏ i ∈ s, a i := prod_nonneg fun i m => h0 i (mem_insert_of_mem m)
    have p1 : ∏ i ∈ s, a i ≤ 1 :=
      prod_le_one₀ (fun i m => h0 i (mem_insert_of_mem m)) fun i m => h1 i (mem_insert_of_mem m)
    have := ih (fun i m => h0 i (mem_insert_of_mem m)) (fun i m => h1 i (mem_insert_of_mem m))
    have aj1 := h1 j (mem_insert_self j s)
    nlinarith [mul_nonneg (sub_nonneg.mpr aj1) (sub_nonneg.mpr p1)]

/-- The even side parent `2·T x = 3x+1` of `T x` feeds at least its own root value. -/
lemma side_ge {x : ℕ} (o : Odd x) : rootValue (2 * T x) ≤ sideInflow x (T x) := by
  have e : sideInflow x (T x) =
      ∑ y ∈ (range (2*T x+1)).erase x, pieceTo T factor rootValue (T x) y := rfl
  have t := T_odd o
  have m : 2 * T x ∈ (range (2*T x+1)).erase x :=
    mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
  have pe : ∀ y, pieceTo T factor rootValue (T x) y =
      if T y = T x then factor y * rootValue y else 0 := fun _ => rfl
  rw [e]
  refine le_trans ?_ (single_le_sum (fun y _ => ?_) m)
  · rw [pe, ite_eq_left (T_even _), even_factor, one_mul]
  · rw [pe]; split
    · exact mul_nonneg (factor_pos _).le (root_nonneg _)
    · exact le_rfl

/-- The unit trace floor, read as a root-value floor. -/
lemma root_floor {c : ℝ} (hc : ∀ y : ℕ, ¬3 ∣ y → c ≤ traceValue y) {y : ℕ} (u : ¬3 ∣ y)
    (p : 0 < y) : c / y ≤ rootValue y := by
  have h := hc y u
  have e : traceValue y = rootValue y * y := rfl
  rw [div_le_iff₀ (by exact_mod_cast p)]; linarith

/-- **Cycle trace floor, product form.** With `c` any unit trace floor
(`c ≤ traceValue y` for `3 ∤ y`), every point `x₀ > 0` of a `T`-cycle of length `L > 0`
satisfies `c · ∏_{i<L} factor(T^i x₀) ≤ rootValue x₀`. -/
theorem cycle_root_floor_prod {c : ℝ} (hc : ∀ y : ℕ, ¬3 ∣ y → c ≤ traceValue y)
    {x₀ L : ℕ} (cy : T^[L] x₀ = x₀) (h : 0 < x₀) (hL : 0 < L) :
    c * ∏ i ∈ range L, factor (T^[i] x₀) ≤ rootValue x₀ := by
  set f : ℕ → ℝ := fun i => factor (T^[i] x₀) with hf
  set P := ∏ i ∈ range L, f i with hP
  have f0 : ∀ i, 0 ≤ f i := fun i => (factor_pos _).le
  have f1 : ∀ i, f i ≤ 1 := fun i => factor_le_one _
  have P0 : 0 ≤ P := prod_nonneg fun i _ => f0 i
  -- P < 1
  have P1 : P < 1 := by
    by_cases ex : ∃ i ∈ range L, Odd (T^[i] x₀)
    · obtain ⟨i, hi, o⟩ := ex
      have lt : f i < 1 := by
        have := one_sub_factor_odd o
        have : 0 < 1/(3*((T^[i] x₀ : ℕ):ℝ)+1) := by positivity
        simp only [hf]; linarith
      have q : ∏ j ∈ (range L).erase i, f j ≤ 1 :=
        prod_le_one₀ (fun j _ => f0 j) fun j _ => f1 j
      rw [hP, ← mul_prod_erase _ _ hi]
      calc f i * ∏ j ∈ (range L).erase i, f j ≤ f i * 1 :=
            mul_le_mul_of_nonneg_left q (f0 i)
        _ < 1 := by rw [mul_one]; exact lt
    · push Not at ex
      have k : oddCount L x₀ = 0 := by
        have d : oddCount L x₀ = ((range L).filter (fun i => Odd (T^[i] x₀))).card := rfl
        rw [d, card_eq_zero, filter_eq_empty_iff]
        exact fun i hi => Nat.not_odd_iff_even.mpr (ex i hi)
      have := cycle_factor_prod cy h
      rw [k, pow_zero] at this
      rw [hP, hf, this]
      rw [div_lt_one (by positivity)]
      exact one_lt_pow₀ (by norm_num) hL.ne'
  -- the balance
  have bal := cycle_balance cy
  rw [← hP] at bal
  -- weights ≥ P
  have W : ∀ i ∈ range L, P ≤ ∏ j ∈ Ico (i+1) L, f j := fun i hi => by
    have hi' := mem_range.mp hi
    rw [hP, ← prod_range_mul_prod_Ico f (show i+1 ≤ L by omega)]
    have a : ∏ j ∈ range (i+1), f j ≤ 1 := prod_le_one₀ (fun j _ => f0 j) fun j _ => f1 j
    have b : 0 ≤ ∏ j ∈ Ico (i+1) L, f j := prod_nonneg fun j _ => f0 j
    nlinarith
  -- each side inflow ≥ c·(1 - f i)
  have S : ∀ i ∈ range L, c * (1 - f i) ≤ sideInflow (T^[i] x₀) (T^[i+1] x₀) := fun i _ => by
    rw [Function.iterate_succ_apply']
    by_cases o : Odd (T^[i] x₀)
    · simp only [hf]
      rw [one_sub_factor_odd o]
      have t := T_odd o
      have u : ¬3 ∣ 2 * T (T^[i] x₀) := by omega
      have r := root_floor hc u (by omega)
      have := side_ge o
      have e : ((2 * T (T^[i] x₀) : ℕ) : ℝ) = 3*((T^[i] x₀ : ℕ):ℝ)+1 := by
        exact_mod_cast t
      rw [e] at r
      rw [mul_one_div]; linarith
    · simp only [hf]; rw [one_sub_factor_even o, mul_zero]
      exact side_nonneg _ _
  have lower : c * P * (1 - P) ≤ rootValue x₀ * (1 - P) := by
    rw [bal]
    have s0 : 0 ≤ ∑ i ∈ range L, (1 - f i) := sum_nonneg fun i _ => sub_nonneg.mpr (f1 i)
    have s1 := one_sub_prod_le (range L) f (fun i _ => f0 i) (fun i _ => f1 i)
    rw [← hP] at s1
    -- c may be negative a priori; split
    rcases le_or_gt c 0 with hc0 | hc0
    · have : c * P * (1 - P) ≤ 0 := by
        have : 0 ≤ P * (1 - P) := mul_nonneg P0 (by linarith)
        nlinarith
      exact this.trans (sum_nonneg fun i _ => mul_nonneg
        (prod_nonneg fun j _ => f0 j) (side_nonneg _ _))
    calc c * P * (1 - P) ≤ c * P * ∑ i ∈ range L, (1 - f i) :=
          mul_le_mul_of_nonneg_left s1 (by positivity)
      _ = ∑ i ∈ range L, P * (c * (1 - f i)) := by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i ∈ range L, (∏ j ∈ Ico (i+1) L, f j) * sideInflow (T^[i] x₀) (T^[i+1] x₀) := by
          refine sum_le_sum fun i hi => ?_
          have s := S i hi
          have w := W i hi
          have n1 : 0 ≤ c * (1 - f i) := mul_nonneg hc0.le (sub_nonneg.mpr (f1 i))
          calc P * (c * (1 - f i)) ≤ (∏ j ∈ Ico (i+1) L, f j) * (c * (1 - f i)) :=
                mul_le_mul_of_nonneg_right w n1
            _ ≤ _ := mul_le_mul_of_nonneg_left s (prod_nonneg fun j _ => f0 j)
  have : 0 < 1 - P := by linarith
  nlinarith


/-- The odd-step cost `g x = 1/(3x)` at odd `x`, `0` at even `x`. -/
noncomputable def oddCost (x : ℕ) : ℝ := if Odd x then 1 / (3 * (x:ℝ)) else 0

lemma exp_neg_oddCost_le {x : ℕ} (h : 0 < x) : Real.exp (-oddCost x) ≤ factor x := by
  unfold oddCost
  rw [factor_eq]
  split_ifs with o
  · have hx : (0:ℝ) < x := by exact_mod_cast h
    have e : 3*(x:ℝ)/(3*x+1) = (1/(3*(x:ℝ)) + 1)⁻¹ := by field_simp; ring
    rw [e, Real.exp_neg]
    exact inv_anti₀ (by positivity) (Real.add_one_le_exp _)
  · simp

/-- **Cycle trace floor, exponential form.** -/
theorem cycle_root_floor_exp {c : ℝ} (hc : ∀ y : ℕ, ¬3 ∣ y → c ≤ traceValue y) (c0 : 0 ≤ c)
    {x₀ L : ℕ} (cy : T^[L] x₀ = x₀) (h : 0 < x₀) (hL : 0 < L) :
    c * Real.exp (-∑ i ∈ range L, oddCost (T^[i] x₀)) ≤ rootValue x₀ := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ c0) (cycle_root_floor_prod hc cy h hL)
  rw [← sum_neg_distrib, Real.exp_sum]
  gcongr with i hi
  exact exp_neg_oddCost_le (pos_iter h i)

/-! ### From `T` to `collatzStep` -/

lemma cs_eq (y : ℕ) : collatzStep y = if Even y then y / 2 else 3 * y + 1 := rfl

lemma T_eq_half {y : ℕ} (e : Even y) : T y = y / 2 := by
  obtain ⟨r, rfl⟩ := e; rw [← two_mul, T_even]; omega

lemma cs_even {y : ℕ} (e : Even y) : collatzStep y = T y := by
  rw [cs_eq, if_pos e, T_eq_half e]

lemma cs_odd {y : ℕ} (o : Odd y) : collatzStep y = 3 * y + 1 :=
  by rw [cs_eq, if_neg (Nat.not_even_iff_odd.mpr o)]

lemma cs_odd_two {y : ℕ} (o : Odd y) : collatzStep (3 * y + 1) = T y := by
  have t := T_odd o
  have e : Even (3 * y + 1) := by obtain ⟨r, rfl⟩ := o; exact ⟨3*r+2, by ring⟩
  rw [cs_eq, if_pos e]; omega

lemma reach (y : ℕ) (j : ℕ) : ∃ k, j ≤ k ∧ collatzStep^[k] y = T^[j] y := by
  induction j with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ j ih =>
    obtain ⟨k, hk, e⟩ := ih
    rw [Function.iterate_succ_apply']
    rcases Nat.even_or_odd (T^[j] y) with ev | o
    · exact ⟨k+1, by omega, by rw [Function.iterate_succ_apply', e, cs_even ev]⟩
    · exact ⟨k+2, by omega, by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e, cs_odd o, cs_odd_two o]⟩

lemma orbit_cases (y : ℕ) (i : ℕ) : ∃ j, collatzStep^[i] y = T^[j] y ∨
    (Odd (T^[j] y) ∧ collatzStep^[i] y = 3 * T^[j] y + 1) := by
  induction i with
  | zero => exact ⟨0, Or.inl rfl⟩
  | succ i ih =>
    obtain ⟨j, e | ⟨o, e⟩⟩ := ih
    · rcases Nat.even_or_odd (T^[j] y) with ev | o
      · exact ⟨j+1, Or.inl (by rw [Function.iterate_succ_apply', e, cs_even ev,
          Function.iterate_succ_apply'])⟩
      · exact ⟨j, Or.inr ⟨o, by rw [Function.iterate_succ_apply', e, cs_odd o]⟩⟩
    · exact ⟨j+1, Or.inl (by rw [Function.iterate_succ_apply', e, cs_odd_two o,
        Function.iterate_succ_apply'])⟩

/-! ### Uniform bound on the odd cost of a minimal lap -/

lemma liminf_fraction_le_one (P : ℕ → Prop) :
    liminf (positiveStartsFraction P) atTop ≤ 1 := by
  refine liminf_le_of_frequently_le (Frequently.of_forall fun N =>
    PermanentAtomMassFloor.fraction_le_one P N) ?_
  refine ⟨0, eventually_map.mpr (Eventually.of_forall fun N => ?_)⟩
  have e : positiveStartsFraction P N =
      (((range N).filter fun j => P (j + 1)).card : ℝ) / N := rfl
  rw [e]; positivity

/-- Values of `T^[n] 1` lie in `{1,2}`. -/
lemma one_orbit (n : ℕ) : T^[n] 1 = 1 ∨ T^[n] 1 = 2 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with e | e <;> rw [e]
    · right; have := T_odd (show Odd 1 by decide); omega
    · left; exact T_even 1

/-- The uniform odd-cost bound: there is `Λ` with `∑_{i<p} oddCost (T^i x₀) ≤ Λ` for every
point `x₀ > 0` of a `T`-cycle avoiding `1`, where `p` is the minimal period. -/
theorem exists_lap_cost_bound : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ x₀ : ℕ, 0 < x₀ →
    x₀ ∈ Function.periodicPts T → (∀ j, T^[j] x₀ ≠ 1) →
    ∑ i ∈ range (Function.minimalPeriod T x₀), oddCost (T^[i] x₀) ≤ Λ := by
  obtain ⟨A, A0, hA⟩ := HeightGapBasinFloor.exists_height_basin_constant
  refine ⟨17 * A / 3, by positivity, fun x₀ h per one => ?_⟩
  set L := Function.minimalPeriod T x₀ with hLdef
  have hL : 0 < L := Function.minimalPeriod_pos_of_mem_periodicPts per
  have cy : T^[L] x₀ = x₀ := Function.isPeriodicPt_minimalPeriod T x₀
  set O := (range L).image fun i => T^[i] x₀ with hO
  have One : O.Nonempty := (nonempty_range_iff.mpr hL.ne').image _
  set m := O.min' One with hm
  obtain ⟨i₀, hi₀, mi⟩ := mem_image.mp (O.min'_mem One)
  rw [← hm] at mi
  have le_all : ∀ j, m ≤ T^[j] x₀ := fun j => by
    rw [← Function.iterate_mod_minimalPeriod_eq]
    exact O.min'_le _ (mem_image.mpr ⟨_, mem_range.mpr (Nat.mod_lt _ hL), rfl⟩)
  have back : T^[L - i₀] m = x₀ := by
    rw [← mi, ← Function.iterate_add_apply, Nat.sub_add_cancel (mem_range.mp hi₀).le, cy]
  have perm : ∀ j, m ≤ T^[j] m := fun j => by
    have := le_all (j + i₀); rwa [Function.iterate_add_apply, mi] at this
  have mcy : T^[L] m = m := by
    rw [← mi]; exact (Function.isPeriodicPt_minimalPeriod T x₀).apply_iterate i₀
  have m0 : 0 < m := by rw [← mi]; exact pos_iter h _
  -- m ≥ 5
  have one' : ∀ j, T^[j] m ≠ 1 := fun j => by
    rw [← mi, ← Function.iterate_add_apply]; exact one _
  have m5 : 5 ≤ m := by
    by_contra lt
    interval_cases m
    · exact one' 0 rfl
    · exact one' 1 (by decide)
    · have : T^[4] 3 = 2 := by decide
      have := perm 4; omega
    · exact one' 2 (by decide)
  -- collatzStep period and permanence
  obtain ⟨k, hk, ek⟩ := reach m L
  rw [mcy] at ek
  have k0 : 0 < k := by omega
  have hp : PermanentAtomMassFloor.PermanentAtom m := fun i => by
    obtain ⟨j, e | ⟨_, e⟩⟩ := orbit_cases m i
    · rw [e]; exact perm j
    · rw [e]; have := perm j; omega
  -- the odd lap points lie in `oddCycle m k`
  have sub : O.filter Odd ⊆ HeightGapBasinFloor.oddCycle m k := fun x hx => by
    obtain ⟨hxO, ox⟩ := mem_filter.mp hx
    obtain ⟨j, -, rfl⟩ := mem_image.mp hxO
    have e : T^[j] x₀ = T^[j + (L - i₀)] m := by rw [Function.iterate_add_apply, back]
    obtain ⟨k', -, ek'⟩ := reach m (j + (L - i₀))
    have pk : Function.IsPeriodicPt collatzStep k m := ek
    have d : HeightGapBasinFloor.oddCycle m k =
        ((range k).image fun i => collatzStep^[i] m).filter Odd := rfl
    rw [d, mem_filter, mem_image]
    exact ⟨⟨k' % k, mem_range.mpr (Nat.mod_lt _ k0), by rw [pk.iterate_mod_apply, ek', e]⟩, ox⟩
  -- the cost as a sum over distinct odd points
  have inj : Set.InjOn (fun i => T^[i] x₀) (range L : Set ℕ) := by
    intro a ha b hb e
    exact Function.iterate_injOn_Iio_minimalPeriod (by simpa using ha) (by simpa using hb) e
  have cost : ∑ i ∈ range L, oddCost (T^[i] x₀) = (∑ x ∈ O.filter Odd, (1:ℝ) / x) / 3 := by
    rw [← sum_image (f := oddCost) inj, ← hO, sum_div, sum_filter]
    exact sum_congr rfl fun x _ => by unfold oddCost; split_ifs <;> field_simp
  have bound := hA m k k0 ek hp m5
  have le1 := liminf_fraction_le_one (PermanentAtomMassFloor.OrbitMinIs m)
  have s1 : ∑ x ∈ O.filter Odd, (1:ℝ) / x ≤ ∑ x ∈ HeightGapBasinFloor.oddCycle m k, (1:ℝ) / x :=
    sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity
  have s2 : ∑ x ∈ HeightGapBasinFloor.oddCycle m k, (1:ℝ) / x ≤ 17 * A := by
    have := bound.trans le1
    rwa [div_le_one (by positivity)] at this
  rw [cost]; linarith

/-- No positive `T`-periodic point is divisible by `3`. -/
theorem periodic_not_three_dvd {m L : ℕ} (m0 : 0 < m) (hL : 0 < L) (cy : T^[L] m = m) :
    ¬3 ∣ m := by
  intro d
  have key : ∀ k, k ≤ L → T^[L - k] m = 2^k * m := by
    intro k
    induction k with
    | zero => intro _; simpa using cy
    | succ k ih =>
      intro hk
      have e := ih (by omega)
      set q := T^[L - (k+1)] m with hq
      have tq : T q = 2^k * m := by
        rw [hq, ← e, ← Function.iterate_succ_apply' T (L - (k+1)) m,
          show (L - (k+1)).succ = L - k by omega]
      have d' : 3 ∣ T q := tq ▸ dvd_mul_of_dvd_right d _
      rcases Nat.even_or_odd q with ev | o
      · obtain ⟨r, hr⟩ := ev
        have : T q = r := by rw [hr, ← two_mul, T_even]
        rw [pow_succ, mul_comm (2^k) 2, mul_assoc, ← tq]; omega
      · have := T_odd o; omega
  have := key L le_rfl
  rw [Nat.sub_self, Function.iterate_zero, id] at this
  have : 2 ≤ 2^L := Nat.le_self_pow hL.ne' 2
  nlinarith

/-- **Cycle trace floor (absolute).** There is an absolute `c* > 0` such that
`rootValue x ≥ c*` at every point `x > 0` of every `T`-cycle (trivial or not). -/
theorem cycle_trace_floor : ∃ cstar : ℝ, 0 < cstar ∧ ∀ x L : ℕ, 0 < x → 0 < L →
    T^[L] x = x → cstar ≤ rootValue x := by
  obtain ⟨c, c0, hc⟩ := UniformTraceFloor.unit_trace_floor
  obtain ⟨Λ, Λ0, hΛ⟩ := exists_lap_cost_bound
  refine ⟨min (c * Real.exp (-Λ)) (c / 2), lt_min (by positivity) (by positivity),
    fun x L h hL cy => ?_⟩
  have per : x ∈ Function.periodicPts T := ⟨L, hL, cy⟩
  by_cases one : ∀ j, T^[j] x ≠ 1
  · refine (min_le_left _ _).trans (le_trans ?_ (cycle_root_floor_exp hc c0.le
      (Function.isPeriodicPt_minimalPeriod T x) h (Function.minimalPeriod_pos_of_mem_periodicPts per)))
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (hΛ x h per one))) c0.le
  · push Not at one
    obtain ⟨j, hj⟩ := one
    have back : T^[L * j - j] 1 = x := by
      rw [← hj, ← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left j hL)]
      exact (show Function.IsPeriodicPt T L x from cy).mul_const j
    refine (min_le_right _ _).trans ?_
    rcases one_orbit (L * j - j) with e | e <;> rw [e] at back <;> subst back
    · have := root_floor hc (y := 1) (by decide) one_pos
      simp only [Nat.cast_one, div_one] at this; linarith
    · exact_mod_cast root_floor hc (y := 2) (by decide) two_pos

/-- **(Tr_P) ⇒ finitely many cycles.** If `traceValue m = o(m)` along permanent units
(the spine's `(Tr_P)`), the set of cycle minima is finite. -/
theorem finite_cycle_minima_of_TrP
    (tr : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, (∀ j, m ≤ T^[j] m) → ¬3 ∣ m → traceValue m ≤ ε * m) :
    {m : ℕ | 0 < m ∧ (∃ L, 0 < L ∧ T^[L] m = m) ∧ ∀ j, m ≤ T^[j] m}.Finite := by
  obtain ⟨cs, cs0, hcs⟩ := cycle_trace_floor
  obtain ⟨N, hN⟩ := tr (cs / 2) (by positivity)
  refine (Set.finite_Iio N).subset fun m ⟨m0, ⟨L, hL, cy⟩, perm⟩ => ?_
  by_contra hm
  have hm' : N ≤ m := not_lt.mp hm
  have t := hN m hm' perm (periodic_not_three_dvd m0 hL cy)
  have r := hcs m L m0 hL cy
  have e : traceValue m = rootValue m * m := rfl
  have mpos : (0:ℝ) < m := by exact_mod_cast m0
  rw [e] at t
  nlinarith

/-- **(Tr_P) ⇒ finitely many periodic points.** -/
theorem finite_periodic_of_TrP
    (tr : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, (∀ j, m ≤ T^[j] m) → ¬3 ∣ m → traceValue m ≤ ε * m) :
    {x : ℕ | 0 < x ∧ x ∈ Function.periodicPts T}.Finite := by
  set M := {m : ℕ | 0 < m ∧ (∃ L, 0 < L ∧ T^[L] m = m) ∧ ∀ j, m ≤ T^[j] m}
  have hM : M.Finite := finite_cycle_minima_of_TrP tr
  refine (hM.biUnion fun m _ =>
    ((range (Function.minimalPeriod T m)).image fun j => T^[j] m).finite_toSet).subset ?_
  rintro x ⟨x0, per⟩
  set L := Function.minimalPeriod T x
  have hL : 0 < L := Function.minimalPeriod_pos_of_mem_periodicPts per
  have cy : T^[L] x = x := Function.isPeriodicPt_minimalPeriod T x
  set O := (range L).image fun i => T^[i] x with hO
  have One : O.Nonempty := (nonempty_range_iff.mpr hL.ne').image _
  obtain ⟨i₀, hi₀, mi⟩ := mem_image.mp (O.min'_mem One)
  have le_all : ∀ j, O.min' One ≤ T^[j] x := fun j => by
    rw [← Function.iterate_mod_minimalPeriod_eq]
    exact O.min'_le _ (mem_image.mpr ⟨_, mem_range.mpr (Nat.mod_lt _ hL), rfl⟩)
  refine Set.mem_biUnion (x := O.min' One) ⟨?_, ⟨L, hL, ?_⟩, fun j => ?_⟩ ?_
  · rw [← mi]; exact pos_iter x0 _
  · rw [← mi]; exact (Function.isPeriodicPt_minimalPeriod T x).apply_iterate i₀
  · have := le_all (j + i₀); rwa [Function.iterate_add_apply, mi] at this
  · have back : T^[L - i₀] (O.min' One) = x := by
      rw [← mi, ← Function.iterate_add_apply, Nat.sub_add_cancel (mem_range.mp hi₀).le, cy]
    rw [coe_image]
    refine ⟨(L - i₀) % Function.minimalPeriod T (O.min' One), mem_range.mpr
      (Nat.mod_lt _ ?_), ?_⟩
    · exact Function.minimalPeriod_pos_of_mem_periodicPts
        ⟨L, hL, by rw [← mi]; exact (Function.isPeriodicPt_minimalPeriod T x).apply_iterate i₀⟩
    · simp only; rw [Function.iterate_mod_minimalPeriod_eq, back]

end CollatzConjecture.Ceiling.CycleTraceFloor

#print axioms CollatzConjecture.Ceiling.CycleTraceFloor.cycle_root_floor_prod

#print axioms CollatzConjecture.Ceiling.CycleTraceFloor.cycle_root_floor_exp
#print axioms CollatzConjecture.Ceiling.CycleTraceFloor.exists_lap_cost_bound
#print axioms CollatzConjecture.Ceiling.CycleTraceFloor.periodic_not_three_dvd
#print axioms CollatzConjecture.Ceiling.CycleTraceFloor.cycle_trace_floor
#print axioms CollatzConjecture.Ceiling.CycleTraceFloor.finite_cycle_minima_of_TrP
#print axioms CollatzConjecture.Ceiling.CycleTraceFloor.finite_periodic_of_TrP
