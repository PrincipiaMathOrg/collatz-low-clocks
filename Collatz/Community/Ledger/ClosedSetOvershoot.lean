import Collatz.Community.Ledger.HeightGapBasinFloor

/-!
# Closed-set overshoot (overshoot.md Theorem O, critic-140 confirmed)

Let `h : ℕ → Prop` be closed under the Collatz step: `h (collatzStep n) ↔ h n` (a union of
components: the non-reach set, a cycle basin, a divergent component, …). Let
`p = liminf positiveStartsFraction h` be its lower density, and `A, w` as in the landed
`uniform_cells` (`CellConstant A w`).

* **Lemma O1** (`units_le`, backward closure only). For every `R`,
  `#{a ≤ R : a odd, 3 ∤ a, h a} ≤ A·R·p`. The landing cells `{x : firstOddLanding R x = some a}`
  for such `a` are disjoint fibres of one function, lie in `h`, and each has density
  `w R a ≥ 1/(A R)`; `cells_le` is the sharper `Σ_a w R a ≤ p`.
* **Lemma O2 + evens** (`count_le`, forward closure only). If `#units(h) ∩ [1,y] ≤ K·y` for all
  `y`, then `#h ∩ [1,x] ≤ 10·K·x` for all `x`. Odd multiples `u` of `3` are charged to the unit
  `(3u+1)/2 ∈ h`, evens `n` to `n/2 ∈ h`.
* **Theorem O, counting form** (`closed_count_le`, `closed_upper_le`):
  `#h ∩ [1,x] ≤ 10·A·p·x` for all `x`, hence `d̄(h) ≤ 10·A·d̲(h)`; packaged with the landed
  constant in `exists_closed_overshoot`. `octave_le`: `Σ_{n ∈ h, 2^t ≤ n ≤ 2^(t+1)} 1/n ≤ 20·A·p`.
* **Monotonicity** (eff-cells §2): `landing_mono` (`cell_{R'}(a) ⊆ cell_R(a)` for
  `a ≤ R ≤ R'`) and `w_mono` (`w R' a ≤ w R a`).
-/

namespace CollatzConjecture.Ceiling.ClosedSetOvershoot

open Filter Topology Function
open CollatzConjecture.Ceiling.UniformLandingFloor
open CollatzConjecture.Ceiling.PermanentAtomMassFloor
open CollatzConjecture.Ceiling.HeightGapBasinFloor

lemma step_even_eq {x : ℕ} (h : Even x) : collatzStep x = x / 2 := by
  have e : collatzStep x = if Even x then x / 2 else 3 * x + 1 := rfl
  rw [e, ite_eq_left h]

lemma step_odd_eq {x : ℕ} (h : Odd x) : collatzStep x = 3 * x + 1 := by
  have e : collatzStep x = if Even x then x / 2 else 3 * x + 1 := rfl
  rw [e, ite_eq_right (Nat.not_even_iff_odd.mpr h)]

/-! ## Counting functions -/

/-- `#{n ∈ [1,y] : P n}`. -/
noncomputable def cnt (P : ℕ → Prop) (y : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 y).filter P).card

/-- The odd units of `h`. -/
def OddUnit (h : ℕ → Prop) (a : ℕ) : Prop := Odd a ∧ ¬3 ∣ a ∧ h a

lemma cnt_le_of_injOn {P Q : ℕ → Prop} {x y : ℕ} (f : ℕ → ℕ)
    (hf : ∀ n, 1 ≤ n → n ≤ x → P n → 1 ≤ f n ∧ f n ≤ y ∧ Q (f n))
    (hi : ∀ n m, 1 ≤ n → n ≤ x → P n → 1 ≤ m → m ≤ x → P m → f n = f m → n = m) :
    cnt P x ≤ cnt Q y := by
  classical
  unfold cnt
  apply Finset.card_le_card_of_injOn f
  · intro n hn
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hn ⊢
    obtain ⟨a, b, c⟩ := hf n hn.1.1 hn.1.2 hn.2
    exact ⟨⟨a, b⟩, c⟩
  · intro n hn m hm e
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hn hm
    exact hi n m hn.1.1 hn.1.2 hn.2 hm.1.1 hm.1.2 hm.2 e

lemma cnt_split (P Q : ℕ → Prop) (y : ℕ) :
    cnt P y = cnt (fun n => P n ∧ Q n) y + cnt (fun n => P n ∧ ¬Q n) y := by
  classical
  unfold cnt
  rw [← Finset.card_filter_add_card_filter_not (s := (Finset.Icc 1 y).filter P) Q, Finset.filter_filter,
    Finset.filter_filter]
  congr 1 <;> convert rfl

lemma cnt_zero (P : ℕ → Prop) : cnt P 0 = 0 := by
  classical
  unfold cnt
  simp

/-- `positiveStartsFraction` is `cnt / N`. -/
lemma fraction_eq (P : ℕ → Prop) (N : ℕ) :
    positiveStartsFraction P N = (cnt P N : ℝ) / N := by
  classical
  have e : positiveStartsFraction P N =
      (((Finset.range N).filter fun j => P (j + 1)).card : ℝ) / N := rfl
  rw [e]
  congr 2
  unfold cnt
  apply Finset.card_nbij' (· + 1) (· - 1)
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_range, Finset.mem_Icc, Set.mem_ofPred_eq] at hj ⊢
    exact ⟨⟨by omega, by omega⟩, hj.2⟩
  · intro n hn
    simp only [Finset.coe_filter, Finset.mem_range, Finset.mem_Icc, Set.mem_ofPred_eq] at hn ⊢
    refine ⟨by omega, ?_⟩
    rw [Nat.sub_add_cancel hn.1.1]; exact hn.2
  · intro j _; simp
  · intro n hn
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hn
    simp only; omega

/-! ## Lemma O1: units floor at every scale (backward closure) -/

lemma mem_of_reach {h : ℕ → Prop} (hb : ∀ n, h (collatzStep n) → h n) {a x : ℕ}
    (hr : reachesTarget a x) (ha : h a) : h x := by
  obtain ⟨i, hi⟩ := hr
  subst hi
  induction i generalizing x with
  | zero => exact ha
  | succ i ih => exact hb x (ih (x := collatzStep x) (by rwa [iterate_succ_apply] at ha))

open Classical in
/-- The sharp form: the landing cells of the units of `h` below `R` have total mass at most
`d̲(h)`. -/
theorem cells_le {A : ℝ} {w : ℕ → ℕ → ℝ} (hA : CellConstant A w) {h : ℕ → Prop}
    (hb : ∀ n, h (collatzStep n) → h n) (R : ℕ) :
    (∑ a ∈ (Finset.Icc 1 R).filter (OddUnit h), w R a) ≤
      liminf (positiveStartsFraction h) atTop := by
  classical
  obtain ⟨-, hw⟩ := hA
  have t : Tendsto (fun N => ∑ a ∈ (Finset.Icc 1 R).filter (OddUnit h), positiveStartsFraction
      (fun x => firstOddLanding R x = some a) N) atTop
      (𝓝 (∑ a ∈ (Finset.Icc 1 R).filter (OddUnit h), w R a)) :=
    tendsto_finsetSum _ fun a _ => (hw R a).1
  rw [← t.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun N => sum_fraction_le _ _ _ ?_ ?_ N)
    t.isBoundedUnder_ge (isCoboundedUnder_ge_of_le atTop fun N => fraction_le_one _ N)
  · intro a ha x hx
    rw [Finset.mem_filter] at ha
    exact mem_of_reach hb (firstOddLanding_some_spec hx).2.2 ha.2.2.2
  · intro a _ b _ x ha hb'
    rw [ha] at hb'
    exact Option.some.inj hb'

/-- **Lemma O1.** `#{a ≤ R : a odd, 3 ∤ a, h a} ≤ A·R·d̲(h)` for every `R`. -/
theorem units_le {A : ℝ} {w : ℕ → ℕ → ℝ} (hA : CellConstant A w) {h : ℕ → Prop}
    (hb : ∀ n, h (collatzStep n) → h n) (R : ℕ) :
    (cnt (OddUnit h) R : ℝ) ≤ A * R * liminf (positiveStartsFraction h) atTop := by
  classical
  have key := cells_le hA hb R
  have Apos := hA.1
  rcases Nat.eq_zero_or_pos R with h0 | hR
  · subst h0; simp [cnt_zero]
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hAR : 0 < A * R := by positivity
  have each : ∀ a ∈ (Finset.Icc 1 R).filter (OddUnit h), 1 / (A * R) ≤ w R a := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha
    have := (hA.2 R a).2.2 ha.2.1 ha.2.2.1 ha.1.2
    rw [div_le_iff₀ hAR]; linarith
  have hs := Finset.card_nsmul_le_sum _ _ _ each
  rw [nsmul_eq_mul] at hs
  have hc : (cnt (OddUnit h) R : ℝ) = ((Finset.Icc 1 R).filter (OddUnit h)).card := rfl
  rw [hc]
  have := hs.trans key
  rw [mul_one_div, div_le_iff₀ hAR] at this
  linarith

/-! ## Lemma O2 and evens: counting (forward closure) -/

lemma K_nonneg {h : ℕ → Prop} {K : ℝ} (hU : ∀ y : ℕ, (cnt (OddUnit h) y : ℝ) ≤ K * y) : 0 ≤ K := by
  have := hU 1
  rw [Nat.cast_one, mul_one] at this
  exact le_trans (Nat.cast_nonneg _) this

section Count

variable {h : ℕ → Prop} (hf : ∀ n, h n → h (collatzStep n)) {K : ℝ}
include hf

lemma half_mem {n : ℕ} (hn : h n) (he : Even n) : h (n / 2) := by
  rw [← step_even_eq he]; exact hf n hn

/-- Non-multiples of 3: `W(y) ≤ 2K·y`. -/
lemma nonmult_le (hU : ∀ y : ℕ, (cnt (OddUnit h) y : ℝ) ≤ K * y) (y : ℕ) :
    (cnt (fun n => h n ∧ ¬3 ∣ n) y : ℝ) ≤ 2 * K * y := by
  have K0 : 0 ≤ K := K_nonneg hU
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    rw [cnt_split _ Odd y]
    have h1 : cnt (fun n => (h n ∧ ¬3 ∣ n) ∧ Odd n) y ≤ cnt (OddUnit h) y :=
      cnt_le_of_injOn id (fun n h1 h2 hp => ⟨h1, h2, hp.2, hp.1.2, hp.1.1⟩)
        (fun _ _ _ _ _ _ _ _ e => e)
    have h2 : cnt (fun n => (h n ∧ ¬3 ∣ n) ∧ ¬Odd n) y ≤ cnt (fun n => h n ∧ ¬3 ∣ n) (y / 2) := by
      refine cnt_le_of_injOn (· / 2) (fun n h1 h2 hp => ?_) (fun n m _ _ hn _ _ hm e => ?_)
      · have he := Nat.not_odd_iff_even.mp hp.2
        obtain ⟨k, hk⟩ := he
        refine ⟨by omega, by omega, half_mem hf hp.1.1 ⟨k, hk⟩, by omega⟩
      · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hn.2
        obtain ⟨l, hl⟩ := Nat.not_odd_iff_even.mp hm.2
        omega
    rcases Nat.eq_zero_or_pos y with h0 | hy
    · subst h0; simp [cnt_zero]
    have ih' := ih (y / 2) (by omega)
    have hd : ((y / 2 : ℕ) : ℝ) ≤ (y : ℝ) / 2 := Nat.cast_div_le
    have c1 : (cnt (fun n => (h n ∧ ¬3 ∣ n) ∧ Odd n) y : ℝ) ≤ cnt (OddUnit h) y := by
      exact_mod_cast h1
    have c2 : (cnt (fun n => (h n ∧ ¬3 ∣ n) ∧ ¬Odd n) y : ℝ) ≤
        cnt (fun n => h n ∧ ¬3 ∣ n) (y / 2) := by exact_mod_cast h2
    push_cast
    nlinarith [hU y, mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ 2 * K)]

/-- **Lemma O2.** Odd elements: `O(x) ≤ 5K·x`. -/
lemma odd_le (hU : ∀ y : ℕ, (cnt (OddUnit h) y : ℝ) ≤ K * y) (x : ℕ) :
    (cnt (fun n => h n ∧ Odd n) x : ℝ) ≤ 5 * K * x := by
  have K0 : 0 ≤ K := K_nonneg hU
  rcases Nat.eq_zero_or_pos x with h0 | hx
  · subst h0; simp [cnt_zero]
  rw [cnt_split _ (fun n => 3 ∣ n) x]
  have h1 : cnt (fun n => (h n ∧ Odd n) ∧ ¬3 ∣ n) x ≤ cnt (OddUnit h) x :=
    cnt_le_of_injOn id (fun n h1 h2 hp => ⟨h1, h2, hp.1.2, hp.2, hp.1.1⟩)
      (fun _ _ _ _ _ _ _ _ e => e)
  have h2 : cnt (fun n => (h n ∧ Odd n) ∧ 3 ∣ n) x ≤
      cnt (fun n => h n ∧ ¬3 ∣ n) ((3 * x + 1) / 2) := by
    refine cnt_le_of_injOn (fun u => (3 * u + 1) / 2) (fun u h1 h2 hp => ?_)
      (fun u v _ _ _ _ _ _ e => ?_)
    · obtain ⟨⟨hu, ⟨k, hk⟩⟩, hd⟩ := hp
      have h3 : h (3 * u + 1) := by rw [← step_odd_eq ⟨k, hk⟩]; exact hf u hu
      have h4 := half_mem hf h3 ⟨3 * k + 2, by omega⟩
      refine ⟨by omega, by omega, h4, by omega⟩
    · omega
  have hd : (((3 * x + 1) / 2 : ℕ) : ℝ) ≤ ((3 * x + 1 : ℕ) : ℝ) / 2 := Nat.cast_div_le
  have w := nonmult_le hf hU ((3 * x + 1) / 2)
  have c1 : (cnt (fun n => (h n ∧ Odd n) ∧ ¬3 ∣ n) x : ℝ) ≤ cnt (OddUnit h) x := by
    exact_mod_cast h1
  have c2 : (cnt (fun n => (h n ∧ Odd n) ∧ 3 ∣ n) x : ℝ) ≤
      cnt (fun n => h n ∧ ¬3 ∣ n) ((3 * x + 1) / 2) := by exact_mod_cast h2
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  push_cast at hd ⊢
  nlinarith [hU x, mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ 2 * K)]

/-- **Counting step.** If `#units(h) ∩ [1,y] ≤ K·y` for all `y`, then `#h ∩ [1,x] ≤ 10K·x`. -/
theorem count_le (hU : ∀ y : ℕ, (cnt (OddUnit h) y : ℝ) ≤ K * y) (x : ℕ) :
    (cnt h x : ℝ) ≤ 10 * K * x := by
  have K0 : 0 ≤ K := K_nonneg hU
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rcases Nat.eq_zero_or_pos x with h0 | hx
    · subst h0; simp [cnt_zero]
    rw [cnt_split _ Odd x]
    have h2 : cnt (fun n => h n ∧ ¬Odd n) x ≤ cnt h (x / 2) := by
      refine cnt_le_of_injOn (· / 2) (fun n h1 h2 hp => ?_) (fun n m _ _ hn _ _ hm e => ?_)
      · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hp.2
        exact ⟨by omega, by omega, half_mem hf hp.1 ⟨k, hk⟩⟩
      · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hn.2
        obtain ⟨l, hl⟩ := Nat.not_odd_iff_even.mp hm.2
        omega
    have ih' := ih (x / 2) (by omega)
    have hd : ((x / 2 : ℕ) : ℝ) ≤ (x : ℝ) / 2 := Nat.cast_div_le
    have c2 : (cnt (fun n => h n ∧ ¬Odd n) x : ℝ) ≤ cnt h (x / 2) := by exact_mod_cast h2
    push_cast
    nlinarith [odd_le hf hU x, mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ 10 * K)]

end Count

/-! ## Theorem O (counting form) -/

section Closed

variable {A : ℝ} {w : ℕ → ℕ → ℝ} (hA : CellConstant A w) {h : ℕ → Prop}
  (hc : ∀ n, h (collatzStep n) ↔ h n)
include hA hc

/-- **Theorem O, counting form.** `#h ∩ [1,x] ≤ 10·A·d̲(h)·x` for every `x`. -/
theorem closed_count_le (x : ℕ) :
    (cnt h x : ℝ) ≤ 10 * (A * liminf (positiveStartsFraction h) atTop) * x :=
  count_le (fun n hn => (hc n).mpr hn)
    (fun y => by have := units_le hA (fun n => (hc n).mp) y; linarith) x

/-- The upper density is at most `10·A` times the lower density. -/
theorem closed_upper_le :
    limsup (positiveStartsFraction h) atTop ≤
      10 * A * liminf (positiveStartsFraction h) atTop := by
  refine limsup_le_of_le (isCoboundedUnder_le_of_le atTop (x := 0) fun N => ?_) ?_
  · exact (show (0 : ℝ) ≤ positiveStartsFraction h N by
      rw [fraction_eq]; positivity)
  · refine Eventually.of_forall fun N => ?_
    rw [fraction_eq]
    rcases Nat.eq_zero_or_pos N with h0 | hN
    · subst h0
      simp only [Nat.cast_zero, div_zero]
      have : 0 ≤ liminf (positiveStartsFraction h) atTop := by
        have := cells_le hA (fun n => (hc n).mp) 0
        simpa using this
      have := hA.1
      positivity
    · have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      rw [div_le_iff₀ hN']
      have := closed_count_le hA hc N
      linarith

open Classical in
/-- Octave mass: `Σ_{n ∈ h, 2^t ≤ n ≤ 2^(t+1)} 1/n ≤ 20·A·d̲(h)` (Theorem O, step 3). -/
theorem octave_le (t : ℕ) :
    (∑ n ∈ (Finset.Icc (2 ^ t) (2 ^ (t + 1))).filter h, (1 : ℝ) / n) ≤
      20 * (A * liminf (positiveStartsFraction h) atTop) := by
  classical
  have each : ∀ n ∈ (Finset.Icc (2 ^ t) (2 ^ (t + 1))).filter h, (1 : ℝ) / n ≤ 1 / 2 ^ t := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    have : (2 : ℝ) ^ t ≤ n := by exact_mod_cast hn.1.1
    exact one_div_le_one_div_of_le (by positivity) this
  have hs := Finset.sum_le_card_nsmul _ _ _ each
  rw [nsmul_eq_mul] at hs
  have sub : ((Finset.Icc (2 ^ t) (2 ^ (t + 1))).filter h).card ≤ cnt h (2 ^ (t + 1)) := by
    unfold cnt
    apply Finset.card_le_card
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact ⟨⟨le_trans (Nat.one_le_two_pow) hn.1.1, hn.1.2⟩, hn.2⟩
  have hcnt := closed_count_le hA hc (2 ^ (t + 1))
  have sub' : (((Finset.Icc (2 ^ t) (2 ^ (t + 1))).filter h).card : ℝ) ≤ cnt h (2 ^ (t + 1)) := by
    exact_mod_cast sub
  have ht : (0 : ℝ) < 2 ^ t := by positivity
  refine hs.trans ?_
  rw [mul_one_div, div_le_iff₀ ht]
  have e2 : ((2 ^ (t + 1) : ℕ) : ℝ) = 2 * 2 ^ t := by push_cast; ring
  rw [e2] at hcnt
  nlinarith

end Closed

/-- **Theorem O**, packaged with the landed constant of `uniform_cells`. -/
theorem exists_closed_overshoot :
    ∃ A : ℝ, 0 < A ∧ ∀ h : ℕ → Prop, (∀ n, h (collatzStep n) ↔ h n) →
      (∀ R : ℕ, (cnt (OddUnit h) R : ℝ) ≤ A * R * liminf (positiveStartsFraction h) atTop) ∧
      (∀ x : ℕ, (cnt h x : ℝ) ≤ 10 * (A * liminf (positiveStartsFraction h) atTop) * x) ∧
      limsup (positiveStartsFraction h) atTop ≤
        10 * A * liminf (positiveStartsFraction h) atTop := by
  obtain ⟨A, w, hA⟩ := exists_cellConstant
  exact ⟨A, hA.1, fun h hc => ⟨units_le hA (fun n => (hc n).mp), closed_count_le hA hc,
    closed_upper_le hA hc⟩⟩

/-! ## Monotonicity of cells in the cutoff (eff-cells §2) -/

/-- A first odd visit `≤ R` characterises `firstOddLanding R`. -/
lemma landing_of_first {R n a k : ℕ} (hk : collatzStep^[k] n = a) (haR : a ≤ R) (ho : Odd a)
    (hmin : ∀ i, collatzStep^[i] n ≤ R → Odd (collatzStep^[i] n) → k ≤ i) :
    firstOddLanding R n = some a := by
  classical
  have e : firstOddLanding R n = (by
      classical
      exact if h : ∃ i, collatzStep^[i] n ≤ R ∧ Odd (collatzStep^[i] n)
        then some (collatzStep^[Nat.find h] n) else none) := rfl
  have hx : ∃ i, collatzStep^[i] n ≤ R ∧ Odd (collatzStep^[i] n) := ⟨k, hk ▸ haR, hk ▸ ho⟩
  rw [e, dite_eq_left hx]
  have h1 : Nat.find hx ≤ k := Nat.find_min' hx ⟨hk ▸ haR, hk ▸ ho⟩
  have h2 : k ≤ Nat.find hx := hmin _ (Nat.find_spec hx).1 (Nat.find_spec hx).2
  rw [le_antisymm h1 h2, hk]

/-- `cell_{R'}(a) ⊆ cell_R(a)` for `a ≤ R ≤ R'`. -/
theorem landing_mono {R R' n a : ℕ} (hRR : R ≤ R') (haR : a ≤ R)
    (h : firstOddLanding R' n = some a) : firstOddLanding R n = some a := by
  obtain ⟨k, hk, hmin⟩ := landing_first h
  exact landing_of_first hk haR (firstOddLanding_some_spec h).2.1
    fun i hi ho => hmin i (hi.trans hRR) ho

/-- `w R' a ≤ w R a` for `a ≤ R ≤ R'`. -/
theorem w_mono {A : ℝ} {w : ℕ → ℕ → ℝ} (hA : CellConstant A w) {R R' a : ℕ}
    (hRR : R ≤ R') (haR : a ≤ R) : w R' a ≤ w R a :=
  le_of_tendsto_of_tendsto' (hA.2 R' a).1 (hA.2 R a).1
    (fraction_mono fun _ hn => landing_mono hRR haR hn)

end CollatzConjecture.Ceiling.ClosedSetOvershoot

#print axioms CollatzConjecture.Ceiling.ClosedSetOvershoot.cells_le
#print axioms CollatzConjecture.Ceiling.ClosedSetOvershoot.units_le
#print axioms CollatzConjecture.Ceiling.ClosedSetOvershoot.count_le
#print axioms CollatzConjecture.Ceiling.ClosedSetOvershoot.closed_count_le
#print axioms CollatzConjecture.Ceiling.ClosedSetOvershoot.closed_upper_le
#print axioms CollatzConjecture.Ceiling.ClosedSetOvershoot.octave_le
#print axioms CollatzConjecture.Ceiling.ClosedSetOvershoot.exists_closed_overshoot
#print axioms CollatzConjecture.Ceiling.ClosedSetOvershoot.w_mono
