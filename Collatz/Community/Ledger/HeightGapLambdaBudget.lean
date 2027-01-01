import Collatz.Community.Ledger.HeightGapBasinFloorDiv
import Collatz.Community.Ledger.CycleProductIdentity

/-!
# The height gap `Λ` as a basin floor, and the joint basin budget

seed-share Corollary 1.3 and the joint budget D2 (div-lane), in the `collatzStep` form.

For a cycle with minimum `c` (`PermanentAtom c`, `collatzStep^[L] c = c`, `L` the least
period) put `K = #{i < L : x_i even}`, `J = #{i < L : x_i odd}` and
`Λ = K log 2 − J log 3`. The landed cycle product identity gives
`∏_{odd x}(1 + 1/(3x)) = 2^K/3^J`, and `t/(1+t) ≤ log(1+t) ≤ t` gives

  `3Λ ≤ H_odd := Σ_{odd x ∈ C} 1/x ≤ (3 + 1/c) Λ`        (`odd_height_ge`, `odd_height_le`).

With the landed `height_basin_floor`: `3Λ/(17A) ≤ d̲(OrbitMinIs c)` (`lambda_basin_floor`).

The orbit-minimum sets of distinct cycles, and the orbit-meeting sets of non-meeting unbounded
orbits, are pairwise disjoint (and a start can not lie in both kinds), so the lower densities
sum to at most `1` (`joint_budget`). With the trivial cycle split off and the floors inserted:

  `Σ_{cycles} 3Λ_c + Σ_{divergent} H_m ≤ 17A (1 − d̲{n : n reaches 1})`  (`joint_lambda_budget`).
-/

namespace CollatzConjecture.Ceiling.HeightGapLambdaBudget

open Filter Topology Function Finset
open CollatzConjecture.Ceiling.UniformLandingFloor
open CollatzConjecture.Ceiling.PermanentAtomMassFloor
open CollatzConjecture.Ceiling.HeightGapBasinFloor
open CollatzConjecture.Ceiling.HeightGapBasinFloorDiv

/-! ## Corollary 1.3: `H_odd ≥ 3Λ` -/

/-- Number of odd steps `J` in the first `L` steps from `c`. -/
def cycJ (c L : ℕ) : ℕ := ((range L).filter fun i => Odd (collatzStep^[i] c)).card

/-- Number of even steps (halvings) `K` in the first `L` steps from `c`. -/
def cycK (c L : ℕ) : ℕ := ((range L).filter fun i => ¬Odd (collatzStep^[i] c)).card

/-- The height gap `Λ = K log 2 − J log 3`. -/
noncomputable def cycLambda (c L : ℕ) : ℝ := cycK c L * Real.log 2 - cycJ c L * Real.log 3

lemma step_cast (y : ℕ) :
    (2 : ℝ) ^ (if Odd y then 0 else 1) * (collatzStep y : ℝ) =
      if Odd y then 3 * (y : ℝ) + 1 else (y : ℝ) := by
  by_cases h : Odd y
  · have he : ¬Even y := Nat.not_even_iff_odd.mpr h
    simp [h, collatzStep, he]
  · have he : Even y := Nat.not_odd_iff_even.mp h
    simp only [h, ite_false, collatzStep, he, ite_true, pow_one]
    have := Nat.two_mul_div_two_of_even he
    exact_mod_cast this

/-- The cycle product identity in `collatzStep` form: `∏_{odd steps}(1 + 1/(3x_i)) = 2^K/3^J`. -/
theorem step_cycle_product {c L : ℕ} (hc : collatzStep^[L] c = c)
    (hpos : ∀ i, 0 < collatzStep^[i] c) :
    ∏ i ∈ (range L).filter (fun i => Odd (collatzStep^[i] c)),
        (1 + 1 / (3 * (collatzStep^[i] c : ℝ))) =
      (2 : ℝ) ^ cycK c L / 3 ^ cycJ c L := by
  have h := CollatzConjecture.CycleProductIdentity.cycle_product
    (fun i => (collatzStep^[i] c : ℝ)) L (fun i => Odd (collatzStep^[i] c))
    (fun i => if Odd (collatzStep^[i] c) then 0 else 1) (1 : ℝ) (by norm_num)
    (fun i _ => by have := hpos i; positivity) (by simp [hc])
    (fun i _ => by
      simp only [iterate_succ_apply']
      exact step_cast _)
  have hK : ∑ i ∈ range L, (if Odd (collatzStep^[i] c) then 0 else 1) = cycK c L := by
    rw [cycK, card_filter]
    exact sum_congr rfl fun i _ => by by_cases h : Odd (collatzStep^[i] c) <;> simp [h]
  rw [hK] at h
  exact h

/-- Each odd step contributes `log(1+t)` with `t = 1/(3x)`: `Σ log(1 + 1/(3x_i)) = Λ`. -/
theorem sum_log_eq {c L : ℕ} (hc : collatzStep^[L] c = c) (hpos : ∀ i, 0 < collatzStep^[i] c) :
    ∑ i ∈ (range L).filter (fun i => Odd (collatzStep^[i] c)),
        Real.log (1 + 1 / (3 * (collatzStep^[i] c : ℝ))) = cycLambda c L := by
  rw [← Real.log_prod (fun i _ => by have := hpos i; positivity), step_cycle_product hc hpos,
    Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, cycLambda]

/-- With `L` the least period, the index sum over odd steps is the sum over `oddCycle c L`. -/
lemma sum_oddCycle_eq {c L : ℕ} (hc : collatzStep^[L] c = c)
    (hmin : ∀ i, 0 < i → i < L → collatzStep^[i] c ≠ c) (g : ℕ → ℝ) :
    ∑ x ∈ oddCycle c L, g x =
      ∑ i ∈ (range L).filter (fun i => Odd (collatzStep^[i] c)), g (collatzStep^[i] c) := by
  have key : ∀ i j, i < j → j < L → collatzStep^[i] c ≠ collatzStep^[j] c := by
    intro i j hij hjL heq
    have h1 : collatzStep^[L - j] (collatzStep^[j] c) = c := by
      rw [← iterate_add_apply, show L - j + j = L by omega, hc]
    rw [← heq, ← iterate_add_apply] at h1
    exact hmin (L - j + i) (by omega) (by omega) h1
  have hinj : ∀ i < L, ∀ j < L, collatzStep^[i] c = collatzStep^[j] c → i = j := by
    intro i hi j hj heq
    rcases lt_trichotomy i j with h | h | h
    · exact absurd heq (key i j h hj)
    · exact h
    · exact absurd heq.symm (key j i h hi)
  unfold oddCycle
  rw [filter_image, sum_image]
  intro i hi j hj heq
  exact hinj i (mem_range.1 (mem_filter.1 hi).1) j (mem_range.1 (mem_filter.1 hj).1) heq

/-- **Corollary 1.3, lower half.** `H_odd ≥ 3Λ` for a cycle with least period `L`. -/
theorem odd_height_ge {c L : ℕ} (hc : collatzStep^[L] c = c)
    (hmin : ∀ i, 0 < i → i < L → collatzStep^[i] c ≠ c) (hpos : ∀ i, 0 < collatzStep^[i] c) :
    3 * cycLambda c L ≤ ∑ x ∈ oddCycle c L, (1 : ℝ) / x := by
  rw [sum_oddCycle_eq hc hmin, ← sum_log_eq hc hpos, mul_sum]
  apply sum_le_sum
  intro i _
  have hx : (0 : ℝ) < collatzStep^[i] c := by exact_mod_cast hpos i
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (3 * (collatzStep^[i] c : ℝ)) by
    positivity)
  have e : 1 / (3 * (collatzStep^[i] c : ℝ)) = (1 / (collatzStep^[i] c : ℝ)) / 3 := by
    field_simp
  rw [e] at this ⊢
  linarith

/-- **Corollary 1.3, upper half.** `H_odd ≤ (3 + 1/c) Λ` when every orbit value is `≥ c > 0`. -/
theorem odd_height_le {c L : ℕ} (hc : collatzStep^[L] c = c)
    (hmin : ∀ i, 0 < i → i < L → collatzStep^[i] c ≠ c) (hp : PermanentAtom c) (h0 : 0 < c) :
    ∑ x ∈ oddCycle c L, (1 : ℝ) / x ≤ (3 + 1 / (c : ℝ)) * cycLambda c L := by
  have hpos : ∀ i, 0 < collatzStep^[i] c := fun i => lt_of_lt_of_le h0 (hp i)
  rw [sum_oddCycle_eq hc hmin, ← sum_log_eq hc hpos, mul_sum]
  apply sum_le_sum
  intro i _
  have hc0 : (0 : ℝ) < c := by exact_mod_cast h0
  have hcx : (c : ℝ) ≤ collatzStep^[i] c := by exact_mod_cast hp i
  have hx : (0 : ℝ) < collatzStep^[i] c := by exact_mod_cast hpos i
  set x : ℝ := (collatzStep^[i] c : ℝ)
  set t : ℝ := 1 / (3 * x) with ht
  have ht0 : 0 < t := by positivity
  have hlog := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 + t by positivity)
  have e1 : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp; ring
  rw [e1] at hlog
  have h1 : t ≤ (1 + t) * Real.log (1 + t) := by
    rw [div_le_iff₀ (by positivity)] at hlog; linarith
  have hlog0 : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
  have htc : t ≤ 1 / (3 * c) := by
    rw [ht]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have h2 : (1 + t) * Real.log (1 + t) ≤ (1 + 1 / (3 * c)) * Real.log (1 + t) :=
    mul_le_mul_of_nonneg_right (by linarith) hlog0
  have e2 : 1 / x = 3 * t := by rw [ht]; field_simp
  have e3 : (3 + 1 / (c : ℝ)) = 3 * (1 + 1 / (3 * c)) := by field_simp
  rw [e2, e3]
  nlinarith

/-- **Theorem 1.2 + Corollary 1.3.** `3Λ/(17A) ≤ d̲(OrbitMinIs c)` for a cycle with minimum
`c ≥ 5` and least period `L`. -/
theorem lambda_basin_floor {A : ℝ} {w : ℕ → ℕ → ℝ} (hA : CellConstant A w) {c L : ℕ}
    (hL : 0 < L) (hc : collatzStep^[L] c = c)
    (hmin : ∀ i, 0 < i → i < L → collatzStep^[i] c ≠ c) (hp : PermanentAtom c) (h5 : 5 ≤ c) :
    3 * cycLambda c L / (17 * A) ≤ liminf (positiveStartsFraction (OrbitMinIs c)) atTop := by
  have hpos : ∀ i, 0 < collatzStep^[i] c := fun i => lt_of_lt_of_le (by omega) (hp i)
  refine le_trans ?_ ((height_basin_floor hA hL hc hp).2 h5)
  exact div_le_div_of_nonneg_right (odd_height_ge hc hmin hpos) (by linarith [hA.1])

/-- Packaged with the constant of `uniform_cells`. -/
theorem exists_lambda_basin_constant :
    ∃ A : ℝ, 0 < A ∧ ∀ c L : ℕ, 0 < L → collatzStep^[L] c = c →
      (∀ i, 0 < i → i < L → collatzStep^[i] c ≠ c) → PermanentAtom c → 5 ≤ c →
      3 * cycLambda c L / (17 * A) ≤ liminf (positiveStartsFraction (OrbitMinIs c)) atTop := by
  obtain ⟨A, w, hA⟩ := exists_cellConstant
  exact ⟨A, hA.1, fun c L hL hc hmin hp h5 => lambda_basin_floor hA hL hc hmin hp h5⟩

/-! ## Disjointness of the components -/

/-- The orbit of `n` is bounded. -/
def BoundedOrbit (n : ℕ) : Prop := ∃ B, ∀ t, collatzStep^[t] n ≤ B

lemma bounded_of_meet {n m a b : ℕ} (h : collatzStep^[a] n = collatzStep^[b] m)
    (hn : BoundedOrbit n) : BoundedOrbit m := by
  obtain ⟨B, hB⟩ := hn
  refine ⟨B + ∑ t ∈ range b, collatzStep^[t] m, fun t => ?_⟩
  by_cases ht : t < b
  · have := single_le_sum (f := fun t => collatzStep^[t] m) (fun _ _ => Nat.zero_le _)
      (mem_range.2 ht)
    omega
  · have e : collatzStep^[t] m = collatzStep^[t - b + a] n := by
      rw [iterate_add_apply, h, ← iterate_add_apply, show t - b + b = t by omega]
    have := hB (t - b + a); omega

lemma bounded_of_periodic {c L : ℕ} (hL : 0 < L) (hc : collatzStep^[L] c = c) :
    BoundedOrbit c := by
  refine ⟨∑ t ∈ range L, collatzStep^[t] c, fun t => ?_⟩
  have hper : IsPeriodicPt collatzStep L c := hc
  rw [← hper.iterate_mod_apply t]
  exact single_le_sum (f := fun t => collatzStep^[t] c) (fun _ _ => Nat.zero_le _)
    (mem_range.2 (Nat.mod_lt _ hL))

lemma unbounded_not_bounded {m : ℕ} (hu : ∀ B, ∃ j, B < collatzStep^[j] m) :
    ¬BoundedOrbit m := by
  rintro ⟨B, hB⟩
  obtain ⟨j, hj⟩ := hu B
  exact absurd (hB j) (by omega)

lemma orbitMin_inj {c c' n : ℕ} (h : OrbitMinIs c n) (h' : OrbitMinIs c' n) : c = c' := by
  obtain ⟨⟨i, hi⟩, hge⟩ := h
  obtain ⟨⟨i', hi'⟩, hge'⟩ := h'
  have := hge i'; have := hge' i
  omega

/-- A start with orbit minimum on a cycle does not meet an unbounded orbit. -/
lemma not_orbitMin_and_meets {c L m n : ℕ} (hL : 0 < L) (hc : collatzStep^[L] c = c)
    (hu : ∀ B, ∃ j, B < collatzStep^[j] m) (h : OrbitMinIs c n) (h' : MeetsOrbit m n) :
    False := by
  obtain ⟨⟨i, hi⟩, -⟩ := h
  obtain ⟨a, b, hab⟩ := h'
  have hn : BoundedOrbit n :=
    bounded_of_meet (n := c) (a := 0) (b := i) (by simpa using hi.symm)
      (bounded_of_periodic hL hc)
  exact unbounded_not_bounded hu (bounded_of_meet hab hn)

lemma meets_inj {m m' n : ℕ} (h : MeetsOrbit m n) (h' : MeetsOrbit m' n) :
    MeetsOrbit m' m := by
  obtain ⟨i, j, hij⟩ := h
  obtain ⟨i', j', hij'⟩ := h'
  refine ⟨i' + j, i + j', ?_⟩
  rw [iterate_add_apply, ← hij, ← iterate_add_apply, add_comm i' i, iterate_add_apply, hij',
    ← iterate_add_apply]

/-! ## Joint budget -/

lemma fraction_nonneg (P : ℕ → Prop) (N : ℕ) : 0 ≤ positiveStartsFraction P N := by
  classical
  have e : positiveStartsFraction P N =
      (((Finset.range N).filter fun j => P (j + 1)).card : ℝ) / N := rfl
  rw [e]; positivity

lemma fraction_congr {P Q : ℕ → Prop} (h : ∀ n, 0 < n → (P n ↔ Q n)) (N : ℕ) :
    positiveStartsFraction P N = positiveStartsFraction Q N := by
  classical
  have e : ∀ S : ℕ → Prop, positiveStartsFraction S N =
      (((Finset.range N).filter fun j => S (j + 1)).card : ℝ) / N := fun _ => rfl
  rw [e, e, filter_congr fun j _ => h (j + 1) (Nat.succ_pos j)]

/-- Finite superadditivity of `liminf` for sequences with values in `[0, 1]`. -/
lemma sum_liminf_le {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (h0 : ∀ i n, 0 ≤ f i n)
    (h1 : ∀ i n, f i n ≤ 1) :
    ∑ i ∈ s, liminf (f i) atTop ≤ liminf (fun n => ∑ i ∈ s, f i n) atTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha]
    have hs0 : ∀ n, 0 ≤ ∑ i ∈ s, f i n := fun n => sum_nonneg fun i _ => h0 i n
    have hs1 : ∀ n, ∑ i ∈ s, f i n ≤ s.card := fun n => by
      simpa using sum_le_sum (s := s) fun i _ => h1 i n
    have hb : IsBoundedUnder (· ≥ ·) atTop (fun n => ∑ i ∈ s, f i n) :=
      isBoundedUnder_of ⟨0, hs0⟩
    calc liminf (f a) atTop + ∑ i ∈ s, liminf (f i) atTop
        ≤ liminf (f a) atTop + liminf (fun n => ∑ i ∈ s, f i n) atTop := by linarith
      _ ≤ liminf (f a + fun n => ∑ i ∈ s, f i n) atTop :=
          le_liminf_add (isBoundedUnder_of ⟨0, h0 a⟩) (isBoundedUnder_of ⟨1, h1 a⟩) hb
            (isCoboundedUnder_ge_of_le atTop hs1)
      _ = liminf (fun n => ∑ i ∈ insert a s, f i n) atTop := by
          congr 1; funext n; rw [sum_insert ha]; rfl

/-- **Joint budget (D2).** For a finite set `S` of cycle minima (distinct cycles) and a finite
set `M` of pairwise non-meeting unbounded orbits, the lower densities of their basins sum to
at most `1`. -/
theorem joint_budget (S M : Finset ℕ)
    (hS : ∀ c ∈ S, ∃ L, 0 < L ∧ collatzStep^[L] c = c)
    (hM : ∀ m ∈ M, ∀ B, ∃ j, B < collatzStep^[j] m)
    (hMd : ∀ m ∈ M, ∀ m' ∈ M, MeetsOrbit m' m → m = m') :
    ∑ c ∈ S, liminf (positiveStartsFraction (OrbitMinIs c)) atTop +
      ∑ m ∈ M, liminf (positiveStartsFraction (MeetsOrbit m)) atTop ≤ 1 := by
  classical
  let P : ℕ ⊕ ℕ → ℕ → Prop := fun i => Sum.elim OrbitMinIs MeetsOrbit i
  let f : ℕ ⊕ ℕ → ℕ → ℝ := fun i => positiveStartsFraction (P i)
  have hsum : ∑ c ∈ S, liminf (positiveStartsFraction (OrbitMinIs c)) atTop +
      ∑ m ∈ M, liminf (positiveStartsFraction (MeetsOrbit m)) atTop =
      ∑ i ∈ S.disjSum M, liminf (f i) atTop := by
    rw [sum_disjSum]; rfl
  rw [hsum]
  refine le_trans (sum_liminf_le _ f (fun i n => fraction_nonneg _ n)
    (fun i n => fraction_le_one _ n)) ?_
  have hle : ∀ N, ∑ i ∈ S.disjSum M, f i N ≤ 1 := by
    intro N
    refine le_trans (sum_fraction_le (S.disjSum M) P (fun _ => True) (fun _ _ _ _ => trivial)
      ?_ N) (fraction_le_one _ N)
    intro i hi j hj n h h'
    rcases i with c | m <;> rcases j with c' | m'
    · simp only [P, Sum.elim_inl] at h h'
      rw [orbitMin_inj h h']
    · simp only [P, Sum.elim_inl, Sum.elim_inr] at h h'
      obtain ⟨L, hL, hc⟩ := hS c (by simpa using hi)
      exact (not_orbitMin_and_meets hL hc (hM m' (by simpa using hj)) h h').elim
    · simp only [P, Sum.elim_inl, Sum.elim_inr] at h h'
      obtain ⟨L, hL, hc⟩ := hS c' (by simpa using hj)
      exact (not_orbitMin_and_meets hL hc (hM m (by simpa using hi)) h' h).elim
    · simp only [P, Sum.elim_inr] at h h'
      rw [hMd m (by simpa using hi) m' (by simpa using hj) (meets_inj h h')]
  calc liminf (fun n => ∑ i ∈ S.disjSum M, f i n) atTop ≤ liminf (fun _ => (1 : ℝ)) atTop :=
        liminf_le_liminf (Eventually.of_forall hle)
          (isBoundedUnder_of ⟨0, fun n => sum_nonneg fun i _ => fraction_nonneg _ n⟩)
          (isCoboundedUnder_ge_of_le atTop fun _ => le_rfl)
    _ = 1 := liminf_const 1

lemma one_cycle : collatzStep^[3] 1 = 1 := by decide

/-- Starting from `n ≥ 1`, having orbit minimum `1` is the same as reaching `1`. -/
lemma fraction_orbitMin_one (N : ℕ) :
    positiveStartsFraction (OrbitMinIs 1) N = positiveStartsFraction (reachesTarget 1) N :=
  fraction_congr (fun _ hn => ⟨fun h => h.1, fun h => ⟨h, fun i =>
    CollatzConjecture.iterate_collatzStep_pos hn i⟩⟩) N

/-- **Joint budget, with the trivial cycle split off.** `b₁ := d̲{n : n reaches 1}`. -/
theorem joint_budget_one (S M : Finset ℕ) (h1 : 1 ∉ S)
    (hS : ∀ c ∈ S, ∃ L, 0 < L ∧ collatzStep^[L] c = c)
    (hM : ∀ m ∈ M, ∀ B, ∃ j, B < collatzStep^[j] m)
    (hMd : ∀ m ∈ M, ∀ m' ∈ M, MeetsOrbit m' m → m = m') :
    ∑ c ∈ S, liminf (positiveStartsFraction (OrbitMinIs c)) atTop +
      ∑ m ∈ M, liminf (positiveStartsFraction (MeetsOrbit m)) atTop ≤
      1 - liminf (positiveStartsFraction (reachesTarget 1)) atTop := by
  have := joint_budget (insert 1 S) M (by
    intro c hc
    rcases mem_insert.1 hc with rfl | hc
    · exact ⟨3, by norm_num, one_cycle⟩
    · exact hS c hc) hM hMd
  rw [sum_insert h1] at this
  have e : positiveStartsFraction (OrbitMinIs 1) = positiveStartsFraction (reachesTarget 1) :=
    funext fraction_orbitMin_one
  rw [e] at this
  linarith

/-- **D2 with the floors inserted.** For distinct nontrivial cycles `c ∈ S` (minimum `c ≥ 5`,
least period `Lc c`) and pairwise non-meeting unbounded orbits `m ∈ M` (any windows `Lm m`):
`Σ_c 3Λ_c + Σ_m H_m ≤ 17A (1 − b₁)`, `b₁ = d̲{n : n reaches 1}`. -/
theorem joint_lambda_budget {A : ℝ} {w : ℕ → ℕ → ℝ} (hA : CellConstant A w)
    (S M : Finset ℕ) (Lc Lm : ℕ → ℕ)
    (hS : ∀ c ∈ S, 0 < Lc c ∧ collatzStep^[Lc c] c = c ∧
      (∀ i, 0 < i → i < Lc c → collatzStep^[i] c ≠ c) ∧ PermanentAtom c ∧ 5 ≤ c)
    (hM : ∀ m ∈ M, ∀ B, ∃ j, B < collatzStep^[j] m)
    (hMd : ∀ m ∈ M, ∀ m' ∈ M, MeetsOrbit m' m → m = m') :
    ∑ c ∈ S, 3 * cycLambda c (Lc c) + ∑ m ∈ M, ∑ x ∈ oddCycle m (Lm m), (1 : ℝ) / x ≤
      17 * A * (1 - liminf (positiveStartsFraction (reachesTarget 1)) atTop) := by
  have hA0 : 0 < 17 * A := by linarith [hA.1]
  have hb := joint_budget_one S M (fun h => by have := (hS 1 h).2.2.2.2; omega)
    (fun c hc => ⟨Lc c, (hS c hc).1, (hS c hc).2.1⟩) hM hMd
  have h1 : ∑ c ∈ S, 3 * cycLambda c (Lc c) / (17 * A) ≤
      ∑ c ∈ S, liminf (positiveStartsFraction (OrbitMinIs c)) atTop :=
    sum_le_sum fun c hc => by
      obtain ⟨hL, hc', hmin, hp, h5⟩ := hS c hc
      exact lambda_basin_floor hA hL hc' hmin hp h5
  have h2 : ∑ m ∈ M, (∑ x ∈ oddCycle m (Lm m), (1 : ℝ) / x) / (17 * A) ≤
      ∑ m ∈ M, liminf (positiveStartsFraction (MeetsOrbit m)) atTop :=
    sum_le_sum fun m hm => (divergent_basin_floor hA (hM m hm) (Lm m)).2
  rw [← sum_div] at h1 h2
  have h3 := add_le_add h1 h2
  rw [← add_div, div_le_iff₀ hA0] at h3
  nlinarith [mul_le_mul_of_nonneg_left hb hA0.le]

/-- Packaged with the constant of `uniform_cells`. -/
theorem exists_joint_lambda_budget :
    ∃ A : ℝ, 0 < A ∧ ∀ (S M : Finset ℕ) (Lc Lm : ℕ → ℕ),
      (∀ c ∈ S, 0 < Lc c ∧ collatzStep^[Lc c] c = c ∧
        (∀ i, 0 < i → i < Lc c → collatzStep^[i] c ≠ c) ∧ PermanentAtom c ∧ 5 ≤ c) →
      (∀ m ∈ M, ∀ B, ∃ j, B < collatzStep^[j] m) →
      (∀ m ∈ M, ∀ m' ∈ M, MeetsOrbit m' m → m = m') →
      ∑ c ∈ S, 3 * cycLambda c (Lc c) + ∑ m ∈ M, ∑ x ∈ oddCycle m (Lm m), (1 : ℝ) / x ≤
        17 * A * (1 - liminf (positiveStartsFraction (reachesTarget 1)) atTop) := by
  obtain ⟨A, w, hA⟩ := exists_cellConstant
  exact ⟨A, hA.1, fun S M Lc Lm hS hM hMd => joint_lambda_budget hA S M Lc Lm hS hM hMd⟩

end CollatzConjecture.Ceiling.HeightGapLambdaBudget

#print axioms CollatzConjecture.Ceiling.HeightGapLambdaBudget.odd_height_ge
#print axioms CollatzConjecture.Ceiling.HeightGapLambdaBudget.odd_height_le
#print axioms CollatzConjecture.Ceiling.HeightGapLambdaBudget.lambda_basin_floor
#print axioms CollatzConjecture.Ceiling.HeightGapLambdaBudget.joint_budget
#print axioms CollatzConjecture.Ceiling.HeightGapLambdaBudget.joint_budget_one
#print axioms CollatzConjecture.Ceiling.HeightGapLambdaBudget.joint_lambda_budget
#print axioms CollatzConjecture.Ceiling.HeightGapLambdaBudget.exists_joint_lambda_budget
