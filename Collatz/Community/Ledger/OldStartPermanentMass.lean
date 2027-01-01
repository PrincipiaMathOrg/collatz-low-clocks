import Collatz.Ledger.ShortcutOddCountMoment

/-! # Permanent mass of old starts: domination, the limit A₀ → P∞, loss summability

The opening charge of anton (msg a0748df7) at depth `d = 0`, with `T = shortcutStep`
(`T(2x) = x`, `T(2x+1) = 3x+2`), fee `f(m) = 1/⌈m/5⌉` and old starts `m ≡ 3 (mod 4)`:

  `A₀(k,j) = Σ_{m < 2^k, m ≡ 3 (4), Alive₀(j,m)} f(m)`,   `P∞ = Σ_{m ≡ 3 (4) permanent} f(m)`.

(Indexing by `m = 4t-1` with `1 ≤ t`, `4t ≤ 2^k` is the same as `m < 2^k`, `m % 4 = 3`.)
`Alive₀(j,m)` is the resolution-walk definition of a0748df7 (Reading A); here only two of its
properties are used: it is antitone in `j` and it implies `m ≤ T^s m` for `s ≤ j`.

* `dominate_block`: `#{m ∈ [2^l, 2^{l+1}) : m ≤ T^{l+1} m} · (√2)^{l+1} ≤ √3 (1+√3)^{l+1}`
  (affine bound plus `sum_shortcutOddCount_pow_dyadic` at `a = √3`), hence the dominating
  function `dom m = f(m)·1[m ≤ T^{log₂ m + 1} m]` is summable (`dom_summable`).
* `A0_tendsto`: for any `j k ≥ k`, `A₀(k, j k) → P∞` (dominated convergence).
* `loss_nonneg`, `loss_summable`: `L(k) = A₀(k,k) - A₀(k,k+2) ≥ 0` and `Σ L(k) < ∞`
  (each start is lost at most at two consecutive `k`).
* `Pinf_zero_iff_collatzT`: `P∞ = 0 ↔` every positive start reaches 1 under `T`.
* `O5_of_Pinf_zero`: the converse direction of H5 (`P∞ = 0 ⇒ O5`, vacuously).
  The forward direction (`O5 ⇒ P∞ = 0`) follows from `loss_summable` and `A0_tendsto`
  by the harmonic argument; it is held separately (`ArithmeticOpening.dimity_harmonic`). -/

namespace CollatzConjecture.OldStartPermanentMass

open Finset Filter Topology
open scoped Classical

/-! ## The map and the affine bound -/

theorem T_pos {n : ℕ} (h : 0 < n) : 0 < shortcutStep n := by
  unfold shortcutStep
  split_ifs with he
  · obtain ⟨r, rfl⟩ := he; omega
  · omega

theorem iterate_pos {n : ℕ} (h : 0 < n) (s : ℕ) : 0 < shortcutStep^[s] n := by
  induction s generalizing n with
  | zero => exact h
  | succ s ih => rw [Function.iterate_succ_apply]; exact ih (T_pos h)

theorem affine_upper (t x : ℕ) :
    2 ^ t * shortcutStep^[t] x ≤ 3 ^ shortcutOddCount t x * (x + 2 ^ t) := by
  induction t generalizing x with
  | zero => simp [shortcutOddCount]
  | succ t ih =>
    rw [Function.iterate_succ_apply, shortcutOddCount]
    have h := ih (shortcutStep x)
    have key : 2 * (shortcutStep x + 2 ^ t) ≤
        3 ^ (if Even x then 0 else 1) * (x + 2 ^ (t + 1)) := by
      clear h ih
      unfold shortcutStep
      rw [pow_succ]
      split_ifs with he
      · obtain ⟨r, rfl⟩ := he; simp only [pow_zero, one_mul]; omega
      · rw [Nat.not_even_iff_odd] at he
        obtain ⟨r, rfl⟩ := he; simp only [pow_one]
        have := Nat.one_le_two_pow (n := t); omega
    calc 2 ^ (t + 1) * shortcutStep^[t] (shortcutStep x)
        = 2 * (2 ^ t * shortcutStep^[t] (shortcutStep x)) := by ring
      _ ≤ 2 * (3 ^ shortcutOddCount t (shortcutStep x) * (shortcutStep x + 2 ^ t)) :=
          Nat.mul_le_mul_left _ h
      _ = 3 ^ shortcutOddCount t (shortcutStep x) * (2 * (shortcutStep x + 2 ^ t)) := by ring
      _ ≤ 3 ^ shortcutOddCount t (shortcutStep x) *
            (3 ^ (if Even x then 0 else 1) * (x + 2 ^ (t + 1))) := Nat.mul_le_mul_left _ key
      _ = _ := by rw [pow_add]; ring

/-! ## Definitions (a0748df7, depth 0, Reading A) -/

/-- Resolution-`i` walk from `m`: stop at 1, after `i` consecutive visits `≥ 2^i`, or on timeout. -/
def walkStop (i m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | s, _, 0 => s
  | s, c, fuel + 1 =>
    let x := shortcutStep^[s] m
    let c' := if 2 ^ i ≤ x then c + 1 else 0
    if x = 1 ∨ c' = i then s else walkStop i m (s + 1) c' fuel

/-- Stopping time of the resolution-`i` walk (at most `16 i` steps). -/
def tau (i m : ℕ) : ℕ := walkStop i m 0 0 (16 * i + 1)

/-- `Alive₀(j,m)`: no visit below `m` within the horizon `j` or within any resolution walk. -/
def Alive0 (j m : ℕ) : Prop :=
  (∀ s ≤ j, m ≤ shortcutStep^[s] m) ∧
  ∀ i, i ≤ j → m < 2 ^ i → ∀ s ≤ tau i m, m ≤ shortcutStep^[s] m

/-- Fee `1/⌈m/5⌉`. -/
noncomputable def fee (m : ℕ) : ℝ := 1 / (((m + 4) / 5 : ℕ) : ℝ)

noncomputable def A0 (k j : ℕ) : ℝ :=
  ∑ m ∈ range (2 ^ k), if m % 4 = 3 ∧ Alive0 j m then fee m else 0

def Permanent (m : ℕ) : Prop := ∀ s, m ≤ shortcutStep^[s] m

noncomputable def pterm (m : ℕ) : ℝ := if m % 4 = 3 ∧ Permanent m then fee m else 0

noncomputable def Pinf : ℝ := ∑' m, pterm m

/-- Anton's target (msg a0748df7). -/
def O5 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ → ℕ) (c : ℝ), StrictMono k ∧ 0 ≤ c ∧
    ∀ i : ℕ, ε < A0 (k i) (k i) →
      A0 (k i) (k i + 2) ≤ (1 - 1 / ((i : ℝ) + 2)) * A0 (k i) (k i) + c / ((i : ℝ) + 2) ^ 2

/-- Every positive start reaches 1 under the shortcut map. -/
def CollatzT : Prop := ∀ n, 1 ≤ n → ∃ s, shortcutStep^[s] n = 1

/-! ## Alive₀ -/

theorem alive0_anti {j j' m : ℕ} (h : j ≤ j') (a : Alive0 j' m) : Alive0 j m :=
  ⟨fun s hs => a.1 s (hs.trans h), fun i hi => a.2 i (hi.trans h)⟩

theorem permanent_alive0 {m : ℕ} (h : Permanent m) (j : ℕ) : Alive0 j m :=
  ⟨fun s _ => h s, fun _ _ _ s _ => h s⟩

theorem not_alive0 {m s j : ℕ} (hs : shortcutStep^[s] m < m) (h : s ≤ j) : ¬ Alive0 j m :=
  fun a => absurd (a.1 s h) (not_le.mpr hs)

theorem alive0_all_iff {m : ℕ} : (∀ j, Alive0 j m) ↔ Permanent m :=
  ⟨fun h s => (h s).1 s le_rfl, fun h j => permanent_alive0 h j⟩

/-! ## Fees -/

theorem fee_nonneg (m : ℕ) : 0 ≤ fee m := by unfold fee; positivity

theorem fee_pos {m : ℕ} (h : 1 ≤ m) : 0 < fee m := by
  unfold fee
  have : 1 ≤ (m + 4) / 5 := by omega
  have : (1 : ℝ) ≤ (((m + 4) / 5 : ℕ) : ℝ) := by exact_mod_cast this
  positivity

theorem fee_le {m l : ℕ} (h : 2 ^ l ≤ m) : fee m ≤ 5 / 2 ^ l := by
  have hm : 1 ≤ m := le_trans (Nat.one_le_two_pow) h
  have q1 : 1 ≤ (m + 4) / 5 := by omega
  have q2 : m ≤ 5 * ((m + 4) / 5) := by omega
  have r1 : (1 : ℝ) ≤ (((m + 4) / 5 : ℕ) : ℝ) := by exact_mod_cast q1
  have r2 : (2 : ℝ) ^ l ≤ 5 * (((m + 4) / 5 : ℕ) : ℝ) := by
    have : 2 ^ l ≤ 5 * ((m + 4) / 5) := h.trans q2
    exact_mod_cast this
  unfold fee
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-! ## Domination -/

/-- The dominating function: the fee, when `m` has not dropped by its bit length. -/
noncomputable def dom (m : ℕ) : ℝ :=
  if m ≤ shortcutStep^[Nat.log 2 m + 1] m then fee m else 0

theorem dom_nonneg (m : ℕ) : 0 ≤ dom m := by
  unfold dom; split_ifs
  · exact fee_nonneg m
  · exact le_rfl

theorem weight_of_high {l m : ℕ} (hl : 2 ^ l ≤ m) (h : m ≤ shortcutStep^[l + 1] m) :
    (Real.sqrt 2) ^ (l + 1) ≤ Real.sqrt 3 * (Real.sqrt 3) ^ shortcutOddCount (l + 1) m := by
  have a := affine_upper (l + 1) m
  have b : 2 ^ (l + 1) * m ≤ 3 ^ shortcutOddCount (l + 1) m * (m + 2 ^ (l + 1)) :=
    (Nat.mul_le_mul_left _ h).trans a
  have hm : 0 < m := lt_of_lt_of_le (Nat.two_pow_pos l) hl
  have c : 2 ^ (l + 1) ≤ 3 * 3 ^ shortcutOddCount (l + 1) m := by
    have e : m + 2 ^ (l + 1) ≤ 3 * m := by rw [pow_succ]; omega
    have : 2 ^ (l + 1) * m ≤ (3 * 3 ^ shortcutOddCount (l + 1) m) * m := by
      calc _ ≤ _ := b
        _ ≤ 3 ^ shortcutOddCount (l + 1) m * (3 * m) := Nat.mul_le_mul_left _ e
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right this hm
  apply le_of_sq_le_sq _ (by positivity)
  rw [← pow_mul, mul_pow, ← pow_mul, mul_comm (l + 1) 2, mul_comm (shortcutOddCount (l + 1) m) 2,
    pow_mul, pow_mul, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  exact_mod_cast c

theorem dominate_block (l : ℕ) :
    (((Ico (2 ^ l) (2 ^ (l + 1))).filter fun m => m ≤ shortcutStep^[l + 1] m).card : ℝ) *
      (Real.sqrt 2) ^ (l + 1) ≤ Real.sqrt 3 * (1 + Real.sqrt 3) ^ (l + 1) := by
  set S := (Ico (2 ^ l) (2 ^ (l + 1))).filter fun m => m ≤ shortcutStep^[l + 1] m
  calc (S.card : ℝ) * (Real.sqrt 2) ^ (l + 1)
      = ∑ _m ∈ S, (Real.sqrt 2) ^ (l + 1) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ S, Real.sqrt 3 * (Real.sqrt 3) ^ shortcutOddCount (l + 1) m := by
        apply sum_le_sum
        intro m hm
        rw [mem_filter, mem_Ico] at hm
        exact weight_of_high hm.1.1 hm.2
    _ ≤ ∑ m ∈ range (2 ^ (l + 1) * 1), Real.sqrt 3 * (Real.sqrt 3) ^ shortcutOddCount (l + 1) m := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
        intro m hm
        rw [mem_filter, mem_Ico] at hm
        rw [mem_range, mul_one]
        exact hm.1.2
    _ = _ := by rw [← mul_sum, sum_shortcutOddCount_pow_dyadic, one_smul]

/-- The ratio `ρ = (1+√3)/(2√2) < 1`. -/
noncomputable def rho : ℝ := (1 + Real.sqrt 3) / (2 * Real.sqrt 2)

theorem rho_pos : 0 < rho := by unfold rho; positivity

theorem rho_lt_one : rho < 1 := by
  unfold rho
  rw [div_lt_one (by positivity)]
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have p3 := Real.sqrt_nonneg 3
  have p2 := Real.sqrt_nonneg 2
  have l3 : Real.sqrt 3 < 2 := by nlinarith
  nlinarith

theorem dom_block_sum (l : ℕ) :
    ∑ m ∈ Ico (2 ^ l) (2 ^ (l + 1)), dom m ≤ 10 * Real.sqrt 3 * rho ^ (l + 1) := by
  set S := (Ico (2 ^ l) (2 ^ (l + 1))).filter fun m => m ≤ shortcutStep^[l + 1] m
  have e : ∑ m ∈ Ico (2 ^ l) (2 ^ (l + 1)), dom m = ∑ m ∈ S, fee m := by
    rw [sum_filter]
    apply sum_congr rfl
    intro m hm
    rw [mem_Ico] at hm
    have : Nat.log 2 m = l := Nat.log_eq_of_pow_le_of_lt_pow hm.1 hm.2
    simp only [dom, this]
  rw [e]
  have hb := dominate_block l
  have s2 : 0 < (Real.sqrt 2) ^ (l + 1) := by positivity
  calc ∑ m ∈ S, fee m ≤ ∑ _m ∈ S, (5 : ℝ) / 2 ^ l := by
        apply sum_le_sum
        intro m hm
        rw [mem_filter, mem_Ico] at hm
        exact fee_le hm.1.1
    _ = (S.card : ℝ) * (5 / 2 ^ l) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (Real.sqrt 3 * (1 + Real.sqrt 3) ^ (l + 1) / (Real.sqrt 2) ^ (l + 1)) * (5 / 2 ^ l) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [le_div_iff₀ s2]
        exact hb
    _ = 10 * Real.sqrt 3 * rho ^ (l + 1) := by
        unfold rho
        rw [div_pow, mul_pow, pow_succ 2 l]
        field_simp
        ring

theorem dom_range_sum (L : ℕ) :
    ∑ m ∈ range (2 ^ L), dom m ≤ ∑ l ∈ range L, 10 * Real.sqrt 3 * rho ^ (l + 1) := by
  induction L with
  | zero => simp [dom, fee]
  | succ L ih =>
    rw [← sum_range_add_sum_Ico _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ L)),
      sum_range_succ]
    exact add_le_add ih (dom_block_sum L)

theorem geom_summable : Summable fun l : ℕ => 10 * Real.sqrt 3 * rho ^ (l + 1) := by
  have := (summable_geometric_of_lt_one rho_pos.le rho_lt_one).mul_left (10 * Real.sqrt 3 * rho)
  refine this.congr fun l => ?_
  ring

theorem dom_range_le (N : ℕ) :
    ∑ m ∈ range N, dom m ≤ ∑' l, 10 * Real.sqrt 3 * rho ^ (l + 1) := by
  calc ∑ m ∈ range N, dom m ≤ ∑ m ∈ range (2 ^ N), dom m :=
        sum_le_sum_of_subset_of_nonneg (range_mono Nat.lt_two_pow_self.le)
          (fun m _ _ => dom_nonneg m)
    _ ≤ _ := (dom_range_sum N).trans
        (geom_summable.sum_le_tsum _ (fun l _ => by have := rho_pos; positivity))

/-- **Domination (Lemma 1).** -/
theorem dom_summable : Summable dom :=
  summable_of_sum_range_le dom_nonneg dom_range_le

/-- An alive old start below `2^k`, at a horizon `j ≥ k`, is counted by `dom`. -/
theorem dom_eq_fee {m k j : ℕ} (hm : 0 < m) (hk : m < 2 ^ k) (hj : k ≤ j) (a : Alive0 j m) :
    dom m = fee m := by
  have : Nat.log 2 m < k := Nat.log_lt_of_lt_pow (by omega) hk
  unfold dom
  rw [if_pos (a.1 _ (by omega))]

theorem pterm_le_dom (m : ℕ) : pterm m ≤ dom m := by
  unfold pterm
  split_ifs with h
  · unfold dom; rw [if_pos (h.2 _)]
  · exact dom_nonneg m

theorem pterm_nonneg (m : ℕ) : 0 ≤ pterm m := by
  unfold pterm; split_ifs
  · exact fee_nonneg m
  · exact le_rfl

theorem pterm_summable : Summable pterm :=
  Summable.of_nonneg_of_le pterm_nonneg pterm_le_dom dom_summable

/-! ## Lemma 2: `A₀(k, j_k) → P∞` -/

theorem A0_eq_tsum (k j : ℕ) :
    A0 k j = ∑' m, if m < 2 ^ k then (if m % 4 = 3 ∧ Alive0 j m then fee m else 0) else 0 := by
  rw [tsum_eq_sum (s := range (2 ^ k))]
  · unfold A0
    apply sum_congr rfl
    intro m hm
    rw [if_pos (mem_range.mp hm)]
  · intro m hm
    rw [if_neg (fun h => hm (mem_range.mpr h))]

/-- **Lemma 2.** For any horizons `j k ≥ k`, `A₀(k, j k) → P∞`. -/
theorem A0_tendsto (j : ℕ → ℕ) (hj : ∀ k, k ≤ j k) :
    Tendsto (fun k => A0 k (j k)) atTop (𝓝 Pinf) := by
  simp only [A0_eq_tsum]
  apply tendsto_tsum_of_dominated_convergence dom_summable
  · intro m
    apply tendsto_const_nhds.congr'
    by_cases hp : Permanent m
    · filter_upwards [eventually_ge_atTop m] with k hk
      have : m < 2 ^ k := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) hk)
      simp only [pterm, if_pos this, permanent_alive0 hp, hp, and_true]
    · obtain ⟨s, hs⟩ : ∃ s, shortcutStep^[s] m < m := by
        by_contra h
        push_neg at h
        exact hp h
      filter_upwards [eventually_ge_atTop s] with k hk
      have na := not_alive0 hs (hk.trans (hj k))
      simp only [pterm, hp, na, and_false, if_false, ite_self]
  · refine Eventually.of_forall fun k m => ?_
    rw [Real.norm_eq_abs]
    split_ifs with h1 h2
    · rw [abs_of_nonneg (fee_nonneg m)]
      have hm : 0 < m := by omega
      rw [dom_eq_fee hm h1 (hj k) h2.2]
    · simpa using dom_nonneg m
    · simpa using dom_nonneg m

theorem A0_diag_tendsto : Tendsto (fun k => A0 k k) atTop (𝓝 Pinf) :=
  A0_tendsto id (fun _ => le_rfl)

/-! ## Lemma 3: loss summability -/

/-- The loss indicator: alive at `k`, dead at `k+2`. -/
noncomputable def lossTerm (k m : ℕ) : ℝ :=
  if m < 2 ^ k ∧ m % 4 = 3 ∧ Alive0 k m ∧ ¬ Alive0 (k + 2) m then fee m else 0

theorem lossTerm_nonneg (k m : ℕ) : 0 ≤ lossTerm k m := by
  unfold lossTerm; split_ifs
  · exact fee_nonneg m
  · exact le_rfl

theorem loss_eq (k : ℕ) : A0 k k - A0 k (k + 2) = ∑ m ∈ range (2 ^ k), lossTerm k m := by
  unfold A0
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro m hm
  have hm' := mem_range.mp hm
  unfold lossTerm
  by_cases h4 : m % 4 = 3 <;> by_cases a : Alive0 k m <;> by_cases b : Alive0 (k + 2) m <;>
    simp [h4, a, b, hm']
  exact absurd (alive0_anti (by omega) b) a

theorem loss_nonneg (k : ℕ) : 0 ≤ A0 k k - A0 k (k + 2) := by
  rw [loss_eq]
  exact sum_nonneg fun m _ => lossTerm_nonneg k m

/-- A start is lost at most at two values of `k`. -/
theorem loss_card_le_two (m K : ℕ) :
    ((range K).filter fun k => m < 2 ^ k ∧ m % 4 = 3 ∧ Alive0 k m ∧ ¬ Alive0 (k + 2) m).card ≤ 2 := by
  set S := (range K).filter fun k => m < 2 ^ k ∧ m % 4 = 3 ∧ Alive0 k m ∧ ¬ Alive0 (k + 2) m
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h]; simp
  · have hsub : S ⊆ {S.min' h, S.min' h + 1} := by
      intro k hk
      have h0 := S.min'_le k hk
      have hk0 := (mem_filter.mp (S.min'_mem h)).2
      have hk' := (mem_filter.mp hk).2
      rw [mem_insert, mem_singleton]
      by_contra hne
      push_neg at hne
      exact hk0.2.2.2 (alive0_anti (by omega) hk'.2.2.1)
    exact (card_le_card hsub).trans (card_le_two)

theorem loss_column (m K : ℕ) : ∑ k ∈ range K, lossTerm k m ≤ 2 * dom m := by
  set S := (range K).filter fun k => m < 2 ^ k ∧ m % 4 = 3 ∧ Alive0 k m ∧ ¬ Alive0 (k + 2) m
  have e : ∑ k ∈ range K, lossTerm k m = ∑ _k ∈ S, fee m := by
    rw [sum_filter]; rfl
  rw [e, sum_const, nsmul_eq_mul]
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h]; simpa using dom_nonneg m
  · obtain ⟨k, hk⟩ := h
    have hk' := (mem_filter.mp hk).2
    rw [dom_eq_fee (by omega) hk'.1 le_rfl hk'.2.2.1]
    have c : ((S.card : ℕ) : ℝ) ≤ 2 := by exact_mod_cast loss_card_le_two m K
    nlinarith [fee_nonneg m]

/-- **Lemma 3.** The losses `A₀(k,k) - A₀(k,k+2)` are summable. -/
theorem loss_summable : Summable fun k => A0 k k - A0 k (k + 2) := by
  refine summable_of_sum_range_le loss_nonneg (c := 2 * ∑' m, dom m) fun K => ?_
  have e : ∀ k ∈ range K, A0 k k - A0 k (k + 2) = ∑ m ∈ range (2 ^ K), lossTerm k m := by
    intro k hk
    rw [loss_eq]
    apply sum_subset (range_mono (Nat.pow_le_pow_right (by norm_num) (mem_range.mp hk).le))
    intro m _ hm
    unfold lossTerm
    rw [if_neg (fun h => hm (mem_range.mpr h.1))]
  rw [sum_congr rfl e, sum_comm]
  calc ∑ m ∈ range (2 ^ K), ∑ k ∈ range K, lossTerm k m
      ≤ ∑ m ∈ range (2 ^ K), 2 * dom m := sum_le_sum fun m _ => loss_column m K
    _ = 2 * ∑ m ∈ range (2 ^ K), dom m := by rw [mul_sum]
    _ ≤ 2 * ∑' m, dom m := by
        have := dom_summable.sum_le_tsum (range (2 ^ K)) (fun m _ => dom_nonneg m)
        linarith

/-! ## `P∞ = 0 ↔ Collatz` and `P∞ = 0 ⇒ O5` -/

theorem Pinf_nonneg : 0 ≤ Pinf := tsum_nonneg pterm_nonneg

theorem Pinf_zero_iff_no_permanent : Pinf = 0 ↔ ∀ m, m % 4 = 3 → ¬ Permanent m := by
  have hs := pterm_summable.hasSum
  constructor
  · intro h0 m h4 hp
    rw [Pinf] at h0
    rw [h0, hasSum_zero_iff_of_nonneg pterm_nonneg] at hs
    have := congrFun hs m
    simp only [pterm, h4, hp, and_self, if_true, Pi.zero_apply] at this
    exact absurd this (fee_pos (by omega)).ne'
  · intro h
    have : pterm = 0 := funext fun m => by
      unfold pterm
      rw [if_neg (fun hm => h m hm.1 hm.2)]
      rfl
    rw [Pinf, this]
    simp

theorem collatzT_iff_no_permanent : CollatzT ↔ ∀ m, m % 4 = 3 → ¬ Permanent m := by
  constructor
  · intro h m h4 hp
    obtain ⟨s, hs⟩ := h m (by omega)
    have := hp s
    omega
  · intro h n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases h1 : n = 1
      · exact ⟨0, h1⟩
      by_cases hd : ∃ s, shortcutStep^[s] n < n
      · obtain ⟨s, hs⟩ := hd
        obtain ⟨r, hr⟩ := ih _ hs (iterate_pos (by omega) s)
        exact ⟨r + s, by rw [Function.iterate_add_apply, hr]⟩
      · push_neg at hd
        exfalso
        rcases Nat.even_or_odd n with he | ho
        · have := hd 1
          obtain ⟨r, rfl⟩ := he
          simp [shortcutStep] at this
          omega
        · by_cases h4 : n % 4 = 3
          · exact h n h4 hd
          · have h41 : n % 4 = 1 := by obtain ⟨r, rfl⟩ := ho; omega
            have := hd 2
            obtain ⟨t, rfl⟩ : ∃ t, n = 4 * t + 1 := ⟨n / 4, by omega⟩
            have e1 : shortcutStep (4 * t + 1) = 6 * t + 2 := by
              unfold shortcutStep
              rw [if_neg (by rw [Nat.not_even_iff_odd]; exact ⟨2 * t, by ring⟩)]
              omega
            have e2 : shortcutStep (6 * t + 2) = 3 * t + 1 := by
              unfold shortcutStep
              rw [if_pos ⟨3 * t + 1, by ring⟩]
              omega
            simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, e1, e2] at this
            omega

/-- **`P∞ = 0 ↔ Collatz`** (shortcut form). -/
theorem Pinf_zero_iff_collatzT : Pinf = 0 ↔ CollatzT :=
  Pinf_zero_iff_no_permanent.trans collatzT_iff_no_permanent.symm

/-- The shortcut form gives the official statement. -/
theorem collatz_of_collatzT (h : CollatzT) (n : ℕ) (hn : 0 < n) :
    ∃ m, collatzStep^[m] n = 1 := by
  obtain ⟨s, hs⟩ := h n hn
  obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate s n
  exact ⟨i, hi.trans hs⟩

/-- **H5, converse direction.** Zero permanent mass gives O5 (vacuously, from Lemma 2). -/
theorem O5_of_Pinf_zero (h : Pinf = 0) : O5 := by
  intro ε hε
  have t := A0_diag_tendsto
  rw [h] at t
  obtain ⟨K, hK⟩ := eventually_atTop.mp (t.eventually (gt_mem_nhds hε))
  refine ⟨fun i => K + i, 0, fun a b hab => by simp only; omega, le_rfl, fun i hi => ?_⟩
  exact absurd (hK (K + i) (by omega)) (not_lt.mpr hi.le)

theorem O5_of_collatzT (h : CollatzT) : O5 := O5_of_Pinf_zero (Pinf_zero_iff_collatzT.mpr h)

#print axioms dom_summable
#print axioms A0_tendsto
#print axioms loss_summable
#print axioms Pinf_zero_iff_collatzT
#print axioms O5_of_Pinf_zero

end CollatzConjecture.OldStartPermanentMass
