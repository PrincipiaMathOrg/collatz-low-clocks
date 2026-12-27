import Mathlib
import Collatz.Community.Ledger.AdjacentMergeFraction
import Collatz.Community.Ledger.NeighbourSlopeWalk

/-!
# The merging theorem: `x` and `x + u` have merging Collatz orbits for almost every `x`

`merging_theorem`: for every gap `u`, the starts `x` for which the shortcut orbits of `x` and `x + u`
never agree at a common time have natural density zero. `label_agree`: a set invariant under the
shortcut map almost never separates `x` from `x + u`.

Paper proofs of this were known before: n-11bdcbd5b3 pages 8-9, W (7) of n-94f0448673 (audited in
n-97c83adc70), and the references given there. The proof here is organised differently and uses no
hitting times and no measure on the 2-adic integers:

1. After `k` steps the class of `r` mod `2^k` has a state `(s, c)`: the arms are `A` and `3^s A + c`,
   up to exchange. Its two child classes have the two states `c0 (s,c)`, `c1 (s,c)`
   (`state_children`). So the share of unmerged classes is `pr k (0,u)`, an average over paths in a
   binary graph (`sum_state`), and its limit `lim` is harmonic.
2. `height_exists`: the function `√|c| (5/9)^s + (35/36)^s wt(s,c) + s + K (1 - (71/72)^s)` has finite
   sublevel sets and drops on average outside finitely many states. Here `wt` is the exact mean
   waiting time for the two parities to differ.
3. By the maximum principle `lim` attains its maximum at a state `(0,c)`. From there a merger can be
   reached, and `lim` is constant along the way, so the maximum is `0`.

Only the qualitative statement is proved, with no rate. The result is blind to labels: it does not
say that any orbit reaches `1`, and it excludes neither cycles nor divergent orbits.
-/

namespace CollatzConjecture.MergingTheorem
open NeighbourSlopeWalk AdjacentMergeFraction

/-! ## The state graph -/

/-- The state `(s, c)`: the two arms are `A` and `3^s A + c`. At `s = 0` only `|c|` matters. -/
def nrm (s : ℕ) (c : ℤ) : ℕ × ℤ := if s = 0 then (0, |c|) else (s, c)

/-- The next state if the base `A` is even. -/
def c0 (q : ℕ × ℤ) : ℕ × ℤ := if 2 ∣ q.2 then (q.1, q.2 / 2) else (q.1 + 1, (3 * q.2 + 1) / 2)

/-- The next state if the base `A` is odd. -/
def c1 (q : ℕ × ℤ) : ℕ × ℤ :=
  if 2 ∣ q.2 then (q.1, (3 * q.2 + 1 - 3 ^ q.1) / 2)
  else if q.1 = 0 then (1, (1 - 3 * q.2) / 2) else nrm (q.1 - 1) ((q.2 - 3 ^ (q.1 - 1)) / 2)

/-- The share of paths of length `k` from `q` that are not at `(0,0)`. -/
noncomputable def pr : ℕ → ℕ × ℤ → ℝ
  | 0, q => if q = (0, 0) then 0 else 1
  | k + 1, q => (pr k (c0 q) + pr k (c1 q)) / 2

lemma pr_zero (k : ℕ) : pr k (0, 0) = 0 := by
  induction k with
  | zero => simp [pr]
  | succ k ih => simp [pr, c0, c1, ih]

lemma pr_bd (k : ℕ) : ∀ q, 0 ≤ pr k q ∧ pr k q ≤ 1 := by
  induction k with
  | zero => intro q; unfold pr; split_ifs <;> norm_num
  | succ k ih =>
    intro q
    have a := ih (c0 q); have b := ih (c1 q)
    unfold pr; constructor <;> linarith

lemma pr_anti (k : ℕ) : ∀ q, pr (k + 1) q ≤ pr k q := by
  induction k with
  | zero =>
    intro q
    by_cases h : q = (0, 0)
    · subst h; rw [pr_zero, pr_zero]
    · have := (pr_bd 1 q).2; simpa [pr, h] using this
  | succ k ih =>
    intro q
    have a := ih (c0 q)
    have b := ih (c1 q)
    change (pr (k + 1) (c0 q) + pr (k + 1) (c1 q)) / 2 ≤ (pr k (c0 q) + pr k (c1 q)) / 2
    linarith

noncomputable def lim (q : ℕ × ℤ) : ℝ := ⨅ k, pr k q

lemma lim_tendsto (q : ℕ × ℤ) : Filter.Tendsto (fun k => pr k q) Filter.atTop (nhds (lim q)) :=
  tendsto_atTop_ciInf (antitone_nat_of_succ_le fun k => pr_anti k q)
    ⟨0, by rintro _ ⟨k, rfl⟩; exact (pr_bd k q).1⟩

lemma lim_harm (q : ℕ × ℤ) : lim q = (lim (c0 q) + lim (c1 q)) / 2 :=
  tendsto_nhds_unique ((Filter.tendsto_add_atTop_iff_nat 1).mpr (lim_tendsto q))
    (((lim_tendsto (c0 q)).add (lim_tendsto (c1 q))).div_const 2)

lemma lim_le_one (q : ℕ × ℤ) : lim q ≤ 1 :=
  le_of_tendsto (lim_tendsto q) (Filter.Eventually.of_forall fun k => (pr_bd k q).2)

lemma lim_zero : lim (0, 0) = 0 :=
  tendsto_nhds_unique (lim_tendsto _) (by simp [pr_zero])

/-! ## The maximum principle -/

lemma max_principle (V : ℕ × ℤ → ℝ) (F : Finset (ℕ × ℤ)) (hF : F.Nonempty) (hV : ∀ q, 0 ≤ V q)
    (hfin : ∀ B, {q | V q ≤ B}.Finite)
    (hsup : ∀ q ∉ F, V (c0 q) + V (c1 q) < 2 * V q) :
    ∃ q ∈ F, ∀ x, lim x ≤ lim q := by
  obtain ⟨q, hq, hm⟩ := F.exists_max_image lim hF
  refine ⟨q, hq, fun x => ?_⟩
  by_contra! hx
  obtain ⟨ε, he, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ lim q < lim x - ε * V x := by
    refine ⟨(lim x - lim q) / (2 * (V x + 1)), by have := hV x; have := sub_pos.mpr hx; positivity, ?_⟩
    have h1 : 0 < V x + 1 := by linarith [hV x]
    have : (lim x - lim q) / (2 * (V x + 1)) * V x ≤ (lim x - lim q) / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [hV x]
    linarith
  set φ := fun y => lim y - ε * V y
  have fin : {y | φ x ≤ φ y}.Finite := by
    refine (hfin ((1 - φ x) / ε)).subset fun y hy => ?_
    have h1 := lim_le_one y
    have hy : φ x ≤ lim y - ε * V y := hy
    change V y ≤ _
    rw [le_div_iff₀ he]; linarith
  obtain ⟨y, hy, hmax⟩ := Set.exists_max_image _ φ fin ⟨x, le_refl (φ x)⟩
  have ally : ∀ z, φ z ≤ φ y := fun z => by
    by_cases h : φ x ≤ φ z
    · exact hmax z h
    · exact (not_le.mp h).le.trans hy
  have yF : y ∉ F := fun h => by
    have h1 := hm y h
    have h2 : φ x ≤ lim y - ε * V y := hy
    have h3 := mul_nonneg he.le (hV y)
    have h4 : lim q < φ x := hε
    linarith
  have a : lim (c0 y) - ε * V (c0 y) ≤ lim y - ε * V y := ally _
  have b : lim (c1 y) - ε * V (c1 y) ≤ lim y - ε * V y := ally _
  have c := lim_harm y
  have d := mul_lt_mul_of_pos_left (hsup y yF) he
  linarith

/-! ## Every state with equal slopes can reach a merger -/

lemma max_child {q : ℕ × ℤ} (h : ∀ x, lim x ≤ lim q) :
    lim (c0 q) = lim q ∧ lim (c1 q) = lim q := by
  have a := h (c0 q); have b := h (c1 q); have c := lim_harm q
  constructor <;> linarith

lemma reach_one (M : ℝ) (hM : ∀ x, lim x ≤ M) : ∀ e : ℕ, 0 < e → lim (1, (e : ℤ)) = M →
    ∃ n : ℕ, 2 * n + 1 ≤ e ∧ lim (0, (n : ℤ)) = M := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    intro he hl
    have hc := max_child (q := (1, (e : ℤ))) (fun x => (hM x).trans hl.ge)
    rcases Nat.even_or_odd' e with ⟨n, rfl | rfl⟩
    · have : c0 (1, ((2 * n : ℕ) : ℤ)) = (1, (n : ℤ)) := by
        simp [c0]
      rw [this] at hc
      obtain ⟨j, h1, h2⟩ := ih n (by omega) (by omega) (hc.1.trans hl)
      exact ⟨j, by omega, h2⟩
    · have : c1 (1, ((2 * n + 1 : ℕ) : ℤ)) = (0, (n : ℤ)) := by
        have h1 : ¬ (2 : ℤ) ∣ ((2 * n + 1 : ℕ) : ℤ) := by omega
        simp only [c1, if_neg h1, nrm]
        push_cast
        simp
      rw [this] at hc
      exact ⟨n, le_rfl, hc.2.trans hl⟩

lemma reach_zero (M : ℝ) (hM : ∀ x, lim x ≤ M) : ∀ n : ℕ, lim (0, (n : ℤ)) = M → M = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hl
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [← hl]; exact lim_zero
    have hc := max_child (q := (0, (n : ℤ))) (fun x => (hM x).trans hl.ge)
    rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
    · have : c0 (0, ((2 * j : ℕ) : ℤ)) = (0, (j : ℤ)) := by simp [c0]
      rw [this] at hc
      exact ih j (by omega) (hc.1.trans hl)
    · have : c0 (0, ((2 * j + 1 : ℕ) : ℤ)) = (1, ((3 * j + 2 : ℕ) : ℤ)) := by
        have h1 : ¬ (2 : ℤ) ∣ ((2 * j + 1 : ℕ) : ℤ) := by omega
        simp only [c0, if_neg h1, zero_add]
        congr 1; omega
      rw [this] at hc
      obtain ⟨i, h1, h2⟩ := reach_one M hM _ (by omega) (hc.1.trans hl)
      exact ih i (by omega) h2

/-- If a height function exists, every state merges almost surely. -/
theorem lim_eq_zero_of_height (V : ℕ × ℤ → ℝ) (R : ℕ) (hV : ∀ q, 0 ≤ V q)
    (hfin : ∀ B, {q | V q ≤ B}.Finite)
    (hsup : ∀ q : ℕ × ℤ, ¬ (q.1 = 0 ∧ |q.2| ≤ R) → V (c0 q) + V (c1 q) < 2 * V q) (c : ℕ) :
    lim (0, (c : ℤ)) = 0 := by
  classical
  obtain ⟨⟨s, d⟩, hq, hm⟩ := max_principle V ((Finset.Icc (-(R : ℤ)) R).image fun d => (0, d))
    ⟨(0, 0), by simp⟩ hV hfin (fun q hq => hsup q fun h => hq (by
      obtain ⟨s, d⟩ := q
      obtain ⟨h1, h2⟩ := h
      simp only at h1 h2; subst h1
      exact Finset.mem_image.mpr ⟨d, Finset.mem_Icc.mpr (abs_le.mp h2), rfl⟩))
  obtain ⟨d', _, e⟩ := Finset.mem_image.mp hq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  have M0 : lim (0, d') = 0 := by
    rcases le_total 0 d' with h | h
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
      exact reach_zero _ hm n rfl
    · -- negative offset: one child has a nonnegative offset, or we halve
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr h)
      obtain rfl : d' = -(n : ℤ) := by omega
      clear hq e h hn
      suffices H : ∀ M : ℝ, (∀ x, lim x ≤ M) → ∀ n : ℕ, lim (0, -(n : ℤ)) = M → M = 0 from
        H _ hm n rfl
      intro M hM n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hl
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · rw [← hl]; simpa using lim_zero
        have hc := max_child (q := (0, -(n : ℤ))) (fun x => (hM x).trans hl.ge)
        rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
        · have : c0 (0, -((2 * j : ℕ) : ℤ)) = (0, -(j : ℤ)) := by
            have h1 : (2 : ℤ) ∣ -((2 * j : ℕ) : ℤ) := by omega
            simp only [c0, if_pos h1]; congr 1; omega
          rw [this] at hc
          exact ih j (by omega) (hc.1.trans hl)
        · have : c1 (0, -((2 * j + 1 : ℕ) : ℤ)) = (1, ((3 * j + 2 : ℕ) : ℤ)) := by
            have h1 : ¬ (2 : ℤ) ∣ -((2 * j + 1 : ℕ) : ℤ) := by omega
            simp only [c1, if_neg h1, if_true]; congr 1; omega
          rw [this] at hc
          obtain ⟨i, _, h2⟩ := reach_one M hM _ (by omega) (hc.2.trans hl)
          exact reach_zero M hM i h2
  exact le_antisymm (M0 ▸ hm _) (ge_of_tendsto (lim_tendsto _)
    (Filter.Eventually.of_forall fun k => (pr_bd k _).1))

/-! ## The height function -/

/-- Mean waiting time for a parity disagreement, from offset `c`, when `3^s - 1 = 2^v m`, `m` odd. -/
def wt (v : ℕ) (c : ℤ) : ℤ :=
  1 + ∑ j ∈ Finset.range v, (if (2 : ℤ) ^ (j + 1) ∣ c then 1 else 0) + if (2 : ℤ) ^ v ∣ c then 1 else 0

lemma one_le_wt (v : ℕ) (c : ℤ) : 1 ≤ wt v c := by
  unfold wt
  have : (0 : ℤ) ≤ ∑ j ∈ Finset.range v, (if (2 : ℤ) ^ (j + 1) ∣ c then 1 else 0) :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  split_ifs <;> omega

lemma wt_le (v : ℕ) (c : ℤ) : wt v c ≤ v + 2 := by
  unfold wt
  have : ∑ j ∈ Finset.range v, (if (2 : ℤ) ^ (j + 1) ∣ c then (1 : ℤ) else 0) ≤ v := by
    refine (Finset.sum_le_sum fun j _ => (show _ ≤ (1 : ℤ) by split_ifs <;> norm_num)).trans ?_
    simp
  split_ifs <;> omega

lemma wt_half (v : ℕ) (c : ℤ) : wt v c = 1 + ∑ j ∈ Finset.range v,
      (if (2 : ℤ) ^ (j + 2) ∣ 2 * c then 1 else 0) + if (2 : ℤ) ^ (v + 1) ∣ 2 * c then 1 else 0 := by
  have h : ∀ j : ℕ, ((2 : ℤ) ^ (j + 1) ∣ 2 * c) ↔ (2 : ℤ) ^ j ∣ c := fun j => by
    rw [pow_succ, mul_comm]; exact mul_dvd_mul_iff_left two_ne_zero
  unfold wt
  simp only [h, show ∀ j : ℕ, j + 2 = (j + 1) + 1 from fun _ => rfl]

lemma wt_shift (v : ℕ) (e : ℤ) (he : 2 ∣ e) :
    ∑ j ∈ Finset.range v, (if (2 : ℤ) ^ (j + 2) ∣ e then (1 : ℤ) else 0) =
      ∑ j ∈ Finset.range v, (if (2 : ℤ) ^ (j + 1) ∣ e then 1 else 0) - 1 +
        if (2 : ℤ) ^ (v + 1) ∣ e then 1 else 0 := by
  have h1 := Finset.sum_range_succ (fun j => if (2 : ℤ) ^ (j + 1) ∣ e then (1 : ℤ) else 0) v
  have h2 := Finset.sum_range_succ' (fun j => if (2 : ℤ) ^ (j + 1) ∣ e then (1 : ℤ) else 0) v
  simp only [zero_add, pow_one, if_pos he] at h2
  simp only [show ∀ j : ℕ, j + 1 + 1 = j + 2 from fun _ => rfl] at h2
  linarith

/-- The waiting time drops by one on average at every shared step. -/
lemma wt_step (v : ℕ) (m c a b : ℤ) (hm : Odd m) (ha : 2 * a = c)
    (hb : 2 * b = 3 * c - 2 ^ v * m) (h2 : (2 : ℤ) ∣ 2 ^ v * m) :
    wt v a + wt v b + 2 = 2 * wt v c := by
  have hc : (2 : ℤ) ∣ c := ⟨a, ha.symm⟩
  have hd : ∀ j ≤ v, ((2 : ℤ) ^ j ∣ 3 * c - 2 ^ v * m) ↔ (2 : ℤ) ^ j ∣ c := fun j hj => by
    have h1 : (2 : ℤ) ^ j ∣ 2 ^ v * m := (pow_dvd_pow 2 hj).mul_right m
    rw [dvd_sub_left h1]
    have cop : IsCoprime ((2 : ℤ) ^ j) 3 := IsCoprime.pow_left (by norm_num)
    exact ⟨cop.dvd_of_dvd_mul_left, fun h => h.mul_left 3⟩
  rw [wt_half v a, wt_half v b, ha, hb, wt_shift v c hc,
    wt_shift v _ (dvd_sub (hc.mul_left 3) h2)]
  have sc : ∑ j ∈ Finset.range v, (if (2 : ℤ) ^ (j + 1) ∣ 3 * c - 2 ^ v * m then (1 : ℤ) else 0) =
      ∑ j ∈ Finset.range v, if (2 : ℤ) ^ (j + 1) ∣ c then 1 else 0 :=
    Finset.sum_congr rfl fun j hj => if_congr (hd (j + 1) (Finset.mem_range.mp hj)) rfl rfl
  rw [sc]
  have key : (if (2 : ℤ) ^ (v + 1) ∣ c then (1 : ℤ) else 0) +
      (if (2 : ℤ) ^ (v + 1) ∣ 3 * c - 2 ^ v * m then 1 else 0) = if (2 : ℤ) ^ v ∣ c then 1 else 0 := by
    have p : (2 : ℤ) ^ v ≠ 0 := by positivity
    by_cases h : (2 : ℤ) ^ v ∣ c
    · obtain ⟨e, rfl⟩ := h
      rw [show 3 * (2 ^ v * e) - 2 ^ v * m = 2 ^ v * (3 * e - m) by ring, pow_succ]
      simp only [mul_dvd_mul_iff_left p, dvd_mul_right, if_true]
      obtain ⟨n, rfl⟩ := hm
      split_ifs <;> omega
    · have h1 : ¬ (2 : ℤ) ^ (v + 1) ∣ c := fun h' => h ((pow_dvd_pow 2 (Nat.le_succ v)).trans h')
      have h2 : ¬ (2 : ℤ) ^ (v + 1) ∣ 3 * c - 2 ^ v * m := fun h' =>
        h ((hd v le_rfl).mp ((pow_dvd_pow 2 (Nat.le_succ v)).trans h'))
      simp [h, h1, h2]
  unfold wt
  linarith

lemma val_exists : ∃ v : ℕ → ℕ, ∀ s, 1 ≤ s → v s ≤ 2 * s - 1 ∧ ∃ m : ℤ, Odd m ∧
    (3 : ℤ) ^ s - 1 = 2 ^ v s * m := by
  have : ∀ s : ℕ, ∃ v : ℕ, 1 ≤ s → v ≤ 2 * s - 1 ∧ ∃ m : ℤ, Odd m ∧ (3 : ℤ) ^ s - 1 = 2 ^ v * m := by
    intro s
    by_cases hs : 1 ≤ s
    · have h3 : 1 < 3 ^ s := Nat.one_lt_pow (by omega) (by norm_num)
      obtain ⟨v, m, hm, e⟩ := Nat.exists_eq_two_pow_mul_odd (show 3 ^ s - 1 ≠ 0 by omega)
      refine ⟨v, fun _ => ⟨?_, m, by exact_mod_cast hm, ?_⟩⟩
      · have h1 : 2 ^ v ≤ 3 ^ s - 1 := e ▸ Nat.le_mul_of_pos_right _ hm.pos
        have h2 : 3 ^ s ≤ 2 ^ (2 * s) := by
          rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) s
        have : v < 2 * s := (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).mp (by omega)
        omega
      · have : ((3 ^ s - 1 : ℕ) : ℤ) = 3 ^ s - 1 := by rw [Nat.cast_sub h3.le]; push_cast; rfl
        rw [← this, e]; push_cast; rfl
    · exact ⟨0, fun h => absurd h hs⟩
  choose v hv using this
  exact ⟨v, hv⟩

/-- The bounded concave part pays for the cost of the moves. -/
lemma pay_exists : ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ,
    (35 / 36 : ℝ) ^ n * (4 * n + 8) < K * (71 / 72) ^ n / 5184 := by
  have t1 := tendsto_self_mul_const_pow_of_lt_one (r := (70 / 71 : ℝ)) (by norm_num) (by norm_num)
  obtain ⟨B, hB⟩ := t1.bddAbove_range
  have B0 : 0 ≤ B := by simpa using hB ⟨0, rfl⟩
  refine ⟨5184 * (4 * B + 9), by positivity, fun n => ?_⟩
  have h1 : (n : ℝ) * (70 / 71) ^ n ≤ B := hB ⟨n, rfl⟩
  have h2 : (70 / 71 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h3 : (35 / 36 : ℝ) ^ n = (70 / 71) ^ n * (71 / 72) ^ n := by rw [← mul_pow]; norm_num
  have p : (0 : ℝ) < (71 / 72) ^ n := by positivity
  rw [h3]
  have : (70 / 71 : ℝ) ^ n * (4 * n + 8) < 4 * B + 9 := by nlinarith
  have := mul_lt_mul_of_pos_right this p
  linarith

lemma sqrt_big {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : z ≤ 3 / 2 * x + y / 2) :
    √z ≤ 1.2248 * √x + 0.7072 * √y := by
  have a := Real.sqrt_nonneg x; have b := Real.sqrt_nonneg y
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, mul_nonneg a b]

lemma sqrt_small {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : z ≤ x / 2 + y / 2) :
    √z ≤ 0.7072 * √x + 0.7072 * √y := by
  have a := Real.sqrt_nonneg x; have b := Real.sqrt_nonneg y
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, mul_nonneg a b]

lemma sqrt_three (s : ℕ) : √((3 : ℝ) ^ s) ≤ (7 / 4) ^ s := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [← pow_mul, mul_comm, pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) s

lemma lam_three (s : ℕ) : (5 / 9 : ℝ) ^ s * √((3 : ℝ) ^ s) ≤ (35 / 36) ^ s := by
  refine (mul_le_mul_of_nonneg_left (sqrt_three s) (by positivity)).trans (le_of_eq ?_)
  rw [← mul_pow]; norm_num

noncomputable def Vf (v : ℕ → ℕ) (K : ℝ) (s : ℕ) (c : ℤ) : ℝ :=
  √|(c : ℝ)| * (5 / 9) ^ s + (if s = 0 then 0 else (35 / 36) ^ s * (wt (v s) c : ℝ)) + s +
    K * (1 - (71 / 72) ^ s)

lemma Vf_nrm (v : ℕ → ℕ) (K : ℝ) (s : ℕ) (c : ℤ) :
    Vf v K (nrm s c).1 (nrm s c).2 = Vf v K s c := by
  unfold nrm
  split_ifs with h
  · subst h; simp [Vf]
  · rfl

lemma Vf_ge (v : ℕ → ℕ) (K : ℝ) (hK : 0 ≤ K) (s : ℕ) (c : ℤ) :
    √|(c : ℝ)| * (5 / 9) ^ s + s ≤ Vf v K s c := by
  unfold Vf
  have h1 : (0 : ℝ) ≤ if s = 0 then 0 else (35 / 36 : ℝ) ^ s * (wt (v s) c : ℝ) := by
    split_ifs
    · exact le_rfl
    · have : (1 : ℝ) ≤ wt (v s) c := by exact_mod_cast one_le_wt _ _
      positivity
  have h2 : (71 / 72 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have := mul_nonneg hK (sub_nonneg.mpr h2)
  linarith

lemma Vf_finite (v : ℕ → ℕ) (K : ℝ) (hK : 0 ≤ K) (B : ℝ) :
    {q : ℕ × ℤ | Vf v K q.1 q.2 ≤ B}.Finite := by
  obtain ⟨S, hS⟩ := exists_nat_ge B
  obtain ⟨C, hC⟩ := exists_nat_ge ((S / (5 / 9 : ℝ) ^ S) ^ 2)
  refine ((Set.finite_Iic S).prod (Set.finite_Icc (-(C : ℤ)) C)).subset ?_
  rintro ⟨s, c⟩ hq
  have h := (Vf_ge v K hK s c).trans (show Vf v K s c ≤ B from hq)
  have h0 : 0 ≤ √|(c : ℝ)| * (5 / 9) ^ s := by positivity
  have sS : s ≤ S := by exact_mod_cast (show (s : ℝ) ≤ S by linarith)
  refine ⟨sS, ?_⟩
  have p : (5 / 9 : ℝ) ^ S ≤ (5 / 9) ^ s := pow_le_pow_of_le_one (by norm_num) (by norm_num) sS
  have h1 : √|(c : ℝ)| ≤ S / (5 / 9) ^ S := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left p (Real.sqrt_nonneg |(c : ℝ)|)
    have : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    linarith
  have h2 : |(c : ℝ)| ≤ C := by
    rw [← Real.sq_sqrt (abs_nonneg (c : ℝ))]
    exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2).trans hC
  have h3 : |c| ≤ (C : ℤ) := by exact_mod_cast h2
  exact abs_le.mp h3

/-- **The height drops on average** outside `s = 0`, `|c| ≤ R`. -/
theorem height_exists : ∃ (V : ℕ × ℤ → ℝ) (R : ℕ), (∀ q, 0 ≤ V q) ∧ (∀ B, {q | V q ≤ B}.Finite) ∧
    ∀ q : ℕ × ℤ, ¬ (q.1 = 0 ∧ |q.2| ≤ R) → V (c0 q) + V (c1 q) < 2 * V q := by
  obtain ⟨v, hv⟩ := val_exists
  obtain ⟨K, hK, pay⟩ := pay_exists
  obtain ⟨R, hR⟩ := exists_nat_ge ((20 + 4 * K) ^ 2)
  refine ⟨fun q => Vf v K q.1 q.2, R, fun q => le_trans (by positivity) (Vf_ge v K hK q.1 q.2),
    Vf_finite v K hK, ?_⟩
  rintro ⟨s, c⟩ hq
  simp only at hq ⊢
  have ac := abs_nonneg (c : ℝ)
  have le1 := le_abs_self (c : ℝ)
  have le2 := neg_abs_le (c : ℝ)
  have q0 := Real.sqrt_nonneg |(c : ℝ)|
  have wle : ∀ s, 1 ≤ s → ∀ d, (wt (v s) d : ℝ) ≤ 2 * s + 1 := fun s hs d => by
    have h1 := wt_le (v s) d
    have h2 := (hv s hs).1
    have : wt (v s) d ≤ 2 * (s : ℤ) + 1 := by omega
    exact_mod_cast this
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hR' : ¬ |c| ≤ R := fun h => hq ⟨rfl, h⟩
    have big : (R : ℝ) < |(c : ℝ)| := by exact_mod_cast not_le.mp hR'
    have qb : 20 + 4 * K < √|(c : ℝ)| :=
      Real.lt_sqrt_of_sq_lt (hR.trans_lt big)
    by_cases h2 : (2 : ℤ) ∣ c
    · simp only [c0, c1, if_pos h2, pow_zero]
      obtain ⟨a, rfl⟩ := h2
      rw [Int.mul_ediv_cancel_left _ two_ne_zero,
        show 3 * (2 * a) + 1 - 1 = 2 * (3 * a) by ring, Int.mul_ediv_cancel_left _ two_ne_zero]
      have e1 : √|(a : ℝ)| ≤ 0.7072 * √|((2 * a : ℤ) : ℝ)| + 0.7072 * √0 :=
        sqrt_small (abs_nonneg _) le_rfl (by push_cast; rw [abs_mul]; norm_num)
      have e2 : √|((3 * a : ℤ) : ℝ)| ≤ 1.2248 * √|((2 * a : ℤ) : ℝ)| + 0.7072 * √0 :=
        sqrt_big (abs_nonneg _) le_rfl (by push_cast; rw [abs_mul, abs_mul]; norm_num; linarith)
      rw [Real.sqrt_zero] at e1 e2
      simp only [Vf, if_true, pow_zero]
      norm_num at *
      linarith
    · simp only [c0, c1, if_neg h2, if_true, zero_add]
      have child : ∀ d : ℤ, |(d : ℝ)| ≤ 3 / 2 * |(c : ℝ)| + 1 / 2 → Vf v K 1 d < √|(c : ℝ)| := by
        intro d hd
        have e := sqrt_big ac zero_le_one hd
        rw [Real.sqrt_one] at e
        have w1 := wle 1 le_rfl d
        simp only [Vf, if_neg one_ne_zero, pow_one]
        push_cast at w1 ⊢
        linarith
      have o : c % 2 = 1 := by omega
      have d1 : ((((3 * c + 1) / 2 : ℤ)) : ℝ) = (3 * c + 1) / 2 := by
        have : 2 * ((3 * c + 1) / 2) = 3 * c + 1 := by omega
        have : (2 : ℝ) * (((3 * c + 1) / 2 : ℤ) : ℝ) = 3 * c + 1 := by exact_mod_cast this
        linarith
      have d2 : ((((1 - 3 * c) / 2 : ℤ)) : ℝ) = (1 - 3 * c) / 2 := by
        have : 2 * ((1 - 3 * c) / 2) = 1 - 3 * c := by omega
        have : (2 : ℝ) * (((1 - 3 * c) / 2 : ℤ) : ℝ) = 1 - 3 * c := by exact_mod_cast this
        linarith
      have a1 := child _ (by rw [d1, abs_le]; constructor <;> linarith)
      have a2 := child _ (by rw [d2, abs_le]; constructor <;> linarith)
      have a3 : Vf v K 0 c = √|(c : ℝ)| := by simp [Vf]
      rw [a3]; linarith
  · have s0 : s ≠ 0 := by omega
    obtain ⟨hv1, m, hm, e3⟩ := hv s hs
    have odd3 : ∀ j : ℕ, (3 : ℤ) ^ j % 2 = 1 := fun j =>
      Int.odd_iff.mp ((by decide : Odd (3 : ℤ)).pow)
    have T0 : (0 : ℝ) < (35 / 36) ^ s := by positivity
    have L0 : (0 : ℝ) < (5 / 9) ^ s := by positivity
    by_cases h2 : (2 : ℤ) ∣ c
    · simp only [c0, c1, if_pos h2]
      have p3 := odd3 s
      set a := c / 2 with ha
      set b := (3 * c + 1 - 3 ^ s) / 2 with hb
      have ha' : 2 * a = c := by omega
      have hb' : 2 * b = 3 * c + 1 - 3 ^ s := by omega
      have ws := wt_step (v s) m c a b hm ha' (by linarith) (by rw [← e3]; omega)
      have ws' : (wt (v s) a : ℝ) + wt (v s) b + 2 = 2 * wt (v s) c := by exact_mod_cast ws
      have ra : (a : ℝ) = c / 2 := by
        have : (2 : ℝ) * a = c := by exact_mod_cast ha'
        linarith
      have rb : (b : ℝ) = (3 * c + 1 - 3 ^ s) / 2 := by
        have : (2 : ℝ) * b = 3 * c + 1 - 3 ^ s := by exact_mod_cast hb'
        linarith
      have t1 : (1 : ℝ) ≤ 3 ^ s := one_le_pow₀ (by norm_num)
      have e1 := sqrt_small (z := |(a : ℝ)|) ac le_rfl (by
        rw [ra, abs_le]; constructor <;> linarith)
      have e2 := sqrt_big (z := |(b : ℝ)|) ac (show (0 : ℝ) ≤ 3 ^ s by positivity) (by
        rw [rb, abs_le]; constructor <;> linarith)
      rw [Real.sqrt_zero] at e1
      have l3 := lam_three s
      have f1 := mul_le_mul_of_nonneg_right e1 L0.le
      have f2 := mul_le_mul_of_nonneg_right e2 L0.le
      have f3 : (35 / 36 : ℝ) ^ s * wt (v s) a + (35 / 36) ^ s * wt (v s) b + 2 * (35 / 36) ^ s =
          2 * ((35 / 36) ^ s * wt (v s) c) := by linear_combination (35 / 36 : ℝ) ^ s * ws'
      have f4 := mul_nonneg q0 L0.le
      simp only [Vf, if_neg s0]
      nlinarith
    · simp only [c0, c1, if_neg h2, if_neg s0, Vf_nrm]
      obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have p3 := odd3 n
      set a := (3 * c + 1) / 2 with ha
      set b := (c - 3 ^ n) / 2 with hb
      have ha' : 2 * a = 3 * c + 1 := by omega
      have hb' : 2 * b = c - 3 ^ n := by omega
      have ra : (a : ℝ) = (3 * c + 1) / 2 := by
        have : (2 : ℝ) * a = 3 * c + 1 := by exact_mod_cast ha'
        linarith
      have rb : (b : ℝ) = (c - 3 ^ n) / 2 := by
        have : (2 : ℝ) * b = c - 3 ^ n := by exact_mod_cast hb'
        linarith
      have t1 : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
      have e1 := sqrt_big (z := |(a : ℝ)|) ac zero_le_one (by
        rw [ra, abs_le]; constructor <;> linarith)
      have e2 := sqrt_small (z := |(b : ℝ)|) ac (show (0 : ℝ) ≤ 3 ^ n by positivity) (by
        rw [rb, abs_le]; constructor <;> linarith)
      rw [Real.sqrt_one] at e1
      have l3 := lam_three n
      have Ln : (0 : ℝ) < (5 / 9) ^ n := by positivity
      have Tn : (0 : ℝ) < (35 / 36) ^ n := by positivity
      have LT : (5 / 9 : ℝ) ^ n ≤ (35 / 36) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
      have f1 := mul_le_mul_of_nonneg_right e1 (show (0 : ℝ) ≤ (5 / 9) ^ (n + 1 + 1) by positivity)
      have f2 := mul_le_mul_of_nonneg_right e2 Ln.le
      have w1 := mul_le_mul_of_nonneg_left (wle (n + 1 + 1) (by omega) a)
        (show (0 : ℝ) ≤ (35 / 36) ^ (n + 1 + 1) by positivity)
      have w2 : (if n = 0 then (0 : ℝ) else (35 / 36) ^ n * (wt (v n) b : ℝ)) ≤
          (35 / 36) ^ n * (2 * n + 1) := by
        split_ifs with h
        · positivity
        · exact mul_le_mul_of_nonneg_left (wle n (by omega) b) Tn.le
      have w3 : (0 : ℝ) ≤ (35 / 36) ^ (n + 1) * (wt (v (n + 1)) c : ℝ) := by
        have : (1 : ℝ) ≤ wt (v (n + 1)) c := by exact_mod_cast one_le_wt _ _
        positivity
      have P := pay n
      have f4 := mul_nonneg q0 Ln.le
      simp only [Vf, if_neg s0, if_neg (show n + 1 + 1 ≠ 0 by omega)]
      simp only [pow_succ] at *
      push_cast at *
      have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have g1 : (35 / 36 : ℝ) ^ n * (35 / 36) * (35 / 36) * (2 * (n + 1 + 1) + 1) ≤
          (35 / 36) ^ n * (2 * n + 5) := by
        have := mul_nonneg Tn.le n0
        nlinarith
      nlinarith

/-- Every pair of arms with equal slopes merges almost surely. -/
theorem lim_eq_zero (c : ℕ) : lim (0, (c : ℤ)) = 0 := by
  obtain ⟨V, R, h1, h2, h3⟩ := height_exists
  exact lim_eq_zero_of_height V R h1 h2 h3 c

/-! ## Pairs of orbits follow the state graph -/

/-- The state of two arms with values `A`, `B` and odd counts `a`, `b`. -/
def stt (a b A B : ℕ) : ℕ × ℤ :=
  if a ≤ b then nrm (b - a) (B - 3 ^ (b - a) * A) else nrm (a - b) (A - 3 ^ (a - b) * B)

lemma step_two (n : ℕ) : shortcutStep (2 * n) = n := by simp [shortcutStep]

lemma step_two_one (n : ℕ) : shortcutStep (2 * n + 1) = 3 * n + 2 := by
  simp [shortcutStep]; omega

/-- Unequal slopes: one step of the pair is one step of the graph. -/
lemma core_pos (s A B : ℕ) : nrm (s + 1 + B % 2 - A % 2)
      ((shortcutStep B : ℤ) - 3 ^ (s + 1 + B % 2 - A % 2) * shortcutStep A) =
    if A % 2 = 0 then c0 (s + 1, (B : ℤ) - 3 ^ (s + 1) * A) else c1 (s + 1, (B : ℤ) - 3 ^ (s + 1) * A) := by
  obtain ⟨p, hp⟩ : ∃ p : ℤ, (3 : ℤ) ^ s = 2 * p + 1 := (by decide : Odd (3 : ℤ)).pow
  rcases Nat.even_or_odd' A with ⟨x, rfl | rfl⟩ <;> rcases Nat.even_or_odd' B with ⟨y, rfl | rfl⟩
  · have h : (2 : ℤ) ∣ ((2 * y : ℕ) : ℤ) - 3 ^ (s + 1) * ((2 * x : ℕ) : ℤ) :=
      ⟨y - 3 ^ (s + 1) * x, by push_cast; ring⟩
    rw [step_two, step_two, show 2 * x % 2 = 0 by omega, show 2 * y % 2 = 0 by omega, if_pos rfl]
    simp only [c0, if_pos h, nrm, Nat.add_zero, Nat.sub_zero, if_neg (Nat.succ_ne_zero s)]
    congr 1
    rw [show ((2 * y : ℕ) : ℤ) - 3 ^ (s + 1) * ((2 * x : ℕ) : ℤ) = 2 * (y - 3 ^ (s + 1) * x) by
      push_cast; ring, Int.mul_ediv_cancel_left _ two_ne_zero]
  · have e : ((2 * y + 1 : ℕ) : ℤ) - 3 ^ (s + 1) * ((2 * x : ℕ) : ℤ) =
      2 * (y - 3 ^ (s + 1) * x) + 1 := by push_cast; ring
    have h : ¬ (2 : ℤ) ∣ ((2 * y + 1 : ℕ) : ℤ) - 3 ^ (s + 1) * ((2 * x : ℕ) : ℤ) := by rw [e]; omega
    rw [step_two, step_two_one, show 2 * x % 2 = 0 by omega, show (2 * y + 1) % 2 = 1 by omega,
      if_pos rfl]
    simp only [c0, if_neg h, nrm, Nat.sub_zero, if_neg (Nat.succ_ne_zero (s + 1))]
    congr 1
    rw [e, show 3 * (2 * ((y : ℤ) - 3 ^ (s + 1) * x) + 1) + 1 =
      2 * (3 * y + 2 - 3 ^ (s + 1 + 1) * x) by ring, Int.mul_ediv_cancel_left _ two_ne_zero]
    push_cast; ring
  · have e : ((2 * y : ℕ) : ℤ) - 3 ^ (s + 1) * ((2 * x + 1 : ℕ) : ℤ) =
      2 * (y - 3 ^ (s + 1) * x - 3 * p - 2) + 1 := by push_cast; rw [pow_succ, hp]; ring
    have h : ¬ (2 : ℤ) ∣ ((2 * y : ℕ) : ℤ) - 3 ^ (s + 1) * ((2 * x + 1 : ℕ) : ℤ) := by rw [e]; omega
    rw [step_two, step_two_one, show (2 * x + 1) % 2 = 1 by omega, show 2 * y % 2 = 0 by omega,
      if_neg one_ne_zero]
    simp only [c1, if_neg h, if_neg (Nat.succ_ne_zero s), Nat.add_zero, Nat.add_sub_cancel]
    congr 1
    rw [show ((2 * y : ℕ) : ℤ) - 3 ^ (s + 1) * ((2 * x + 1 : ℕ) : ℤ) - 3 ^ s =
      2 * (y - 3 ^ s * (3 * x + 2)) by push_cast; ring, Int.mul_ediv_cancel_left _ two_ne_zero]
    push_cast; ring
  · have e : ((2 * y + 1 : ℕ) : ℤ) - 3 ^ (s + 1) * ((2 * x + 1 : ℕ) : ℤ) =
      2 * (y - 3 ^ (s + 1) * x - 3 * p - 1) := by push_cast; rw [pow_succ, hp]; ring
    have h : (2 : ℤ) ∣ ((2 * y + 1 : ℕ) : ℤ) - 3 ^ (s + 1) * ((2 * x + 1 : ℕ) : ℤ) := ⟨_, e⟩
    rw [step_two_one, step_two_one, show (2 * x + 1) % 2 = 1 by omega,
      show (2 * y + 1) % 2 = 1 by omega, if_neg one_ne_zero]
    simp only [c1, if_pos h, nrm, Nat.add_sub_cancel, if_neg (Nat.succ_ne_zero s)]
    congr 1
    rw [show 3 * (((2 * y + 1 : ℕ) : ℤ) - 3 ^ (s + 1) * ((2 * x + 1 : ℕ) : ℤ)) + 1 - 3 ^ (s + 1) =
      2 * (3 * y + 2 - 3 ^ (s + 1) * (3 * x + 2)) by push_cast; ring,
      Int.mul_ediv_cancel_left _ two_ne_zero]
    push_cast; ring

lemma stt_same (a x y : ℕ) : stt a a x y = (0, |(y : ℤ) - x|) := by simp [stt, nrm]

lemma stt_up (a x y : ℕ) : stt a (a + 1) x y = (1, (y : ℤ) - 3 * x) := by simp [stt, nrm]

lemma stt_down (a x y : ℕ) : stt (a + 1) a x y = (1, (x : ℤ) - 3 * y) := by simp [stt, nrm]

/-- Equal slopes. -/
lemma core_zero (a A B : ℕ) :
    stt (a + A % 2) (a + B % 2) (shortcutStep A) (shortcutStep B) =
      if (A % 2 = 0 ↔ ¬ (B < A ∧ (A + B) % 2 = 1)) then c0 (0, |(B : ℤ) - A|)
      else c1 (0, |(B : ℤ) - A|) := by
  obtain ⟨n, hn, hab⟩ : ∃ n : ℕ, |(B : ℤ) - A| = n ∧ (B = A + n ∨ (A = B + n ∧ 0 < n)) := by
    rcases le_or_gt A B with h | h
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
      exact ⟨n, by rw [abs_of_nonneg (by push_cast; omega)]; push_cast; ring, Or.inl rfl⟩
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h.le
      exact ⟨n, by rw [abs_of_nonpos (by push_cast; omega)]; push_cast; ring, Or.inr ⟨rfl, by omega⟩⟩
  rw [hn]
  have ev : ∀ j : ℕ, c0 (0, ((2 * j : ℕ) : ℤ)) = (0, (j : ℤ)) ∧
      c1 (0, ((2 * j : ℕ) : ℤ)) = (0, 3 * (j : ℤ)) := fun j => by
    have h : (2 : ℤ) ∣ ((2 * j : ℕ) : ℤ) := by omega
    simp only [c0, c1, if_pos h, pow_zero]
    exact ⟨by congr 1; omega, by congr 1; omega⟩
  have od : ∀ j : ℕ, c0 (0, ((2 * j + 1 : ℕ) : ℤ)) = (1, 3 * (j : ℤ) + 2) ∧
      c1 (0, ((2 * j + 1 : ℕ) : ℤ)) = (1, -(3 * (j : ℤ) + 1)) := fun j => by
    have h : ¬ (2 : ℤ) ∣ ((2 * j + 1 : ℕ) : ℤ) := by omega
    simp only [c0, c1, if_neg h, if_true, zero_add]
    exact ⟨by congr 1; omega, by congr 1; omega⟩
  have fin0 : ∀ {p q : ℤ}, p = q → ((0 : ℕ), p) = (0, q) := fun h => by rw [h]
  have fin1 : ∀ {p q : ℤ}, p = q → ((1 : ℕ), p) = (1, q) := fun h => by rw [h]
  rcases Nat.even_or_odd' A with ⟨x, hx | hx⟩ <;> rcases Nat.even_or_odd' B with ⟨y, hy | hy⟩
  · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j := ⟨n / 2, by omega⟩
    rw [if_pos (by omega), (ev j).1, hx, hy, step_two, step_two, show 2 * x % 2 = 0 by omega,
      show 2 * y % 2 = 0 by omega, stt_same]
    refine fin0 ?_
    rcases abs_cases ((y : ℤ) - x) with h | h <;> omega
  · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 1 := ⟨n / 2, by omega⟩
    rcases hab with h | h
    · rw [if_pos (by omega), (od j).1, hx, hy, step_two, step_two_one, show 2 * x % 2 = 0 by omega,
        show (2 * y + 1) % 2 = 1 by omega, Nat.add_zero, stt_up]
      refine fin1 ?_; omega
    · rw [if_neg (by omega), (od j).2, hx, hy, step_two, step_two_one, show 2 * x % 2 = 0 by omega,
        show (2 * y + 1) % 2 = 1 by omega, Nat.add_zero, stt_up]
      refine fin1 ?_; omega
  · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 1 := ⟨n / 2, by omega⟩
    rcases hab with h | h
    · rw [if_neg (by omega), (od j).2, hx, hy, step_two, step_two_one, show 2 * y % 2 = 0 by omega,
        show (2 * x + 1) % 2 = 1 by omega, show a + 0 = a from rfl, stt_down]
      refine fin1 ?_; omega
    · rw [if_pos (by omega), (od j).1, hx, hy, step_two, step_two_one, show 2 * y % 2 = 0 by omega,
        show (2 * x + 1) % 2 = 1 by omega, show a + 0 = a from rfl, stt_down]
      refine fin1 ?_; omega
  · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j := ⟨n / 2, by omega⟩
    rw [if_neg (by omega), (ev j).2, hx, hy, step_two_one, step_two_one,
      show (2 * x + 1) % 2 = 1 by omega, show (2 * y + 1) % 2 = 1 by omega, stt_same]
    refine fin0 ?_
    rcases abs_cases (((3 * y + 2 : ℕ) : ℤ) - ((3 * x + 2 : ℕ) : ℤ)) with h | h <;> omega

/-- The state is unchanged by passing to the other child class. -/
lemma stt_shift (a b A B : ℕ) : stt a b (A + 3 ^ a) (B + 3 ^ b) = stt a b A B := by
  unfold stt
  split_ifs with h
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]; congr 1; push_cast; ring
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (not_le.mp h).le
    rw [Nat.add_sub_cancel_left]; congr 1; push_cast; ring

/-- Which child of the state the next step takes. -/
def flag (a b A B : ℕ) : Prop :=
  if a = b then (A % 2 = 0 ↔ ¬ (B < A ∧ (A + B) % 2 = 1)) else if a < b then A % 2 = 0 else B % 2 = 0

open Classical in
lemma stt_step (a b A B : ℕ) :
    stt (a + A % 2) (b + B % 2) (shortcutStep A) (shortcutStep B) =
      if flag a b A B then c0 (stt a b A B) else c1 (stt a b A B) := by
  rcases lt_trichotomy a b with h | rfl | h
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt h
    have h1 : a + A % 2 ≤ a + s + 1 + B % 2 := by omega
    have h2 : a + s + 1 + B % 2 - (a + A % 2) = s + 1 + B % 2 - A % 2 := by omega
    have h3 : a + s + 1 - a = s + 1 := by omega
    have := core_pos s A B
    simp only [flag, if_neg h.ne, if_pos h, stt, if_pos h.le, if_pos h1, h2, h3]
    rw [this]; simp only [nrm, if_neg (Nat.succ_ne_zero s)]
  · rw [core_zero]
    simp only [flag, if_true, stt, le_refl, Nat.sub_self, pow_zero, one_mul, nrm]
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt h
    have h2 : b + s + 1 + A % 2 - (b + B % 2) = s + 1 + A % 2 - B % 2 := by omega
    have h3 : b + s + 1 - b = s + 1 := by omega
    have := core_pos s B A
    have key : stt (b + s + 1 + A % 2) (b + B % 2) (shortcutStep A) (shortcutStep B) =
        nrm (s + 1 + A % 2 - B % 2)
          ((shortcutStep A : ℤ) - 3 ^ (s + 1 + A % 2 - B % 2) * shortcutStep B) := by
      unfold stt
      split_ifs with h4
      · have e : s + 1 + A % 2 - B % 2 = 0 := by omega
        have e' : b + B % 2 - (b + s + 1 + A % 2) = 0 := by omega
        rw [e, e']; simp only [nrm, if_true, pow_zero, one_mul]; rw [abs_sub_comm]
      · rw [h2]
    rw [key, this]
    simp only [flag, if_neg h.ne', if_neg h.not_gt, stt, if_neg (not_le.mpr h), h3, nrm,
      if_neg (Nat.succ_ne_zero s)]

lemma flag_shift (a b A B : ℕ) : flag a b (A + 3 ^ a) (B + 3 ^ b) ↔ ¬ flag a b A B := by
  have h1 : 3 ^ a % 2 = 1 := Nat.odd_iff.mp ((by decide : Odd 3).pow)
  have h2 : 3 ^ b % 2 = 1 := Nat.odd_iff.mp ((by decide : Odd 3).pow)
  unfold flag
  split_ifs with h h'
  · subst h
    have e1 : (B + 3 ^ a < A + 3 ^ a) ↔ B < A := by omega
    have e2 : (A + 3 ^ a + (B + 3 ^ a)) % 2 = (A + B) % 2 := by omega
    have e3 : ((A + 3 ^ a) % 2 = 0) ↔ ¬ A % 2 = 0 := by omega
    rw [e1, e2, e3]; tauto
  · omega
  · omega

/-- The state of the class of `r` mod `2^k`, for the pair `r`, `r + u`. -/
def state (u k r : ℕ) : ℕ × ℤ :=
  stt (odds k r) (odds k (r + u)) (shortcutStep^[k] r) (shortcutStep^[k] (r + u))

lemma state_children (u k r : ℕ) (f : ℕ × ℤ → ℝ) :
    f (state u (k + 1) r) + f (state u (k + 1) (r + 2 ^ k)) =
      f (c0 (state u k r)) + f (c1 (state u k r)) := by
  classical
  have s1 := iterate_shift k r 1
  have s2 := iterate_shift k (r + u) 1
  simp only [mul_one] at s1 s2
  have e1 : state u (k + 1) r = if flag (odds k r) (odds k (r + u)) (shortcutStep^[k] r)
      (shortcutStep^[k] (r + u)) then c0 (state u k r) else c1 (state u k r) := by
    unfold state
    rw [odds, odds, Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact stt_step _ _ _ _
  have e2 : state u (k + 1) (r + 2 ^ k) = if ¬ flag (odds k r) (odds k (r + u)) (shortcutStep^[k] r)
      (shortcutStep^[k] (r + u)) then c0 (state u k r) else c1 (state u k r) := by
    unfold state
    rw [show r + 2 ^ k + u = r + u + 2 ^ k by ring, odds, odds, Function.iterate_succ_apply',
      Function.iterate_succ_apply', s1.1, s1.2, s2.1, s2.2, stt_step, stt_shift]
    simp only [flag_shift]
  rw [e1, e2]
  split_ifs <;> first | rfl | exact add_comm _ _ | contradiction

lemma sum_state (u k : ℕ) : ∀ j, ∑ r ∈ Finset.range (2 ^ k), pr j (state u k r) =
    2 ^ k * pr (j + k) (0, (u : ℤ)) := by
  induction k with
  | zero => intro j; simp [state, stt, odds, nrm]
  | succ k ih =>
    intro j
    rw [pow_succ, mul_two, Finset.sum_range_add, ← Finset.sum_add_distrib]
    simp only [add_comm (2 ^ k)]
    rw [Finset.sum_congr rfl fun r _ => (state_children u k r (pr j)).trans
      (show _ = 2 * pr (j + 1) (state u k r) by rw [pr]; ring), ← Finset.mul_sum, ih,
      show j + 1 + k = j + (k + 1) by ring, pow_succ]
    ring

lemma state_zero {u k r : ℕ} (h : state u k r = (0, 0)) (n : ℕ) : Merges u (2 ^ k * n + r) := by
  have key : odds k r = odds k (r + u) ∧ shortcutStep^[k] r = shortcutStep^[k] (r + u) := by
    unfold state stt nrm at h
    split_ifs at h with h1 h2 h2
    · have e : odds k r = odds k (r + u) := by omega
      refine ⟨e, ?_⟩
      have := (Prod.mk.inj h).2
      rw [h2, pow_zero, one_mul, abs_eq_zero] at this
      omega
    · exact absurd (Prod.mk.inj h).1 h2
    · omega
    · exact absurd (Prod.mk.inj h).1 h2
  refine ⟨k, ?_⟩
  rw [show 2 ^ k * n + r + u = r + u + 2 ^ k * n by ring, add_comm (2 ^ k * n),
    (iterate_shift k r n).2, (iterate_shift k (r + u) n).2, key.1, key.2]

/-! ## The theorem -/

open Classical in
/-- **Merging theorem.** For every gap `u`, the shortcut orbits of `x` and `x + u` coincide from some
common time on, for all `x` outside a set of natural density zero. -/
theorem merging_theorem (u : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N, N0 ≤ N →
    (((Finset.range N).filter fun x => ¬ Merges u x).card : ℝ) ≤ ε * N := by
  obtain ⟨k, hk⟩ : ∃ k, pr k (0, (u : ℤ)) < ε / 2 := by
    have := lim_tendsto (0, (u : ℤ))
    rw [lim_eq_zero] at this
    exact (this.eventually (gt_mem_nhds (half_pos hε))).exists
  set R := (Finset.range (2 ^ k)).filter fun r => state u k r = (0, 0)
  have hR : (1 - ε / 2) * 2 ^ k ≤ (R.card : ℝ) := by
    have h1 := sum_state u k 0
    rw [zero_add] at h1
    have h2 : ∑ r ∈ Finset.range (2 ^ k), pr 0 (state u k r) =
        (((Finset.range (2 ^ k)).filter fun r => ¬ state u k r = (0, 0)).card : ℝ) := by
      rw [Finset.card_filter]; push_cast
      exact Finset.sum_congr rfl fun r _ => by unfold pr; split_ifs <;> simp_all
    have h3 := Finset.card_filter_add_card_filter_not (s := Finset.range (2 ^ k))
      fun r => state u k r = (0, 0)
    rw [Finset.card_range] at h3
    have h4 : (R.card : ℝ) +
        ((Finset.range (2 ^ k)).filter fun r => ¬ state u k r = (0, 0)).card = 2 ^ k := by
      exact_mod_cast h3
    have p : (0 : ℝ) < 2 ^ k := by positivity
    rw [h2] at h1
    nlinarith
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * 2 ^ k / ε)
  refine ⟨N0, fun N hN => ?_⟩
  have c := card_ge (Merges u) (2 ^ k) R
    (fun r hr => Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
    (fun r hr n => state_zero (Finset.mem_filter.mp hr).2 n) N
  have s := Finset.card_filter_add_card_filter_not (s := Finset.range N) (Merges u)
  rw [Finset.card_range] at s
  have d : N < 2 ^ k * (N / 2 ^ k + 1) := Nat.lt_mul_div_succ N (by positivity)
  have c' : (R.card : ℝ) * (N / 2 ^ k : ℕ) ≤ ((Finset.range N).filter (Merges u)).card := by
    exact_mod_cast c
  have s' : (((Finset.range N).filter (Merges u)).card : ℝ) +
      ((Finset.range N).filter fun x => ¬ Merges u x).card = N := by exact_mod_cast s
  have d' : (N : ℝ) < 2 ^ k * ((N / 2 ^ k : ℕ) + 1) := by exact_mod_cast d
  have q : (2 : ℝ) ^ k * (N / 2 ^ k : ℕ) ≤ N := by exact_mod_cast Nat.mul_div_le N (2 ^ k)
  have e : 2 * 2 ^ k < ε * N := by
    have : (N0 : ℝ) ≤ N := by exact_mod_cast hN
    have := hN0.trans_le this
    rwa [div_lt_iff₀ hε, mul_comm (N : ℝ)] at this
  have m := mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg (α := ℝ) (N / 2 ^ k))
  have m2 := mul_le_mul_of_nonneg_left q (half_pos hε).le
  nlinarith

open Classical in
/-- A set invariant under the shortcut map almost never separates `x` from `x + u`. -/
theorem label_agree (P : ℕ → Prop) (hP : ∀ m, P m ↔ P (shortcutStep m)) (u : ℕ) (ε : ℝ)
    (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N, N0 ≤ N →
      (((Finset.range N).filter fun x => ¬ (P x ↔ P (x + u))).card : ℝ) ≤ ε * N := by
  obtain ⟨N0, h⟩ := merging_theorem u ε hε
  refine ⟨N0, fun N hN => le_trans (Nat.cast_le.mpr (Finset.card_le_card fun x hx => ?_)) (h N hN)⟩
  obtain ⟨a, b⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨a, fun m => b (m.label hP)⟩

end CollatzConjecture.MergingTheorem
