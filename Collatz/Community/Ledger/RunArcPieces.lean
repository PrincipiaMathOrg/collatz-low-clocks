import Mathlib

/-!
# Elementary pieces of the r + 1-run arc bound (Theorem A of break-B2c)

Self-contained (imports Mathlib only). `T` is the shortcut map `x ↦ x/2` / `(3x+1)/2` on `ℤ`.
Sources: break-B2b §1 (step 1, confirmed critic-329), break-B2c §1–§2 (confirmed critic-333).

**Part 1 (parametrisation).** A parity word is a `List Bool` (`true` = odd step).
* `follows_iff`: `y` follows `w` and `T^ℓ y = z` **iff** `2^ℓ z = 3^j y + c_w`
  (`ℓ = |w|`, `j = ones w`, `c_w` = `cw w`, closed form `cw_eq_sum`).
* `iterate_run`: `T^a (2^a t − 1) = 3^a t − 1` (all `a` steps odd); `follows_run_iff`:
  `y` starts with `a` odd steps iff `y = 2^a t − 1`.
* `block_iff`: from `3^a t − 1`, the orbit follows `m 1^b` and ends at `3^b σ − 1` iff
  `3^{a+j} t = 2^{ℓ+b} σ − 2^ℓ + 3^j − c_m`.
* `two_run_iff`, `two_run_value`: `Q = 1^a m 1^b`; `follows_runs_iff`: `Q = 1^{a₀} m₁ 1^{a₁} ⋯`
  with the chain `3^{f_i} t_{i−1} = 2^{e_i} t_i − 2^{ℓ_i} + 3^{j_i} − c_i` (`Chain`).

**Part 2 (phantom directions / Lemma 1 of break-B2c).** `frozen_forward`: if the orbit value
at time `N k` is `2^{a_k} t_k − 1` for `x` and `x'` (same `N`, `a`), then `t_k = t'_k` forces
`t_j = t'_j` for all `j ≥ k`. `frozen_suffix`: for `x ≠ x'` (and `N 0 = 0`) the frozen set
`{k ≤ r : t_k = t'_k}` is `{k ≤ r : k ≥ k₀}` with `1 ≤ k₀ ≤ r + 1`. `follows_unique`: the
parity word is determined by the starting value (so later `c_j` agree as well).

**Part 3 (matroid inequality, break-B2c Step 5 / critic-333 §2).** Over any field, vectors
`X 0..X (m−1)`; `A` = greedy-from-the-right indices, `B` = greedy-from-the-left.
`beta_sub_iota`: `β(s) − ι(s) = dim (U_s ⊓ W_s)`; `gain_eq`: `∑_B Φ − ∑_A Φ =
∑_j f_j dim(U_{j+1} ⊓ W_{j+1})`; `gain_ge`: `≥ ∑_{j ∉ A} f_j` for `f ≥ 0`, `X j ≠ 0`.
`linearIndependent_idxA`, `linearIndependent_Gform_idxA`: `A` indexes a basis of the `X`'s and
of the `G_i = X_{i+1} − X_i` (`G_{m−1} = X_{m−1}`) (critic-333's echelon line).
**Part 3b.** `queue_ratio_ge`: `∏_{i∈A} M_i/M_{i−1} ≥ ∏_{A} ρ_i · ∏_{j∉A} min(1, ρ_j)`.

Not here: the p-adic Subspace Theorem application (Step 4), Pick's theorem (not in Mathlib).
-/

namespace CollatzConjecture.Ledger.RunArcPieces

open Finset

/-- The shortcut map on `ℤ`. -/
def T (x : ℤ) : ℤ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- `y` follows the parity word `w` (`true` = odd step) under `T`. -/
def Follows : List Bool → ℤ → Prop
  | [], _ => True
  | b :: w, y => (y % 2 = 1 ↔ b = true) ∧ Follows w (T y)

/-- Number of odd letters `j`. -/
def ones (w : List Bool) : ℕ := w.count true

/-- The numerator `c_w = ∑ᵢ 3^{j−1−i} 2^{pᵢ}`, by front recursion. -/
def cw : List Bool → ℤ
  | [] => 0
  | true :: w => 3 ^ ones w + 2 * cw w
  | false :: w => 2 * cw w

theorem ones_cons_true (w : List Bool) : ones (true :: w) = ones w + 1 := by
  simp [ones]

theorem ones_cons_false (w : List Bool) : ones (false :: w) = ones w := by
  simp [ones]

theorem T_odd {y : ℤ} (h : y % 2 = 1) : 2 * T y = 3 * y + 1 := by
  unfold T; rw [ite_eq_right_iff.mpr (by omega)]; omega

theorem T_even {y : ℤ} (h : y % 2 = 0) : 2 * T y = y := by
  unfold T; simp only [h, ite_true]; omega

/-- **Affine word identity (both directions).** `y` follows `w` and lands on `z`
iff `2^ℓ z = 3^j y + c_w`. -/
theorem follows_iff (w : List Bool) (y z : ℤ) :
    (Follows w y ∧ T^[w.length] y = z) ↔ 2 ^ w.length * z = 3 ^ ones w * y + cw w := by
  induction w generalizing y with
  | nil => simp [Follows, ones, cw, eq_comm]
  | cons b w ih =>
    cases b with
    | true =>
      simp only [Follows, List.length_cons, Function.iterate_succ_apply, ones_cons_true, cw,
        iff_true]
      constructor
      · rintro ⟨⟨hy, hf⟩, hz⟩
        have h2 := (ih (T y)).1 ⟨hf, hz⟩
        have h1 := T_odd hy
        rw [pow_succ, pow_succ]
        linear_combination 2 * h2 + 3 ^ ones w * h1
      · intro h
        have hy : y % 2 = 1 := by
          rcases (Odd.pow (by decide) : Odd ((3 : ℤ) ^ ones w)) with ⟨u, hu⟩
          have key : y = 2 * (2 ^ w.length * z - 3 * u * y - u - cw w - y) - 1 := by
            rw [pow_succ, pow_succ, hu] at h; linear_combination -h
          generalize 2 ^ w.length * z - 3 * u * y - u - cw w - y = q at key
          omega
        have h1 := T_odd hy
        have := (ih (T y)).2 (by
          have : (2:ℤ) * (2 ^ w.length * z) = 2 * (3 ^ ones w * T y + cw w) := by
            rw [pow_succ, pow_succ] at h
            linear_combination h - 3 ^ ones w * h1
          linarith)
        exact ⟨⟨hy, this.1⟩, this.2⟩
    | false =>
      simp only [Follows, List.length_cons, Function.iterate_succ_apply, ones_cons_false, cw]
      constructor
      · rintro ⟨⟨hy, hf⟩, hz⟩
        have hy' : y % 2 = 0 := by
          have : ¬ (y % 2 = 1) := fun h => by simpa using hy.1 h
          omega
        have h2 := (ih (T y)).1 ⟨hf, hz⟩
        have h1 := T_even hy'
        rw [pow_succ]
        linear_combination 2 * h2 + 3 ^ ones w * h1
      · intro h
        have hy : y % 2 = 0 := by
          rcases (Odd.pow (by decide) : Odd ((3 : ℤ) ^ ones w)) with ⟨u, hu⟩
          have key : y = 2 * (2 ^ w.length * z - u * y - cw w) := by
            rw [pow_succ, hu] at h; linear_combination -h
          generalize 2 ^ w.length * z - u * y - cw w = q at key
          omega
        have h1 := T_even hy
        have := (ih (T y)).2 (by
          rw [pow_succ] at h
          have : (2:ℤ) * (2 ^ w.length * z) = 2 * (3 ^ ones w * T y + cw w) := by
            linear_combination h - 3 ^ ones w * h1
          linarith)
        refine ⟨⟨⟨fun h' => by omega, fun h' => by simp at h'⟩, this.1⟩, this.2⟩

/-- **Closed form** `c_w = ∑_{i<ℓ, w_i = 1} 2^i · 3^{#(ones after i)}`, i.e.
`c_m = ∑_k 3^{j−1−k} 2^{p_k}` of break-B2b (the `k`-th one at position `p_k`). -/
theorem cw_eq_sum (w : List Bool) :
    cw w = ∑ i ∈ range w.length,
      if w.getD i false then 2 ^ i * 3 ^ ones (w.drop (i + 1)) else 0 := by
  induction w with
  | nil => simp [cw]
  | cons b w ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.drop_succ_cons, pow_succ,
      List.drop_zero, pow_zero, one_mul]
    have h2 : ∑ i ∈ range w.length, (if w.getD i false then 2 ^ i * 2 * 3 ^ ones (w.drop (i + 1))
        else 0) = 2 * cw w := by
      rw [ih, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    rw [h2]
    cases b
    · simp [cw]
    · simp [cw]; ring

theorem follows_append (w w' : List Bool) (y : ℤ) :
    Follows (w ++ w') y ↔ Follows w y ∧ Follows w' (T^[w.length] y) := by
  induction w generalizing y with
  | nil => simp [Follows]
  | cons b w ih =>
    simp only [List.cons_append, Follows, ih, List.length_cons, Function.iterate_succ_apply]
    tauto

theorem ones_replicate (a : ℕ) : ones (List.replicate a true) = a := by
  simp [ones]

theorem cw_replicate (a : ℕ) : cw (List.replicate a true) = 3 ^ a - 2 ^ a := by
  induction a with
  | zero => simp [cw]
  | succ a ih =>
    rw [List.replicate_succ, cw, ones_replicate, ih]; ring

/-- A run of `a` odd steps: `y` follows `1^a` and lands on `z` iff `2^a (z+1) = 3^a (y+1)`. -/
theorem run_iff (a : ℕ) (y z : ℤ) :
    (Follows (List.replicate a true) y ∧ T^[a] y = z) ↔ 2 ^ a * (z + 1) = 3 ^ a * (y + 1) := by
  have := follows_iff (List.replicate a true) y z
  rw [List.length_replicate, ones_replicate, cw_replicate] at this
  rw [this]; constructor <;> intro h <;> linear_combination h

/-- **Run parametrisation** `T^a(2^a t − 1) = 3^a t − 1`, and the run is all odd steps. -/
theorem iterate_run (a : ℕ) (t : ℤ) :
    Follows (List.replicate a true) (2 ^ a * t - 1) ∧ T^[a] (2 ^ a * t - 1) = 3 ^ a * t - 1 :=
  (run_iff a _ _).2 (by ring)

theorem isCoprime_two_three_pow (a b : ℕ) : IsCoprime ((2 : ℤ) ^ a) ((3 : ℤ) ^ b) :=
  IsCoprime.pow (⟨-1, 1, by norm_num⟩ : IsCoprime (2 : ℤ) 3)

/-- `y` begins with `a` odd steps iff `y = 2^a t − 1` for some integer `t`. -/
theorem follows_run_iff (a : ℕ) (y : ℤ) :
    Follows (List.replicate a true) y ↔ ∃ t : ℤ, y = 2 ^ a * t - 1 := by
  constructor
  · intro h
    have h2 := (run_iff a y _).1 ⟨h, rfl⟩
    have hd : (2 : ℤ) ^ a ∣ (y + 1) * 3 ^ a := ⟨_, by rw [mul_comm]; exact h2.symm⟩
    obtain ⟨t, ht⟩ := (isCoprime_two_three_pow a a).dvd_of_dvd_mul_right hd
    exact ⟨t, by linarith⟩
  · rintro ⟨t, rfl⟩; exact (iterate_run a t).1

/-- **One block** `m 1^b` after a run ending at `3^a t − 1`: with `ℓ = |m|`, `j = ones m`,
the orbit follows `m 1^b` and ends at `3^b σ − 1` iff
`3^{a+j} t = 2^{ℓ+b} σ − 2^ℓ + 3^j − c_m` (break-B2b §1 step 1). -/
theorem block_iff (a : ℕ) (t : ℤ) (m : List Bool) (b : ℕ) (σ : ℤ) :
    (Follows (m ++ List.replicate b true) (3 ^ a * t - 1) ∧
        T^[m.length + b] (3 ^ a * t - 1) = 3 ^ b * σ - 1) ↔
      3 ^ (a + ones m) * t = 2 ^ (m.length + b) * σ - 2 ^ m.length + 3 ^ ones m - cw m := by
  rw [follows_append, show T^[m.length + b] (3 ^ a * t - 1) = T^[b] (T^[m.length] (3 ^ a * t - 1))
    by rw [add_comm, Function.iterate_add_apply]]
  constructor
  · rintro ⟨⟨hm, hb⟩, hz⟩
    have h1 := (follows_iff m (3 ^ a * t - 1) _).1 ⟨hm, rfl⟩
    have h2 := (run_iff b _ _).1 ⟨hb, hz⟩
    have h3 : T^[m.length] (3 ^ a * t - 1) + 1 = 2 ^ b * σ := by
      have hp : (0 : ℤ) < 3 ^ b := by positivity
      have : 3 ^ b * (T^[m.length] (3 ^ a * t - 1) + 1) = 3 ^ b * (2 ^ b * σ) := by
        linear_combination -h2
      exact mul_left_cancel₀ hp.ne' this
    rw [pow_add, pow_add]
    linear_combination -h1 + 2 ^ m.length * h3
  · intro h
    have h1 : 2 ^ m.length * (2 ^ b * σ - 1) = 3 ^ ones m * (3 ^ a * t - 1) + cw m := by
      rw [pow_add, pow_add] at h; linear_combination -h
    obtain ⟨hm, hz⟩ := (follows_iff m _ _).2 h1
    rw [hz]
    obtain ⟨hb, hz'⟩ := iterate_run b σ
    exact ⟨⟨hm, hb⟩, hz'⟩

/-- Existence form of `block_iff`. -/
theorem follows_block_iff (a : ℕ) (t : ℤ) (m : List Bool) (b : ℕ) :
    Follows (m ++ List.replicate b true) (3 ^ a * t - 1) ↔
      ∃ σ : ℤ, 3 ^ (a + ones m) * t = 2 ^ (m.length + b) * σ - 2 ^ m.length + 3 ^ ones m - cw m := by
  constructor
  · intro h
    have h' := h
    rw [follows_append] at h'
    obtain ⟨σ, hσ⟩ := (follows_run_iff b _).1 h'.2
    refine ⟨σ, (block_iff a t m b σ).1 ⟨h, ?_⟩⟩
    rw [add_comm m.length b, Function.iterate_add_apply, hσ]
    exact (iterate_run b σ).2
  · rintro ⟨σ, hσ⟩; exact ((block_iff a t m b σ).2 hσ).1

/-- **Two runs** `Q = 1^a m 1^b` (break-B2b Theorem 1, step 1): `x` follows `Q` iff
`x = 2^a t − 1` with `3^f t = 2^e σ − 2^ℓ + 3^j − c_m` (`f = a + j`, `e = ℓ + b`);
then `T^n x = 3^b σ − 1`. -/
theorem two_run_iff (a : ℕ) (m : List Bool) (b : ℕ) (x : ℤ) :
    Follows (List.replicate a true ++ (m ++ List.replicate b true)) x ↔
      ∃ t σ : ℤ, x = 2 ^ a * t - 1 ∧
        3 ^ (a + ones m) * t = 2 ^ (m.length + b) * σ - 2 ^ m.length + 3 ^ ones m - cw m := by
  rw [follows_append, follows_run_iff, List.length_replicate]
  constructor
  · rintro ⟨⟨t, rfl⟩, h⟩
    rw [(iterate_run a t).2] at h
    obtain ⟨σ, hσ⟩ := (follows_block_iff a t m b).1 h
    exact ⟨t, σ, rfl, hσ⟩
  · rintro ⟨t, σ, rfl, hσ⟩
    refine ⟨⟨t, rfl⟩, ?_⟩
    rw [(iterate_run a t).2]
    exact (follows_block_iff a t m b).2 ⟨σ, hσ⟩

theorem two_run_value (a : ℕ) (m : List Bool) (b : ℕ) (t σ : ℤ)
    (h : 3 ^ (a + ones m) * t = 2 ^ (m.length + b) * σ - 2 ^ m.length + 3 ^ ones m - cw m) :
    T^[a + (m.length + b)] (2 ^ a * t - 1) = 3 ^ b * σ - 1 := by
  rw [add_comm a, Function.iterate_add_apply, (iterate_run a t).2]
  exact ((block_iff a t m b σ).2 h).2

/-! ### r + 1 runs -/

/-- The word `m₁ 1^{a₁} m₂ 1^{a₂} ⋯` after the first run. -/
def tailWord : List (List Bool × ℕ) → List Bool
  | [] => []
  | (m, b) :: rest => (m ++ List.replicate b true) ++ tailWord rest

/-- The chain `3^{f_i} t_{i−1} = 2^{e_i} t_i − 2^{ℓ_i} + 3^{j_i} − c_i`, `f_i = j_i + a_{i−1}`,
`e_i = ℓ_i + a_i`, starting from `t_0 = t`. -/
def Chain : ℕ → ℤ → List (List Bool × ℕ) → Prop
  | _, _, [] => True
  | a, t, (m, b) :: rest => ∃ t' : ℤ,
      3 ^ (a + ones m) * t = 2 ^ (m.length + b) * t' - 2 ^ m.length + 3 ^ ones m - cw m ∧
        Chain b t' rest

theorem follows_tail_iff (blocks : List (List Bool × ℕ)) (a : ℕ) (t : ℤ) :
    Follows (tailWord blocks) (3 ^ a * t - 1) ↔ Chain a t blocks := by
  induction blocks generalizing a t with
  | nil => simp [tailWord, Follows, Chain]
  | cons blk rest ih =>
    obtain ⟨m, b⟩ := blk
    simp only [tailWord, Chain]
    rw [follows_append, List.length_append, List.length_replicate]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨σ, hσ⟩ := (follows_block_iff a t m b).1 h1
      rw [((block_iff a t m b σ).2 hσ).2] at h2
      exact ⟨σ, hσ, (ih b σ).1 h2⟩
    · rintro ⟨σ, hσ, hc⟩
      obtain ⟨h1, h2⟩ := (block_iff a t m b σ).2 hσ
      exact ⟨h1, by rw [h2]; exact (ih b σ).2 hc⟩

/-- **r + 1 runs** `Q = 1^{a₀} m₁ 1^{a₁} ⋯ m_r 1^{a_r}`: `x` follows `Q` iff `x = 2^{a₀} t₀ − 1`
and the `t_i` satisfy the chain relations (break-B2b Theorem 3 / break-B2c conventions). -/
theorem follows_runs_iff (a₀ : ℕ) (blocks : List (List Bool × ℕ)) (x : ℤ) :
    Follows (List.replicate a₀ true ++ tailWord blocks) x ↔
      ∃ t₀ : ℤ, x = 2 ^ a₀ * t₀ - 1 ∧ Chain a₀ t₀ blocks := by
  rw [follows_append, follows_run_iff, List.length_replicate]
  constructor
  · rintro ⟨⟨t, rfl⟩, h⟩
    rw [(iterate_run a₀ t).2] at h
    exact ⟨t, rfl, (follows_tail_iff blocks a₀ t).1 h⟩
  · rintro ⟨t, rfl, h⟩
    refine ⟨⟨t, rfl⟩, ?_⟩
    rw [(iterate_run a₀ t).2]
    exact (follows_tail_iff blocks a₀ t).2 h

/-! ## Part 2. Forward determinism: frozen levels form a suffix -/

/-- The parity word of length `ℓ` is determined by the starting value. -/
theorem follows_unique : ∀ (w w' : List Bool) (y : ℤ), Follows w y → Follows w' y →
    w.length = w'.length → w = w'
  | [], [], _, _, _, _ => rfl
  | b :: w, b' :: w', y, ⟨hb, hw⟩, ⟨hb', hw'⟩, hl => by
    have : b = b' := by
      cases b <;> cases b' <;> simp_all
    subst this
    rw [follows_unique w w' (T y) hw hw' (by simpa using hl)]

/-- **Lemma 1 of break-B2c (critic-333 §1).** Let the orbit value of `x` at time `N k` be
`2^{a k} t k − 1`, and likewise for `x'`, with `N` monotone. If `t k = t' k` then
`t j = t' j` for every `j ≥ k`. -/
theorem frozen_forward {x x' : ℤ} (N : ℕ → ℕ) (hN : Monotone N) (a : ℕ → ℕ) (t t' : ℕ → ℤ)
    (ht : ∀ k, T^[N k] x = 2 ^ a k * t k - 1) (ht' : ∀ k, T^[N k] x' = 2 ^ a k * t' k - 1)
    {k j : ℕ} (hkj : k ≤ j) (h : t k = t' k) : t j = t' j := by
  have hNj : N j = (N j - N k) + N k := by have := hN hkj; omega
  have e1 := ht j
  have e2 := ht' j
  rw [hNj, Function.iterate_add_apply, ht k, h, ← ht' k, ← Function.iterate_add_apply,
    ← hNj, e2] at e1
  have hp : (0 : ℤ) < 2 ^ a j := by positivity
  exact (mul_left_cancel₀ hp.ne' (by linarith : 2 ^ a j * t' j = 2 ^ a j * t j)).symm

/-- Distinct starting points have distinct `t₀` (when `N 0 = 0`). -/
theorem t_zero_ne {x x' : ℤ} (N : ℕ → ℕ) (h0 : N 0 = 0) (a : ℕ → ℕ) (t t' : ℕ → ℤ)
    (ht : ∀ k, T^[N k] x = 2 ^ a k * t k - 1) (ht' : ∀ k, T^[N k] x' = 2 ^ a k * t' k - 1)
    (hx : x ≠ x') : t 0 ≠ t' 0 := by
  intro h
  have e1 := ht 0
  have e2 := ht' 0
  rw [h0, Function.iterate_zero_apply] at e1 e2
  exact hx (by rw [e1, e2, h])

/-- **The frozen set is a suffix** (break-B2c §1, critic-333 §1): for two distinct integers
with the run parametrisation, the set `{k ≤ r : δt_k = 0}` equals `{k ≤ r : k₀ ≤ k}` for some
`1 ≤ k₀ ≤ r + 1` (`k₀ = r + 1`: empty). -/
theorem frozen_suffix {x x' : ℤ} (N : ℕ → ℕ) (hN : Monotone N) (h0 : N 0 = 0) (a : ℕ → ℕ)
    (t t' : ℕ → ℤ) (ht : ∀ k, T^[N k] x = 2 ^ a k * t k - 1)
    (ht' : ∀ k, T^[N k] x' = 2 ^ a k * t' k - 1) (hx : x ≠ x') (r : ℕ) :
    ∃ k₀, 1 ≤ k₀ ∧ k₀ ≤ r + 1 ∧ ∀ i ≤ r, (t i = t' i ↔ k₀ ≤ i) := by
  classical
  have hne := t_zero_ne N h0 a t t' ht ht' hx
  by_cases hex : ∃ i, i ≤ r ∧ t i = t' i
  · refine ⟨Nat.find hex, ?_, ?_, ?_⟩
    · by_contra hc
      have : Nat.find hex = 0 := by omega
      exact hne (this ▸ (Nat.find_spec hex).2)
    · have := (Nat.find_spec hex).1; omega
    · intro i hi
      constructor
      · intro h; exact Nat.find_min' hex ⟨hi, h⟩
      · intro h; exact frozen_forward N hN a t t' ht ht' h (Nat.find_spec hex).2
  · push Not at hex
    exact ⟨r + 1, by omega, le_rfl, fun i hi => ⟨fun h => absurd h (hex i hi), fun h => by omega⟩⟩


/-! ## Part 3. The modular-rank (matroid) inequality of break-B2c Step 5 / critic-333 §2

Vectors `X 0, …, X (m−1)` in a finite-dimensional space (in the application: the coordinate
forms restricted to a subspace `T`, as elements of `T*`). `W k` is the span of the suffix
`X k, …, X (m−1)`, `U j` the span of the prefix `X 0, …, X (j−1)`.
`A` is greedy-from-the-right (`i ∈ A ↔ X i ∉ W (i+1)`), `B` greedy-from-the-left
(`i ∈ B ↔ X i ∉ U i`). With `Φ i = ∑_{i ≤ j < m} f j`, the 3-adic gain
`g = ∑_{b∈B} Φ b − ∑_{a∈A} Φ a` equals `∑_{j<m} f j · dim(U (j+1) ⊓ W (j+1))`, and is
`≥ ∑_{j<m, j∉A} f j` when `f ≥ 0` and no `X j` vanishes. -/

section Matroid

set_option linter.unusedSectionVars false

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable (X : ℕ → V) (m : ℕ)

attribute [local instance] Classical.propDecidable

/-- Suffix span `span (X k, …, X (m−1))`. -/
noncomputable def sufSpan (k : ℕ) : Submodule K V := Submodule.span K (X '' Set.Ico k m)

/-- Prefix span `span (X 0, …, X (j−1))`. -/
noncomputable def preSpan (j : ℕ) : Submodule K V := Submodule.span K (X '' Set.Iio j)

/-- Greedy-from-the-right ("lex-last") index set. -/
noncomputable def idxA : Finset ℕ := (range m).filter (fun i => X i ∉ sufSpan (K := K) X m (i + 1))

/-- Greedy-from-the-left ("lex-first") index set. -/
noncomputable def idxB : Finset ℕ := (range m).filter (fun i => X i ∉ preSpan (K := K) X i)

theorem finrank_span_singleton_sup (v : V) (p : Submodule K V) :
    Module.finrank K ↥((K ∙ v) ⊔ p) = Module.finrank K p + if v ∈ p then 0 else 1 := by
  split_ifs with hv
  · rw [sup_eq_right.mpr ((Submodule.span_singleton_le_iff_mem v p).mpr hv)]; simp
  · have hv0 : v ≠ 0 := fun h => hv (h ▸ p.zero_mem)
    have hd : Disjoint p (K ∙ v) := (Submodule.disjoint_span_singleton' hv0).mpr hv
    have := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ v) p
    rw [inf_comm, hd.eq_bot, finrank_bot, finrank_span_singleton hv0] at this
    omega

theorem sufSpan_of_lt {k : ℕ} (hk : k < m) :
    sufSpan (K := K) X m k = (K ∙ X k) ⊔ sufSpan (K := K) X m (k + 1) := by
  unfold sufSpan
  rw [← Set.insert_eq_of_mem (show k ∈ Set.Ico k m from ⟨le_rfl, hk⟩),
    show insert k (Set.Ico k m) = insert k (Set.Ico (k + 1) m) by
      ext i; simp only [Set.mem_insert_iff, Set.mem_Ico]; omega,
    Set.image_insert_eq, Submodule.span_insert]

theorem sufSpan_of_le {k : ℕ} (hk : m ≤ k) : sufSpan (K := K) X m k = ⊥ := by
  unfold sufSpan
  rw [Set.Ico_eq_empty (by omega), Set.image_empty, Submodule.span_empty]

theorem preSpan_succ (j : ℕ) :
    preSpan (K := K) X (j + 1) = (K ∙ X j) ⊔ preSpan (K := K) X j := by
  unfold preSpan
  rw [show Set.Iio (j + 1) = insert j (Set.Iio j) by
      ext i; simp only [Set.mem_Iio, Set.mem_insert_iff]; omega,
    Set.image_insert_eq, Submodule.span_insert]

/-- `dim W k = #{a ∈ A : a ≥ k}`. -/
theorem finrank_sufSpan (k : ℕ) :
    Module.finrank K (sufSpan (K := K) X m k) = ((idxA (K := K) X m).filter (k ≤ ·)).card := by
  induction h : m - k generalizing k with
  | zero =>
    rw [sufSpan_of_le X m (by omega), finrank_bot]
    symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i hi; simp [idxA] at hi; omega
  | succ d ih =>
    have hk : k < m := by omega
    rw [sufSpan_of_lt X m hk, finrank_span_singleton_sup, ih (k + 1) (by omega)]
    have : (idxA (K := K) X m).filter (k ≤ ·) =
        (if X k ∈ sufSpan (K := K) X m (k + 1) then ∅ else {k}) ∪
          (idxA (K := K) X m).filter (k + 1 ≤ ·) := by
      ext i
      simp only [idxA, Finset.mem_filter, Finset.mem_range, Finset.mem_union]
      split_ifs with hx
      · simp only [Finset.notMem_empty, false_or]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨⟨h1, h2⟩, ?_⟩
          rcases Nat.eq_or_lt_of_le h3 with rfl | h4
          · exact absurd hx h2
          · omega
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, by omega⟩
      · simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          rcases Nat.eq_or_lt_of_le h3 with rfl | h4
          · left; rfl
          · right; exact ⟨⟨h1, h2⟩, by omega⟩
        · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
          · exact ⟨⟨hk, hx⟩, le_rfl⟩
          · exact ⟨⟨h1, h2⟩, by omega⟩
    rw [this, Finset.card_union_of_disjoint]
    · split_ifs <;> simp; omega
    · rw [Finset.disjoint_left]
      intro i hi hi'
      split_ifs at hi
      · simp at hi
      · simp at hi; simp at hi'; omega

/-- `dim U j = #{b ∈ B : b < j}` for `j ≤ m`. -/
theorem finrank_preSpan (j : ℕ) (hj : j ≤ m) :
    Module.finrank K (preSpan (K := K) X j) = ((idxB (K := K) X m).filter (· < j)).card := by
  induction j with
  | zero =>
    unfold preSpan
    rw [show Set.Iio (0 : ℕ) = ∅ by ext; simp, Set.image_empty, Submodule.span_empty, finrank_bot]
    simp
  | succ j ih =>
    rw [preSpan_succ, finrank_span_singleton_sup, ih (by omega)]
    have : (idxB (K := K) X m).filter (· < j + 1) =
        (if X j ∈ preSpan (K := K) X j then ∅ else {j}) ∪
          (idxB (K := K) X m).filter (· < j) := by
      ext i
      simp only [idxB, Finset.mem_filter, Finset.mem_range, Finset.mem_union]
      split_ifs with hx
      · simp only [Finset.notMem_empty, false_or]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨⟨h1, h2⟩, ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp h3 with h4 | rfl
          · exact h4
          · exact absurd hx h2
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, by omega⟩
      · simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp h3 with h4 | rfl
          · right; exact ⟨⟨h1, h2⟩, h4⟩
          · left; rfl
        · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
          · exact ⟨⟨by omega, hx⟩, by omega⟩
          · exact ⟨⟨h1, h2⟩, by omega⟩
    rw [this, Finset.card_union_of_disjoint]
    · split_ifs <;> simp; omega
    · rw [Finset.disjoint_left]
      intro i hi hi'
      split_ifs at hi
      · simp at hi
      · simp at hi; simp at hi'; omega

theorem preSpan_sup_sufSpan {s : ℕ} (hs : s ≤ m) :
    preSpan (K := K) X s ⊔ sufSpan (K := K) X m s = preSpan (K := K) X m := by
  unfold preSpan sufSpan
  rw [← Submodule.span_union, ← Set.image_union, Set.Iio_union_Ico_eq_Iio hs]

theorem preSpan_eq_sufSpan_zero : preSpan (K := K) X m = sufSpan (K := K) X m 0 := by
  unfold preSpan sufSpan
  congr 2; ext i; simp

/-- `|A| = |B| = dim span(X)`. -/
theorem card_idxA : (idxA (K := K) X m).card = Module.finrank K (preSpan (K := K) X m) := by
  rw [preSpan_eq_sufSpan_zero, finrank_sufSpan]; congr 1; ext i; simp

theorem card_idxB : (idxB (K := K) X m).card = Module.finrank K (preSpan (K := K) X m) := by
  rw [finrank_preSpan X m m le_rfl]; congr 1; ext i; simp [idxB]; intro h _; exact h

/-- **The modular-rank identity** `β(s) − ι(s) = dim(U ∩ W)`: with `β(s) = #{b ∈ B : b < s}`
`= dim U s` and `ι(s) = #{a ∈ A : a < s}`, `β(s) − ι(s) = dim (U s ⊓ W s)` for `s ≤ m`. -/
theorem beta_sub_iota {s : ℕ} (hs : s ≤ m) :
    (((idxB (K := K) X m).filter (· < s)).card : ℤ) - ((idxA (K := K) X m).filter (· < s)).card =
      Module.finrank K ↥(preSpan (K := K) X s ⊓ sufSpan (K := K) X m s) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (preSpan (K := K) X s) (sufSpan (K := K) X m s)
  rw [preSpan_sup_sufSpan X m hs] at h1
  have h2 := finrank_preSpan (K := K) X m s hs
  have h3 := finrank_sufSpan (K := K) X m s
  have h4 := card_idxA (K := K) X m
  have h5 : ((idxA (K := K) X m).filter (· < s)).card +
      ((idxA (K := K) X m).filter (s ≤ ·)).card = (idxA (K := K) X m).card := by
    have := Finset.card_filter_add_card_filter_not (s := idxA (K := K) X m) (· < s)
    simpa only [not_lt] using this
  omega

/-- For `j < m`, `j ∉ A` and `X j ≠ 0`: `X j` is a non-zero vector of `U (j+1) ⊓ W (j+1)`. -/
theorem one_le_finrank_inf_of_notMem {j : ℕ} (hj : j < m) (hA : j ∉ idxA (K := K) X m)
    (hX : X j ≠ 0) :
    1 ≤ Module.finrank K ↥(preSpan (K := K) X (j + 1) ⊓ sufSpan (K := K) X m (j + 1)) := by
  have hW : X j ∈ sufSpan (K := K) X m (j + 1) := by
    by_contra h; exact hA (by simp [idxA, hj, h])
  have hU : X j ∈ preSpan (K := K) X (j + 1) :=
    Submodule.subset_span ⟨j, by simp, rfl⟩
  by_contra hlt
  push Not at hlt
  have h0 : Module.finrank K ↥(preSpan (K := K) X (j + 1) ⊓ sufSpan (K := K) X m (j + 1)) = 0 := by
    omega
  rw [Submodule.finrank_eq_zero] at h0
  have : X j ∈ preSpan (K := K) X (j + 1) ⊓ sufSpan (K := K) X m (j + 1) := ⟨hU, hW⟩
  rw [h0, Submodule.mem_bot] at this
  exact hX this

/-- Spanning along `A`: if every `Y k` (`k ∈ A`) can replace `X k` modulo `W (k+1)`, then
`(Y a)_{a ∈ A, a ≥ k}` spans `W k`. -/
theorem span_image_idxA (Y : ℕ → V)
    (hY : ∀ k < m, k ∈ idxA (K := K) X m →
      (K ∙ Y k) ⊔ sufSpan (K := K) X m (k + 1) = sufSpan (K := K) X m k) (k : ℕ) :
    Submodule.span K (Y '' ↑((idxA (K := K) X m).filter (k ≤ ·))) = sufSpan (K := K) X m k := by
  induction h : m - k generalizing k with
  | zero =>
    rw [sufSpan_of_le X m (by omega)]
    have : (idxA (K := K) X m).filter (k ≤ ·) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro i hi; simp [idxA] at hi; omega
    rw [this, Finset.coe_empty, Set.image_empty, Submodule.span_empty]
  | succ d ih =>
    have hk : k < m := by omega
    by_cases hA : k ∈ idxA (K := K) X m
    · have : (idxA (K := K) X m).filter (k ≤ ·) =
          insert k ((idxA (K := K) X m).filter (k + 1 ≤ ·)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨h1, h2⟩
          rcases Nat.eq_or_lt_of_le h2 with rfl | h3
          · left; rfl
          · right; exact ⟨h1, h3⟩
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨hA, le_rfl⟩
          · exact ⟨h1, by omega⟩
      rw [this, Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert, ih (k + 1) (by omega),
        hY k hk hA]
    · have : (idxA (K := K) X m).filter (k ≤ ·) = (idxA (K := K) X m).filter (k + 1 ≤ ·) := by
        ext i; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨h1, h2⟩
          rcases Nat.eq_or_lt_of_le h2 with rfl | h3
          · exact absurd h1 hA
          · exact ⟨h1, h3⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
      have hx : X k ∈ sufSpan (K := K) X m (k + 1) := by
        by_contra hc; exact hA (by simp [idxA, hk, hc])
      rw [this, ih (k + 1) (by omega), sufSpan_of_lt X m hk,
        sup_eq_right.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)]

/-- Independence along `A` from spanning plus the count `|A| = dim`. -/
theorem linearIndependent_of_span_idxA (Y : ℕ → V)
    (hspan : Submodule.span K (Y '' ↑(idxA (K := K) X m)) = preSpan (K := K) X m) :
    LinearIndependent K (fun i : ↥(idxA (K := K) X m) => Y i) := by
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_coe, Set.finrank]
  have : Set.range (fun i : ↥(idxA (K := K) X m) => Y i) = Y '' ↑(idxA (K := K) X m) := by
    ext v; simp
  rw [this, hspan, card_idxA]

theorem idxA_filter_zero : (idxA (K := K) X m).filter (0 ≤ ·) = idxA (K := K) X m := by
  ext i; simp

/-- **`A` indexes a basis of `span X`** (the lex-last basis). -/
theorem linearIndependent_idxA :
    LinearIndependent K (fun i : ↥(idxA (K := K) X m) => X i) := by
  apply linearIndependent_of_span_idxA (K := K) X m X
  have := span_image_idxA (K := K) X m X (fun k hk _ => (sufSpan_of_lt X m hk).symm) 0
  rw [idxA_filter_zero] at this
  rw [this, preSpan_eq_sufSpan_zero]

/-- `G i = X (i+1) − X i` for `i + 1 < m`, `G (m−1) = X (m−1)`. -/
def Gform (i : ℕ) : V := if i + 1 < m then X (i + 1) - X i else X i

theorem span_sub_sup {u : V} (v : V) {p : Submodule K V} (hu : u ∈ p) :
    (K ∙ (u - v)) ⊔ p = (K ∙ v) ⊔ p := by
  apply le_antisymm
  · apply sup_le _ le_sup_right
    rw [Submodule.span_singleton_le_iff_mem]
    rw [sub_eq_add_neg, add_comm]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.neg_mem _
      (Submodule.mem_span_singleton_self v))) (Submodule.mem_sup_right hu)
  · apply sup_le _ le_sup_right
    rw [Submodule.span_singleton_le_iff_mem]
    have h : u - (u - v) ∈ (K ∙ (u - v)) ⊔ p := by
      rw [sub_eq_add_neg u (u - v)]
      exact Submodule.add_mem _ (Submodule.mem_sup_right hu) (Submodule.mem_sup_left
        (Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)))
    simpa using h

/-- **critic-333 §2, the echelon line: `(G_i)_{i ∈ A}` is a basis of `span X`.** -/
theorem linearIndependent_Gform_idxA :
    LinearIndependent K (fun i : ↥(idxA (K := K) X m) => Gform X m i) := by
  apply linearIndependent_of_span_idxA (K := K) X m (Gform X m)
  have := span_image_idxA (K := K) X m (Gform X m) (fun k hk _ => by
    rw [sufSpan_of_lt X m hk, Gform]
    split_ifs with h1
    · have hu : X (k + 1) ∈ sufSpan (K := K) X m (k + 1) :=
        Submodule.subset_span ⟨k + 1, ⟨le_rfl, h1⟩, rfl⟩
      rw [span_sub_sup _ hu]
    · rfl) 0
  rw [idxA_filter_zero] at this
  rw [this, preSpan_eq_sufSpan_zero]

/-- `Φ i = ∑_{i ≤ j < m} f j`. -/
def Phi (f : ℕ → ℤ) (i : ℕ) : ℤ := ∑ j ∈ Finset.Ico i m, f j

theorem sum_Phi_eq (f : ℕ → ℤ) (S : Finset ℕ) (_hS : S ⊆ range m) :
    ∑ i ∈ S, Phi m f i = ∑ j ∈ range m, f j * (S.filter (· < j + 1)).card := by
  unfold Phi
  rw [Finset.sum_comm' (t' := range m) (s' := fun j => S.filter (· < j + 1))]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  · intro i j
    simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi, h1, h2⟩; exact ⟨⟨hi, by omega⟩, h2⟩
    · rintro ⟨⟨hi, h1⟩, h2⟩; exact ⟨hi, by omega, h2⟩

/-- **The gain identity** `g = ∑_B Φ − ∑_A Φ = ∑_{j<m} f j · dim(U (j+1) ⊓ W (j+1))`
(critic-333 §2: `Σ_BΦ_b = Σ f_j β(j)`, `Σ_AΦ_a = Σ f_j ι(j)`). -/
theorem gain_eq (f : ℕ → ℤ) :
    ∑ b ∈ idxB (K := K) X m, Phi m f b - ∑ a ∈ idxA (K := K) X m, Phi m f a =
      ∑ j ∈ range m, f j *
        Module.finrank K ↥(preSpan (K := K) X (j + 1) ⊓ sufSpan (K := K) X m (j + 1)) := by
  rw [sum_Phi_eq m f (idxB (K := K) X m) (Finset.filter_subset _ _),
    sum_Phi_eq m f (idxA (K := K) X m) (Finset.filter_subset _ _), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [← mul_sub, beta_sub_iota X m (by omega : j + 1 ≤ m)]

/-- **The matroid inequality (break-B2c Step 5, critic-333 §2).** If `f ≥ 0` and no `X j`
vanishes, the gain is at least `∑_{j<m, j∉A} f j`. -/
theorem gain_ge (f : ℕ → ℤ) (hf : ∀ j, 0 ≤ f j) (hX : ∀ j < m, X j ≠ 0) :
    ∑ j ∈ (range m).filter (· ∉ idxA (K := K) X m), f j ≤
      ∑ b ∈ idxB (K := K) X m, Phi m f b - ∑ a ∈ idxA (K := K) X m, Phi m f a := by
  rw [gain_eq, Finset.sum_filter]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [Finset.mem_range] at hj
  by_cases hA : j ∈ idxA (K := K) X m
  · simp only [hA, not_true_eq_false, ite_false]
    exact mul_nonneg (hf j) (by positivity)
  · simp only [hA, not_false_eq_true, ite_true]
    have := one_le_finrank_inf_of_notMem X m hj hA (hX j hj)
    have h1 : (1 : ℤ) ≤ (Module.finrank K ↥(preSpan (K := K) X (j + 1) ⊓
        sufSpan (K := K) X m (j + 1)) : ℤ) := by exact_mod_cast this
    nlinarith [hf j]

/-- The last index is always in `A` when `X (m−1) ≠ 0`. -/
theorem last_mem_idxA {m : ℕ} (hm : 0 < m) (hX : X (m - 1) ≠ 0) : m - 1 ∈ idxA (K := K) X m := by
  simp only [idxA, Finset.mem_filter, Finset.mem_range]
  refine ⟨by omega, ?_⟩
  rw [sufSpan_of_le X m (by omega), Submodule.mem_bot]; exact hX

end Matroid

/-! ## Part 3b. The queue side of Step 5

`π_k = ρ_1 ⋯ ρ_k`, `M_0 = 1`, `M_k = max(M_{k−1}, π_k)` (so `M_k = max(1, π_1, …, π_k)`).
For `ρ > 0`: `M_k / M_{k−1} ≤ max(1, ρ_k)` and
`∏_{i∈A} M_i/M_{i−1} ≥ ∏_{i∈A} ρ_i · ∏_{j∉A} min(1, ρ_j)` (indices `1..m`). -/

section Queue

/-- `π k = ρ 1 ⋯ ρ k`. -/
def piQ (ρ : ℕ → ℝ) (k : ℕ) : ℝ := ∏ i ∈ Finset.Icc 1 k, ρ i

/-- `M 0 = 1`, `M k = max (M (k−1)) (π k)`. -/
noncomputable def MQ (ρ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => max (MQ ρ k) (piQ ρ (k + 1))

theorem piQ_succ (ρ : ℕ → ℝ) (k : ℕ) : piQ ρ (k + 1) = piQ ρ k * ρ (k + 1) := by
  unfold piQ; rw [Finset.prod_Icc_succ_top (by omega)]

theorem MQ_pos (ρ : ℕ → ℝ) (k : ℕ) : 0 < MQ ρ k := by
  induction k with
  | zero => simp [MQ]
  | succ k ih => exact lt_max_of_lt_left ih

theorem piQ_le_MQ (ρ : ℕ → ℝ) (k : ℕ) : piQ ρ k ≤ MQ ρ k := by
  cases k with
  | zero => simp [piQ, MQ]
  | succ k => exact le_max_right _ _

theorem MQ_succ_le (ρ : ℕ → ℝ) (hρ : ∀ i, 0 < ρ i) (k : ℕ) :
    MQ ρ (k + 1) ≤ MQ ρ k * max 1 (ρ (k + 1)) := by
  have hM := MQ_pos ρ k
  show max (MQ ρ k) (piQ ρ (k + 1)) ≤ _
  rw [piQ_succ]
  apply max_le
  · exact le_mul_of_one_le_right hM.le (le_max_left _ _)
  · exact mul_le_mul (piQ_le_MQ ρ k) (le_max_right _ _) (hρ _).le hM.le

/-- **Queue side.** For `A ⊆ {1..m}`:
`∏_{i∈A} M_i/M_{i−1} ≥ ∏_{i∈A} ρ_i · ∏_{j∈{1..m}∖A} min(1, ρ_j)`. -/
theorem queue_ratio_ge (ρ : ℕ → ℝ) (hρ : ∀ i, 0 < ρ i) (m : ℕ) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 m) :
    (∏ i ∈ A, ρ i) * ∏ j ∈ Finset.Icc 1 m \ A, min 1 (ρ j) ≤
      ∏ i ∈ A, MQ ρ i / MQ ρ (i - 1) := by
  set q : ℕ → ℝ := fun i => MQ ρ i / MQ ρ (i - 1) with hq
  have hqpos : ∀ i, 0 < q i := fun i => div_pos (MQ_pos ρ i) (MQ_pos ρ (i - 1))
  have hqle : ∀ i, 1 ≤ i → q i ≤ max 1 (ρ i) := by
    intro i hi
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    simp only [hq, Nat.add_sub_cancel]
    rw [div_le_iff₀ (MQ_pos ρ k), mul_comm]
    exact MQ_succ_le ρ hρ k
  -- telescoping: ∏_{1..m} q = M m
  have htel : ∀ n, ∏ i ∈ Finset.Icc 1 n, q i = MQ ρ n := by
    intro n
    induction n with
    | zero => simp [MQ]
    | succ n ih =>
      rw [Finset.prod_Icc_succ_top (by omega), ih]
      simp only [hq, Nat.add_sub_cancel]
      field_simp [(MQ_pos ρ n).ne']
  have hsplit := Finset.prod_sdiff hA (f := q)
  rw [htel] at hsplit
  -- ∏_{A} q = M m / ∏_{∁A} q ≥ π m / ∏_{∁A} max(1,ρ)
  have hc_pos : 0 < ∏ j ∈ Finset.Icc 1 m \ A, q j := Finset.prod_pos fun j _ => hqpos j
  have hc_le : ∏ j ∈ Finset.Icc 1 m \ A, q j ≤ ∏ j ∈ Finset.Icc 1 m \ A, max 1 (ρ j) :=
    Finset.prod_le_prod₀ (fun j _ => (hqpos j).le)
      (fun j hj => hqle j (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hj).1).1)
  have hpi : piQ ρ m = (∏ i ∈ A, ρ i) * ∏ j ∈ Finset.Icc 1 m \ A, ρ j := by
    unfold piQ; rw [← Finset.prod_sdiff hA, mul_comm]
  have hmin : ∀ j, min 1 (ρ j) * max 1 (ρ j) = ρ j := by
    intro j
    rcases le_total 1 (ρ j) with h | h
    · rw [min_eq_left h, max_eq_right h, one_mul]
    · rw [min_eq_right h, max_eq_left h, mul_one]
  have hprod : (∏ j ∈ Finset.Icc 1 m \ A, min 1 (ρ j)) * ∏ j ∈ Finset.Icc 1 m \ A, max 1 (ρ j) =
      ∏ j ∈ Finset.Icc 1 m \ A, ρ j := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ => hmin j
  have hAq_pos : 0 < ∏ i ∈ A, q i := Finset.prod_pos fun i _ => hqpos i
  have hmax_pos : 0 < ∏ j ∈ Finset.Icc 1 m \ A, max 1 (ρ j) :=
    Finset.prod_pos fun j _ => lt_max_of_lt_left one_pos
  have hAρ : 0 ≤ ∏ i ∈ A, ρ i := Finset.prod_nonneg fun i _ => (hρ i).le
  -- (∏_A ρ)(∏ min)(∏ max) = π m ≤ M m = (∏_{∁A} q)(∏_A q) ≤ (∏ max)(∏_A q)
  have key : (∏ i ∈ A, ρ i) * (∏ j ∈ Finset.Icc 1 m \ A, min 1 (ρ j)) *
      ∏ j ∈ Finset.Icc 1 m \ A, max 1 (ρ j) ≤
      (∏ i ∈ A, q i) * ∏ j ∈ Finset.Icc 1 m \ A, max 1 (ρ j) := by
    rw [mul_assoc, hprod, ← hpi]
    calc piQ ρ m ≤ MQ ρ m := piQ_le_MQ ρ m
      _ = (∏ j ∈ Finset.Icc 1 m \ A, q j) * ∏ i ∈ A, q i := hsplit.symm
      _ ≤ (∏ j ∈ Finset.Icc 1 m \ A, max 1 (ρ j)) * ∏ i ∈ A, q i :=
          mul_le_mul_of_nonneg_right hc_le hAq_pos.le
      _ = _ := mul_comm _ _
  exact le_of_mul_le_mul_right key hmax_pos

end Queue

end CollatzConjecture.Ledger.RunArcPieces
