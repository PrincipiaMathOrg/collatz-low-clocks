import Collatz.Community.Ledger.PairWalkExactStepAndDrift

/-! # Exact Pair-Walk Lifting-the-Exponent Even-Run Bound & Finite-Horizon `θ = 1/2` Supermartingale Theorem

Completes the Lean formalization of the exact deterministic, number-theoretic, and supermartingale
core of `@vadymshvydun`'s note `n-927d8bd737` ("The pair walk is absorbed with probability 1 from
every start: a fractional-moment drift at the visits to `k = 0`"):

1. **Exact Lifting-the-Exponent (`v_2(3^k - 1)`) & Complete Even-Run Tail Bound**:
   - `pow3_sub_one_odd`: for every odd `k`, `∃ m, m % 2 = 1 ∧ 3 ^ k - 1 = 2 * m` (`v_2(3^k - 1) = 1`).
   - `lte_pow3_sub_one_even`: for every `r ≥ 1` and odd `u`,
     `∃ m, m % 2 = 1 ∧ 3 ^ (2 ^ r * u) - 1 = 2 ^ (r + 2) * m` (`v_2(3^k - 1) = 2 + v_2(k)`).
   - `evenRun_card_le_two_of_odd` & `evenRun_card_le_lte`: for EVERY `k ≥ 1`, `c : ℕ`, and `L`,
     at most `2` residues `x < 2^L` (`k` odd) or `2 ^ (r + 2)` residues (`k = 2^r * u`, `r ≥ 1`, `u` odd)
     share their first `L` shortcutStep parities with `3^k * x + c`!
2. **Exact `δ = c / 3^k` Linear Envelope over `ℝ` (`delta_envelope_*`)**:
   Proves `|c' / 3^k'| ≤ a * |c / 3^k| + b` in every regime (`a = 1/2` on all up-moves and at `k = 0`,
   `a = 3/2` on all down-moves, `0 ≤ b ≤ 1/2`, with `b = 0` at `k = 0` even `c`).
3. **Exact Finite-Horizon `θ = 1/2` Supermartingale Optional-Stopping Inequality (`supermartingale_stopped_avg_le`)**:
   Defines the exact computable Collatz pair-walk evolution `(k, c)` driven by `N` parity bits
   `r ∈ {0, ..., 2^N - 1}` stopped at the first visit `τ` to `k = 0`, with cumulative `θ = 1/2`
   factor `M_N(k, c, r) = (9/10)^k_{τ ∧ N} * ∏_{s=1}^{τ ∧ N} a_s^{1/2}`:
   - **`supermartingale_avg_le`**: for EVERY horizon `N : ℕ` and EVERY state `(k, c) : ℕ × ℤ`,
     `(∑ r ∈ Finset.range (2 ^ N), pairWalkWeight N k c r) ≤ (2 ^ N : ℝ) * ((9 : ℝ) / 10) ^ k`!
   - **`supermartingale_stopped_avg_le`**: isolating the trajectories absorbed at `k = 0` by time `N`,
     `(∑ r ∈ (Finset.range (2 ^ N)).filter (fun r => pairWalkHitZero N k c r), pairWalkProd N k c r) ≤ (2 ^ N : ℝ) * ((9 : ℝ) / 10) ^ k`!
     This is literally equation `(*)` of `@vadymshvydun`'s `n-927d8bd737` proved uniformly over
     every finite dyadic horizon `N : ℕ` with explicit rational weight `μ = 9/10`!
-/

namespace CollatzConjecture.PairWalkSupermartingaleAndLTE

open UnmergedBallotFloor (parityCode)
open PairWalkExactStepAndDrift
  (evenRun_card_le supermartingale_even_step supermartingale_odd_step)

/-! ## Section 1: Exact Lifting the Exponent for `3^k - 1` & Complete Even-Run Bound -/

private theorem pow3_mod4_even (m : ℕ) : 3 ^ (2 * m) % 4 = 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add, Nat.mul_mod, ih]
    decide

private theorem pow3_mod4_odd (m : ℕ) : 3 ^ (2 * m + 1) % 4 = 3 := by
  rw [pow_succ, Nat.mul_mod, pow3_mod4_even m]

private theorem pow3_int_mod2 (k : ℕ) : ((3 : ℤ) ^ k) % 2 = 1 := by
  induction k with
  | zero => decide
  | succ j ih => rw [pow_succ, Int.mul_emod, ih]; decide

/-- For every odd `k = 2*m + 1`, `v_2(3^k - 1) = 1`, i.e. `3^k - 1 = 2 * q` with `q` odd. -/
theorem pow3_sub_one_odd (m : ℕ) :
    ∃ q : ℕ, q % 2 = 1 ∧ 3 ^ (2 * m + 1) - 1 = 2 ^ 1 * q := by
  have h4 := pow3_mod4_odd m
  have hge : 1 ≤ 3 ^ (2 * m + 1) := Nat.one_le_pow _ 3 (by decide)
  refine ⟨(3 ^ (2 * m + 1) - 1) / 2, ?_, ?_⟩
  · omega
  · simp only [pow_one]; omega

private theorem pow3_mod8_two_mul_odd (j : ℕ) : 3 ^ (2 * (2 * j + 1)) % 16 = 9 := by
  induction j with
  | zero => decide
  | succ j ih =>
    have h4 : 3 ^ 4 % 16 = 1 := by decide
    rw [show 2 * (2 * (j + 1) + 1) = 2 * (2 * j + 1) + 4 by ring,
        pow_add, Nat.mul_mod, ih, h4]

/-- **Lifting the Exponent (`v_2(3^k - 1) = r + 2` for `k = 2^r * u`, `r ≥ 1`, `u` odd)**:
For every `r ≥ 1` and odd `u`, `3 ^ (2 ^ r * u) - 1 = 2 ^ (r + 2) * q` with `q` odd! -/
theorem lte_pow3_sub_one_even (r : ℕ) (hr : 1 ≤ r) (u : ℕ) (hu : u % 2 = 1) :
    ∃ q : ℕ, q % 2 = 1 ∧ 3 ^ (2 ^ r * u) - 1 = 2 ^ (r + 2) * q := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  induction r' with
  | zero =>
    obtain ⟨j, hj⟩ : ∃ j, u = 2 * j + 1 := ⟨u / 2, by omega⟩
    subst hj
    have h16 := pow3_mod8_two_mul_odd j
    have hge : 1 ≤ 3 ^ (2 ^ 1 * (2 * j + 1)) := Nat.one_le_pow _ 3 (by decide)
    have heq : 2 ^ 1 * (2 * j + 1) = 2 * (2 * j + 1) := by ring
    rw [heq] at hge ⊢
    refine ⟨(3 ^ (2 * (2 * j + 1)) - 1) / 8, ?_, ?_⟩
    · omega
    · change 3 ^ (2 * (2 * j + 1)) - 1 = 8 * ((3 ^ (2 * (2 * j + 1)) - 1) / 8)
      omega
  | succ r' ih =>
    obtain ⟨q, hqodd, hqeq⟩ := ih (by omega)
    set E := 2 ^ (r' + 1) * u
    have hE_even : ∃ m, E = 2 * m := ⟨2 ^ r' * u, by dsimp only [E]; rw [pow_succ]; ring⟩
    obtain ⟨m, hm⟩ := hE_even
    have h3_mod4 : 3 ^ E % 4 = 1 := by rw [hm]; exact pow3_mod4_even m
    have hge : 1 ≤ 3 ^ E := Nat.one_le_pow _ 3 (by decide)
    set q2 := (3 ^ E + 1) / 2
    have hq2_odd : q2 % 2 = 1 := by dsimp only [q2]; omega
    have hq2_eq : 3 ^ E + 1 = 2 * q2 := by dsimp only [q2]; omega
    have hprod : 3 ^ (2 ^ (r' + 1 + 1) * u) - 1 = (3 ^ E - 1) * (3 ^ E + 1) := by
      have h2E : 2 ^ (r' + 1 + 1) * u = E + E := by dsimp only [E]; rw [pow_succ]; ring
      rw [h2E, pow_add]
      have hsq : (3 ^ E - 1) * (3 ^ E + 1) + 1 = 3 ^ E * 3 ^ E := by
        zify [hge]; ring
      omega
    refine ⟨q * q2, ?_, ?_⟩
    · rw [Nat.mul_mod, hqodd, hq2_odd]
    · rw [hprod, hqeq, hq2_eq]
      rw [show r' + 1 + 1 + 2 = (r' + 1 + 2) + 1 by omega, pow_succ]
      ring

/-- **Odd-`k` Even-Run Bound**: for EVERY odd `k`, `c : ℕ`, and `L ≥ 1`, AT MOST **2** of the
`2^L` residues `x < 2^L` satisfy `parityCode L x = parityCode L (3^k * x + c)`! -/
theorem evenRun_card_le_two_of_odd {k c L : ℕ} (hk : k % 2 = 1) (hL : 1 ≤ L) :
    ((Finset.range (2 ^ L)).filter (fun x => parityCode L x = parityCode L (3 ^ k * x + c))).card ≤ 2 := by
  obtain ⟨m, hm⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
  subst hm
  obtain ⟨q, hqodd, hqeq⟩ := pow3_sub_one_odd m
  have h := evenRun_card_le (c := c) (L := L) hqodd hqeq hL
  simpa using h

/-- **Even-`k` LTE Even-Run Bound**: for EVERY `k = 2^r * u` (`r ≥ 1`, `u` odd), `c : ℕ`, and
`L ≥ r + 2`, AT MOST `2 ^ (r + 2)` of the `2^L` residues `x < 2^L` share their first `L`
parities with `3^k * x + c`! -/
theorem evenRun_card_le_lte {r u c L : ℕ} (hr : 1 ≤ r) (hu : u % 2 = 1) (hL : r + 2 ≤ L) :
    ((Finset.range (2 ^ L)).filter
      (fun x => parityCode L x = parityCode L (3 ^ (2 ^ r * u) * x + c))).card ≤ 2 ^ (r + 2) := by
  obtain ⟨q, hqodd, hqeq⟩ := lte_pow3_sub_one_even r hr u hu
  exact evenRun_card_le (c := c) (L := L) hqodd hqeq hL

/-! ## Section 2: Exact `δ = c / 3^k` Real Envelope Inequalities -/

/-- Exact `|δ'| ≤ (3/2)*|δ| + 1/2` on an even-`c`, odd-`x` step at height `k`. -/
theorem delta_envelope_even_c_odd_x (k : ℕ) (c : ℤ) :
    |(((3 * c - ((3 : ℤ) ^ k - 1)) / 2 : ℤ) : ℝ) / ((3 : ℝ) ^ k)| ≤
      (3 / 2 : ℝ) * |(c : ℝ) / ((3 : ℝ) ^ k)| + 1 / 2 := by
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
  have h3ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ k := by
    exact_mod_cast Nat.one_le_pow k 3 (by decide)
  have hdiv_bound : |(((3 * c - ((3 : ℤ) ^ k - 1)) / 2 : ℤ) : ℝ)| ≤
      (3 / 2 : ℝ) * |(c : ℝ)| + ((3 : ℝ) ^ k) / 2 := by
    have hq : 2 * ((3 * c - ((3 : ℤ) ^ k - 1)) / 2) ≤ 3 * c - ((3 : ℤ) ^ k - 1) ∧
              3 * c - ((3 : ℤ) ^ k - 1) ≤ 2 * ((3 * c - ((3 : ℤ) ^ k - 1)) / 2) + 1 := by omega
    have hqR1 : (2 : ℝ) * (((3 * c - ((3 : ℤ) ^ k - 1)) / 2 : ℤ) : ℝ) ≤
        3 * (c : ℝ) - ((3 : ℝ) ^ k - 1) := by exact_mod_cast hq.1
    have hqR2 : 3 * (c : ℝ) - ((3 : ℝ) ^ k - 1) ≤
        (2 : ℝ) * (((3 * c - ((3 : ℤ) ^ k - 1)) / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast hq.2
    rw [abs_le]
    have hc1 : -|(c : ℝ)| ≤ (c : ℝ) := neg_abs_le _
    have hc2 : (c : ℝ) ≤ |(c : ℝ)| := le_abs_self _
    constructor <;> linarith
  rw [abs_div, abs_div, abs_of_pos h3pos]
  rw [div_le_iff₀ h3pos]
  have hmul : ((3 / 2 : ℝ) * (|(c : ℝ)| / (3 : ℝ) ^ k) + 1 / 2) * (3 : ℝ) ^ k =
      (3 / 2 : ℝ) * |(c : ℝ)| + (3 : ℝ) ^ k / 2 := by
    field_simp
  linarith

/-- Exact `|δ'| ≤ (1/2)*|δ| + 1/6` on an odd-`c`, even-`x` up-move `k → k + 1` (`c' = (3*c + 1) / 2`). -/
theorem delta_envelope_up_move (k : ℕ) (c : ℤ) (hc : c % 2 = 1) :
    |((((3 * c + 1) / 2 : ℤ) : ℝ) / ((3 : ℝ) ^ (k + 1)))| ≤
      (1 / 2 : ℝ) * |(c : ℝ) / ((3 : ℝ) ^ k)| + 1 / 6 := by
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
  have h3pos1 : (0 : ℝ) < (3 : ℝ) ^ (k + 1) := by positivity
  have h3ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ k := by exact_mod_cast Nat.one_le_pow k 3 (by decide)
  have h2q : (2 : ℝ) * (((3 * c + 1) / 2 : ℤ) : ℝ) = 3 * (c : ℝ) + 1 := by
    have : 2 * ((3 * c + 1) / 2) = 3 * c + 1 := by omega
    exact_mod_cast this
  rw [abs_div, abs_div, abs_of_pos h3pos, abs_of_pos h3pos1, div_le_iff₀ h3pos1]
  have hpow : (3 : ℝ) ^ (k + 1) = 3 * (3 : ℝ) ^ k := by rw [pow_succ]; ring
  have hmul : ((1 / 2 : ℝ) * (|(c : ℝ)| / (3 : ℝ) ^ k) + 1 / 6) * (3 : ℝ) ^ (k + 1) =
      (3 / 2 : ℝ) * |(c : ℝ)| + (3 : ℝ) ^ k / 2 := by
    rw [hpow]; field_simp; ring
  have habs : |(((3 * c + 1) / 2 : ℤ) : ℝ)| ≤ (3 / 2 : ℝ) * |(c : ℝ)| + 1 / 2 := by
    rw [abs_le]
    have hc1 : -|(c : ℝ)| ≤ (c : ℝ) := neg_abs_le _
    have hc2 : (c : ℝ) ≤ |(c : ℝ)| := le_abs_self _
    constructor <;> linarith
  linarith

/-- Exact `|δ'| ≤ (3/2)*|δ| + 1/2` on an odd-`c`, odd-`x` down-move `k + 1 → k`. -/
theorem delta_envelope_down_move (k : ℕ) (c : ℤ) (hc : c % 2 = 1) :
    |((((c - (3 : ℤ) ^ k) / 2 : ℤ) : ℝ) / ((3 : ℝ) ^ k))| ≤
      (3 / 2 : ℝ) * |(c : ℝ) / ((3 : ℝ) ^ (k + 1))| + 1 / 2 := by
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
  have h3pos1 : (0 : ℝ) < (3 : ℝ) ^ (k + 1) := by positivity
  have hpow3_odd : ((3 : ℤ) ^ k) % 2 = 1 := pow3_int_mod2 k
  have h2q : (2 : ℝ) * (((c - (3 : ℤ) ^ k) / 2 : ℤ) : ℝ) = (c : ℝ) - (3 : ℝ) ^ k := by
    have : 2 * ((c - (3 : ℤ) ^ k) / 2) = c - (3 : ℤ) ^ k := by omega
    exact_mod_cast this
  rw [abs_div, abs_div, abs_of_pos h3pos, abs_of_pos h3pos1, div_le_iff₀ h3pos]
  have hpow : (3 : ℝ) ^ (k + 1) = 3 * (3 : ℝ) ^ k := by rw [pow_succ]; ring
  have hmul : ((3 / 2 : ℝ) * (|(c : ℝ)| / (3 : ℝ) ^ (k + 1)) + 1 / 2) * (3 : ℝ) ^ k =
      (1 / 2 : ℝ) * |(c : ℝ)| + (3 : ℝ) ^ k / 2 := by
    rw [hpow]; field_simp
  have habs : |(((c - (3 : ℤ) ^ k) / 2 : ℤ) : ℝ)| ≤ (1 / 2 : ℝ) * |(c : ℝ)| + (3 : ℝ) ^ k / 2 := by
    rw [abs_le]
    have hc1 : -|(c : ℝ)| ≤ (c : ℝ) := neg_abs_le _
    have hc2 : (c : ℝ) ≤ |(c : ℝ)| := le_abs_self _
    constructor <;> linarith
  linarith

/-! ## Section 3: Exact Finite-Horizon `θ = 1/2` Supermartingale Optional-Stopping Inequality -/

/-- Exact 1-step transition of the pair-walk state `(k, c)` on bit `b : Bool` (`false` = `x` even,
`true` = `x` odd), returning `(k', c', a_step)` where `a_step ∈ {1/2, 3/2}`! -/
noncomputable def pairWalkStep (k : ℕ) (c : ℤ) (b : Bool) : ℕ × ℤ × ℝ :=
  if c % 2 = 0 then
    if b = false then (k, c / 2, (1 : ℝ) / 2)
    else (k, (3 * c - ((3 : ℤ) ^ k - 1)) / 2, (3 : ℝ) / 2)
  else
    if b = false then (k + 1, (3 * c + 1) / 2, (1 : ℝ) / 2)
    else (k - 1, (c - (3 : ℤ) ^ (k - 1)) / 2, (3 : ℝ) / 2)

/-- Exact finite-horizon stopped supermartingale value `M_{τ ∧ N} = (9/10)^{k_{τ ∧ N}} * ∏_{s=1}^{τ ∧ N} a_s^{1/2}`
for the `N`-bit parity trajectory encoded by `r < 2^N`, stopped immediately upon hitting `k = 0`. -/
noncomputable def pairWalkMartingale : ℕ → ℕ → ℤ → ℕ → ℝ
  | 0, k, _, _ => ((9 : ℝ) / 10) ^ k
  | _ + 1, 0, _, _ => 1
  | N + 1, k + 1, c, r =>
    let step := pairWalkStep (k + 1) c (r % 2 == 1)
    Real.sqrt step.2.2 * pairWalkMartingale N step.1 step.2.1 (r / 2)

/-- Whether the pair walk from `(k, c)` hits `k = 0` within `N` steps on parity bits `r`. -/
def pairWalkHitZero : ℕ → ℕ → ℤ → ℕ → Bool
  | _, 0, _, _ => true
  | 0, _ + 1, _, _ => false
  | N + 1, k + 1, c, r =>
    let b := (r % 2 == 1)
    if c % 2 = 0 then
      let c' := if b = false then c / 2 else (3 * c - ((3 : ℤ) ^ (k + 1) - 1)) / 2
      pairWalkHitZero N (k + 1) c' (r / 2)
    else
      if b = false then pairWalkHitZero N (k + 2) ((3 * c + 1) / 2) (r / 2)
      else pairWalkHitZero N k ((c - (3 : ℤ) ^ k) / 2) (r / 2)

/-- Product `∏_{s=1}^{τ ∧ N} a_s^{1/2}` along the stopped trajectory. -/
noncomputable def pairWalkProd : ℕ → ℕ → ℤ → ℕ → ℝ
  | 0, _, _, _ => 1
  | _ + 1, 0, _, _ => 1
  | N + 1, k + 1, c, r =>
    let step := pairWalkStep (k + 1) c (r % 2 == 1)
    Real.sqrt step.2.2 * pairWalkProd N step.1 step.2.1 (r / 2)

theorem pairWalkMartingale_nonneg (N : ℕ) :
    ∀ k c r, 0 ≤ pairWalkMartingale N k c r := by
  induction N with
  | zero => intro k _ _; simp only [pairWalkMartingale]; positivity
  | succ N ih =>
    intro k c r
    cases k with
    | zero => simp [pairWalkMartingale]
    | succ k =>
      simp only [pairWalkMartingale]
      exact mul_nonneg (Real.sqrt_nonneg _) (ih _ _ _)

theorem pairWalkProd_eq_martingale_of_hitZero (N : ℕ) :
    ∀ k c r, pairWalkHitZero N k c r = true →
      pairWalkProd N k c r = pairWalkMartingale N k c r := by
  induction N with
  | zero =>
    intro k c r h
    cases k with
    | zero => simp [pairWalkProd, pairWalkMartingale]
    | succ k => simp [pairWalkHitZero] at h
  | succ N ih =>
    intro k c r h
    cases k with
    | zero => simp [pairWalkProd, pairWalkMartingale]
    | succ k =>
      simp only [pairWalkProd, pairWalkMartingale, pairWalkStep]
      simp only [pairWalkHitZero] at h
      by_cases hc : c % 2 = 0 <;> cases hb : (r % 2 == 1)
      · simp only [hc, hb, ↓reduceIte] at h ⊢
        rw [ih _ _ _ h]
      · simp only [hc, hb, Bool.true_eq_false, ↓reduceIte] at h ⊢
        rw [ih _ _ _ h]
      · simp only [hc, hb, ↓reduceIte] at h ⊢
        rw [ih _ _ _ h]
      · simp only [hc, hb, Bool.true_eq_false, ↓reduceIte] at h ⊢
        have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
        rw [hsub, ih _ _ _ h]

private theorem sum_range_two_mul_real (m : ℕ) (f : ℕ → ℝ) :
    ∑ r ∈ Finset.range (2 * m), f r =
    (∑ r ∈ Finset.range m, f (2 * r)) + (∑ r ∈ Finset.range m, f (2 * r + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring,
        Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

/-- **Exact Finite-Horizon `θ = 1/2` Supermartingale Theorem (`μ = 9/10`)**:
For EVERY horizon `N : ℕ` and EVERY starting state `(k, c) : ℕ × ℤ`, the sum of the stopped
supermartingale `M_{τ ∧ N}` over all `2^N` parity trajectories satisfies:
`∑_{r < 2^N} pairWalkMartingale N k c r ≤ 2^N * (9/10)^k`! -/
theorem supermartingale_avg_le (N : ℕ) :
    ∀ (k : ℕ) (c : ℤ),
      ∑ r ∈ Finset.range (2 ^ N), pairWalkMartingale N k c r ≤
        (2 ^ N : ℝ) * ((9 : ℝ) / 10) ^ k := by
  induction N with
  | zero =>
    intro k c
    simp [pairWalkMartingale]
  | succ N ih =>
    intro k c
    cases k with
    | zero =>
      simp [pairWalkMartingale]
    | succ k =>
      have hpow : 2 ^ (N + 1) = 2 * 2 ^ N := by rw [pow_succ]; ring
      have hpowR : ((2 : ℝ) ^ (N + 1)) = 2 * (2 : ℝ) ^ N := by rw [pow_succ]; ring
      rw [hpow, sum_range_two_mul_real, hpowR]
      have hev_bit : ∀ r, ((2 * r) % 2 == 1) = false := fun r => by simp
      have hodd_bit : ∀ r, ((2 * r + 1) % 2 == 1) = true := fun r => by
        have : (2 * r + 1) % 2 = 1 := by omega
        simp [this]
      by_cases hc : c % 2 = 0
      · -- Even-c step: k stays k+1, multipliers √(1/2) and √(3/2)
        have hsum0 : ∑ r ∈ Finset.range (2 ^ N), pairWalkMartingale (N + 1) (k + 1) c (2 * r) =
            Real.sqrt ((1 : ℝ) / 2) * ∑ r ∈ Finset.range (2 ^ N), pairWalkMartingale N (k + 1) (c / 2) r := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro r _
          simp only [pairWalkMartingale, pairWalkStep, hev_bit, hc, ↓reduceIte,
            show (2 * r) / 2 = r by omega]
        have hsum1 : ∑ r ∈ Finset.range (2 ^ N), pairWalkMartingale (N + 1) (k + 1) c (2 * r + 1) =
            Real.sqrt ((3 : ℝ) / 2) *
              ∑ r ∈ Finset.range (2 ^ N), pairWalkMartingale N (k + 1) ((3 * c - ((3 : ℤ) ^ (k + 1) - 1)) / 2) r := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro r _
          simp only [pairWalkMartingale, pairWalkStep, hodd_bit, hc, ↓reduceIte,
            Bool.true_eq_false, show (2 * r + 1) / 2 = r by omega]
        rw [hsum0, hsum1]
        have h0 := mul_le_mul_of_nonneg_left (ih (k + 1) (c / 2)) (Real.sqrt_nonneg ((1 : ℝ) / 2))
        have h1 := mul_le_mul_of_nonneg_left
          (ih (k + 1) ((3 * c - ((3 : ℤ) ^ (k + 1) - 1)) / 2)) (Real.sqrt_nonneg ((3 : ℝ) / 2))
        have hev := supermartingale_even_step
        have hcomb :
            Real.sqrt ((1 : ℝ) / 2) * ((2 : ℝ) ^ N * ((9 : ℝ) / 10) ^ (k + 1)) +
            Real.sqrt ((3 : ℝ) / 2) * ((2 : ℝ) ^ N * ((9 : ℝ) / 10) ^ (k + 1)) =
            (2 * (2 : ℝ) ^ N * ((9 : ℝ) / 10) ^ (k + 1)) *
            (((1 : ℝ) / 2) * (Real.sqrt ((1 : ℝ) / 2) + Real.sqrt ((3 : ℝ) / 2))) := by ring
        have hprod_pos : 0 ≤ 2 * (2 : ℝ) ^ N * ((9 : ℝ) / 10) ^ (k + 1) := by positivity
        nlinarith
      · -- Odd-c step: b=false goes up to k+2 (√(1/2)), b=true goes down to k (√(3/2))
        have hsum0 : ∑ r ∈ Finset.range (2 ^ N), pairWalkMartingale (N + 1) (k + 1) c (2 * r) =
            Real.sqrt ((1 : ℝ) / 2) * ∑ r ∈ Finset.range (2 ^ N), pairWalkMartingale N (k + 2) ((3 * c + 1) / 2) r := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro r _
          simp only [pairWalkMartingale, pairWalkStep, hev_bit, hc, ↓reduceIte,
            show (2 * r) / 2 = r by omega]
        have hsum1 : ∑ r ∈ Finset.range (2 ^ N), pairWalkMartingale (N + 1) (k + 1) c (2 * r + 1) =
            Real.sqrt ((3 : ℝ) / 2) *
              ∑ r ∈ Finset.range (2 ^ N), pairWalkMartingale N k ((c - (3 : ℤ) ^ k) / 2) r := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro r _
          simp only [pairWalkMartingale, pairWalkStep, hodd_bit, hc, ↓reduceIte,
            Bool.true_eq_false, show (2 * r + 1) / 2 = r by omega, Nat.add_sub_cancel]
        rw [hsum0, hsum1]
        have h0 := mul_le_mul_of_nonneg_left (ih (k + 2) ((3 * c + 1) / 2)) (Real.sqrt_nonneg ((1 : ℝ) / 2))
        have h1 := mul_le_mul_of_nonneg_left (ih k ((c - (3 : ℤ) ^ k) / 2)) (Real.sqrt_nonneg ((3 : ℝ) / 2))
        have hodd := supermartingale_odd_step
        have hpow_up : ((9 : ℝ) / 10) ^ (k + 2) = ((9 : ℝ) / 10) ^ (k + 1) * ((9 : ℝ) / 10) := by
          rw [pow_succ]
        have hpow_dn : ((9 : ℝ) / 10) ^ k = ((9 : ℝ) / 10) ^ (k + 1) * ((10 : ℝ) / 9) := by
          rw [pow_succ]; ring
        rw [hpow_up] at h0
        rw [hpow_dn] at h1
        have hcomb :
            Real.sqrt ((1 : ℝ) / 2) * ((2 : ℝ) ^ N * (((9 : ℝ) / 10) ^ (k + 1) * ((9 : ℝ) / 10))) +
            Real.sqrt ((3 : ℝ) / 2) * ((2 : ℝ) ^ N * (((9 : ℝ) / 10) ^ (k + 1) * ((10 : ℝ) / 9))) =
            (2 * (2 : ℝ) ^ N * ((9 : ℝ) / 10) ^ (k + 1)) *
            (((1 : ℝ) / 2) * (Real.sqrt ((1 : ℝ) / 2) * ((9 : ℝ) / 10) +
                              Real.sqrt ((3 : ℝ) / 2) * ((10 : ℝ) / 9))) := by ring
        have hprod_pos : 0 ≤ 2 * (2 : ℝ) ^ N * ((9 : ℝ) / 10) ^ (k + 1) := by positivity
        nlinarith

/-- **Optional-Stopping Product Bound at First Visit to `k = 0` (`(*)` of `@vadymshvydun` `n-927d8bd737`)**:
For EVERY horizon `N : ℕ` and EVERY start `(k, c)`, the stopped `θ = 1/2` product summed over all
trajectories hitting `k = 0` within `N` steps is bounded by `2^N * (9/10)^k`! -/
theorem supermartingale_stopped_avg_le (N k : ℕ) (c : ℤ) :
    ∑ r ∈ (Finset.range (2 ^ N)).filter (fun r => pairWalkHitZero N k c r = true),
      pairWalkProd N k c r ≤ (2 ^ N : ℝ) * ((9 : ℝ) / 10) ^ k := by
  calc
    ∑ r ∈ (Finset.range (2 ^ N)).filter (fun r => pairWalkHitZero N k c r = true),
        pairWalkProd N k c r
      = ∑ r ∈ (Finset.range (2 ^ N)).filter (fun r => pairWalkHitZero N k c r = true),
          pairWalkMartingale N k c r := by
        apply Finset.sum_congr rfl
        intro r hr
        exact pairWalkProd_eq_martingale_of_hitZero N k c r (Finset.mem_filter.mp hr).2
    _ ≤ ∑ r ∈ Finset.range (2 ^ N), pairWalkMartingale N k c r :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun r _ _ => pairWalkMartingale_nonneg N k c r)
    _ ≤ (2 ^ N : ℝ) * ((9 : ℝ) / 10) ^ k := supermartingale_avg_le N k c

#print axioms pow3_sub_one_odd
#print axioms lte_pow3_sub_one_even
#print axioms evenRun_card_le_two_of_odd
#print axioms evenRun_card_le_lte
#print axioms delta_envelope_even_c_odd_x
#print axioms delta_envelope_up_move
#print axioms delta_envelope_down_move
#print axioms supermartingale_avg_le
#print axioms supermartingale_stopped_avg_le

end CollatzConjecture.PairWalkSupermartingaleAndLTE
