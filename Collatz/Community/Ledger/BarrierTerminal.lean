import Mathlib
import Collatz.Community.Ledger.FewEvenStepsTree

/-!
# Barrier ⇒ terminal: a counted few-even-steps bound above `c_N` bounds the high-floor count

Prop 1 of `same-event` (confirmed in critic-354, with its simplification: the strict inequality
comes from `x < 2X`, and the constant `C₀ = 4` suffices).

Notation of `FewEvenSteps` / `FewEvenStepsTree`: `T` is the `3x+1` shortcut map on `ℤ`,
`evenCount T x t` the number of even values among `x₀, …, x_{t−1}`, `cnt T Y t e` the number of
`1 ≤ y ≤ Y` with `evenCount T y t ≤ e`, `θ = log₂ 3`. We put `c_N = 1 − log 2 / log 3 = 1 − 1/θ`.

* `two_pow_mul_iterate_le_barrier` (product bound): if `x_j ≥ M ≥ 1` for `j < t`, then
  `2^t x_t ≤ 3^J x (1 + 1/(3M))^J`, `J = oddCount T x t`. (The inequality form of the exact
  identity `2^t x_t = 3^J x ∏ (1 + 1/(3x_i))`, `TiltedNoDivergence.two_pow_mul_iterate`.)
* **`evenCount_mul_log_three_le`** (barrier-to-terminal inclusion): if `x_j ≥ M ≥ 1` for all
  `j ≤ t`, then `e_t log 3 ≤ t (log 3 − log 2) + log x − log M + t/(3M)`;
  `evenCount_le_barrier`: `e_t ≤ c_N t + log₃(x/M) + t/(3M log 3)`.
* `floorCount X M t = #{x ∈ [X, 2X) : x_j ≥ M for 0 ≤ j ≤ t}`,
  `neverBelowCount X M = #{x ∈ [X, 2X) : x_j ≥ M for all j}`.
* `floorCount_le_cnt` (finite-`t` counting corollary): under the inclusion condition
  `t(log 3 − log 2) + log(2X) − log M + t/(3M) ≤ (e+1) log 3` and `2X − 1 ≤ Y`,
  `floorCount X M t ≤ cnt T Y t e`.
* **`floorCount_le_of_terminal`** (Prop 1): `c_N < c`, `κ = θ(c − c_N) < β′`, `0 ≤ ε`, and
  `cnt T (2^{β′t}) t ⌊ct⌋ ≤ 2^{εt}` for `t ≥ t₁`. Then for all large `X` and every
  `M ≥ 4 X^δ`, `δ = 1 − κ/β′`, at `t = ⌈(log₂ X + 1)/β′⌉`:
  `neverBelowCount X M ≤ floorCount X M t ≤ 2^{ε(1+1/β′)} X^{ε/β′}`.
* `neverBelowCount_le_of_terminal`: at `M = ⌈4X^δ⌉`,
  `neverBelowCount X M ≤ 5 · 2^{ε(1+1/β′)} · (X/M) · X^{−(κ−ε)/β′}` (no `o(1)`).
* `single_ratio_of_CT`: `CT T A′ ε (c − η) c t₁` with `0 ≤ A′`, `c ≤ 1/2`, `0 < η` gives the
  single-ratio hypothesis at `β′ = 1 − A′ H(c)` for `t ≥ max t₁ ⌈1/η⌉`.
-/

namespace CollatzConjecture.Ledger.BarrierTerminal

open Finset Filter CollatzConjecture.Ledger.FewEvenSteps CollatzConjecture.Ledger.FewEvenStepsTree

/-- `c_N = 1 − log 2 / log 3 = 1 − 1/θ`. -/
noncomputable def cN : ℝ := 1 - Real.log 2 / Real.log 3

theorem oddCount_add_evenCount (f : ℤ → ℤ) (x : ℤ) (t : ℕ) :
    oddCount f x t + evenCount f x t = t := by
  induction t with
  | zero => simp [oddCount, evenCount]
  | succ t ih =>
    rw [oddCount_succ, evenCount_succ]
    have := T_mod (f^[t] x)
    split_ifs <;> omega

/-! ## The product bound and the barrier-to-terminal inclusion -/

/-- If `x_j ≥ M ≥ 1` for `j < t`: `2^t x_t ≤ 3^J x (1 + 1/(3M))^J`, `J = oddCount T x t`. -/
theorem two_pow_mul_iterate_le_barrier {x M : ℤ} (hM : 1 ≤ M) :
    ∀ t : ℕ, (∀ j < t, M ≤ T^[j] x) →
      (2 : ℝ) ^ t * (T^[t] x : ℝ) ≤
        3 ^ oddCount T x t * (x : ℝ) * (1 + 1 / (3 * (M : ℝ))) ^ oddCount T x t := by
  intro t
  induction t with
  | zero => intro _; simp [oddCount]
  | succ t ih =>
    intro h
    have ih' := ih (fun j hj => h j (by omega))
    have hy : M ≤ T^[t] x := h t (by omega)
    set y := T^[t] x with hydef
    have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hyr : (M : ℝ) ≤ y := by exact_mod_cast hy
    rw [Function.iterate_succ_apply', ← hydef, oddCount_succ, pow_succ]
    set q : ℝ := 1 + 1 / (3 * (M : ℝ)) with hq
    have hq1 : 1 ≤ q := by
      have : 0 ≤ 1 / (3 * (M : ℝ)) := by positivity
      linarith
    rcases T_mod y with he | ho
    · have h2 : (2 : ℝ) * (T y : ℝ) = y := by exact_mod_cast T_even he
      have hz : (if T^[t] x % 2 = 1 then 1 else 0) = 0 := by rw [← hydef]; split_ifs <;> omega
      rw [hz, add_zero]
      calc (2 : ℝ) ^ t * 2 * (T y : ℝ) = 2 ^ t * (y : ℝ) := by rw [mul_assoc, h2]
        _ ≤ _ := ih'
    · have h2 : (2 : ℝ) * (T y : ℝ) = 3 * y + 1 := by exact_mod_cast T_odd ho
      have hz : (if T^[t] x % 2 = 1 then 1 else 0) = 1 := by rw [← hydef]; split_ifs; omega
      rw [hz]
      have hstep : (3 : ℝ) * y + 1 ≤ 3 * y * q := by
        have : (1 : ℝ) ≤ y / M := by rw [le_div_iff₀ (by linarith)]; linarith
        have e : (3 : ℝ) * y * q = 3 * y + y / M := by
          rw [hq]; field_simp
        rw [e]; linarith
      have h2t : (0 : ℝ) ≤ 2 ^ t := by positivity
      have hP : (0 : ℝ) ≤ 3 ^ oddCount T x t * (x : ℝ) * q ^ oddCount T x t :=
        le_trans (by have : (0 : ℝ) ≤ y := by linarith
                     positivity) ih'
      calc (2 : ℝ) ^ t * 2 * (T y : ℝ) = 2 ^ t * (3 * y + 1) := by rw [mul_assoc, h2]
        _ ≤ 2 ^ t * (3 * y * q) := mul_le_mul_of_nonneg_left hstep h2t
        _ = 3 * q * (2 ^ t * y) := by ring
        _ ≤ 3 * q * (3 ^ oddCount T x t * (x : ℝ) * q ^ oddCount T x t) :=
            mul_le_mul_of_nonneg_left ih' (by positivity)
        _ = 3 ^ (oddCount T x t + 1) * (x : ℝ) * q ^ (oddCount T x t + 1) := by ring

/-- **Barrier-to-terminal inclusion.** If the orbit stays `≥ M ≥ 1` at times `0, …, t`, then
`e_t log 3 ≤ t (log 3 − log 2) + log x − log M + t/(3M)`. -/
theorem evenCount_mul_log_three_le {x M : ℤ} (hM : 1 ≤ M) {t : ℕ}
    (h : ∀ j ≤ t, M ≤ T^[j] x) :
    (evenCount T x t : ℝ) * Real.log 3 ≤
      t * (Real.log 3 - Real.log 2) + Real.log x - Real.log M + t / (3 * M) := by
  have hb := two_pow_mul_iterate_le_barrier hM t (fun j hj => h j hj.le)
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hx0 : M ≤ x := by simpa using h 0 (Nat.zero_le _)
  have hxr : (1 : ℝ) ≤ x := by exact_mod_cast hM.trans hx0
  have hxt : (M : ℝ) ≤ (T^[t] x : ℤ) := by exact_mod_cast h t le_rfl
  set J := oddCount T x t
  set e := evenCount T x t
  have hJe : (J : ℝ) + e = t := by exact_mod_cast oddCount_add_evenCount T x t
  set q : ℝ := 1 + 1 / (3 * (M : ℝ)) with hq
  have hq0 : 0 < 1 / (3 * (M : ℝ)) := by positivity
  have hq1 : 1 < q := by linarith
  -- 2^t M ≤ 3^J x q^J
  have h1 : (2 : ℝ) ^ t * M ≤ 3 ^ J * (x : ℝ) * q ^ J :=
    le_trans (mul_le_mul_of_nonneg_left hxt (by positivity)) hb
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at h2
  have hlq : Real.log q ≤ 1 / (3 * M) := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < q); rw [hq] at this ⊢; linarith
  have hlq0 : 0 ≤ Real.log q := Real.log_nonneg hq1.le
  have hJt : (J : ℝ) ≤ t := by linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
  have h3 : (J : ℝ) * Real.log q ≤ t / (3 * M) := by
    calc (J : ℝ) * Real.log q ≤ t * Real.log q := mul_le_mul_of_nonneg_right hJt hlq0
      _ ≤ t * (1 / (3 * M)) := mul_le_mul_of_nonneg_left hlq (Nat.cast_nonneg _)
      _ = t / (3 * M) := by ring
  have hJ : (J : ℝ) = t - e := by linarith
  rw [hJ] at h2 h3
  nlinarith

/-- **Barrier-to-terminal inclusion, base-3 form:** `e_t ≤ c_N t + log₃(x/M) + t/(3M log 3)`. -/
theorem evenCount_le_barrier {x M : ℤ} (hM : 1 ≤ M) {t : ℕ} (h : ∀ j ≤ t, M ≤ T^[j] x) :
    (evenCount T x t : ℝ) ≤
      cN * t + Real.logb 3 ((x : ℝ) / M) + t / (3 * M * Real.log 3) := by
  have hb := evenCount_mul_log_three_le hM h
  have hMr : (0 : ℝ) < M := by exact_mod_cast (show (0 : ℤ) < M by omega)
  have hx0 : M ≤ x := by simpa using h 0 (Nat.zero_le _)
  have hxr : (0 : ℝ) < x := by exact_mod_cast (show (0 : ℤ) < x by omega)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [Real.logb, Real.log_div hxr.ne' hMr.ne', cN]
  have key : (evenCount T x t : ℝ) =
      (evenCount T x t : ℝ) * Real.log 3 / Real.log 3 := by field_simp
  rw [key, div_le_iff₀ hl3]
  have e : ((1 - Real.log 2 / Real.log 3) * t + (Real.log x - Real.log M) / Real.log 3 +
      t / (3 * M * Real.log 3)) * Real.log 3 =
      t * (Real.log 3 - Real.log 2) + Real.log x - Real.log M + t / (3 * M) := by
    field_simp; ring
  rw [e]; exact hb

/-! ## Counts -/

open Classical in
/-- `#{x ∈ [X, 2X) : x_j ≥ M for 0 ≤ j ≤ t}`. -/
noncomputable def floorCount (X M : ℤ) (t : ℕ) : ℕ :=
  ((Ico X (2 * X)).filter (fun x => ∀ j ≤ t, M ≤ T^[j] x)).card

open Classical in
/-- `N_M(X) = #{x ∈ [X, 2X) : x_j ≥ M for all j}`. -/
noncomputable def neverBelowCount (X M : ℤ) : ℕ :=
  ((Ico X (2 * X)).filter (fun x => ∀ j, M ≤ T^[j] x)).card

theorem neverBelowCount_le_floorCount (X M : ℤ) (t : ℕ) :
    neverBelowCount X M ≤ floorCount X M t := by
  classical
  unfold neverBelowCount floorCount
  apply card_le_card
  intro x hx
  simp only [mem_filter] at hx ⊢
  exact ⟨hx.1, fun j _ => hx.2 j⟩

/-- **Finite-`t` counting corollary.** If `2X − 1 ≤ Y` and
`t(log 3 − log 2) + log(2X) − log M + t/(3M) ≤ (e+1) log 3`, then every `x ∈ [X, 2X)` staying
`≥ M` up to time `t` is a start `≤ Y` with `e_t(x) ≤ e`. -/
theorem floorCount_le_cnt {X M : ℤ} (hM : 1 ≤ M) {t e : ℕ} {Y : ℝ}
    (hY : 2 * (X : ℝ) - 1 ≤ Y)
    (he : t * (Real.log 3 - Real.log 2) + Real.log (2 * X) - Real.log M + t / (3 * M) ≤
      (e + 1) * Real.log 3) :
    floorCount X M t ≤ cnt T Y t e := by
  classical
  unfold floorCount cnt N
  apply card_le_card
  intro x hx
  simp only [mem_filter, mem_Ico, mem_Icc] at hx ⊢
  obtain ⟨⟨hXx, hx2⟩, hfl⟩ := hx
  have hx0 : M ≤ x := by simpa using hfl 0 (Nat.zero_le _)
  have hxr : (0 : ℝ) < x := by exact_mod_cast (show (0 : ℤ) < x by omega)
  have hx2r : (x : ℝ) < 2 * X := by exact_mod_cast hx2
  refine ⟨⟨by omega, ?_⟩, ?_⟩
  · rw [Int.le_floor]
    have : (x : ℝ) ≤ 2 * X - 1 := by
      have : x ≤ 2 * X - 1 := by omega
      exact_mod_cast this
    linarith
  · have hb := evenCount_mul_log_three_le hM hfl
    have hl := Real.log_lt_log hxr hx2r
    have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hlt : (evenCount T x t : ℝ) * Real.log 3 < (e + 1) * Real.log 3 := by linarith
    have : (evenCount T x t : ℝ) < e + 1 := lt_of_mul_lt_mul_right hlt hl3.le
    exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)

/-! ## Prop 1 -/

/-- `θ (c − c_N) log 2 = c log 3 − (log 3 − log 2)`. -/
theorem kappa_mul_log_two (c : ℝ) :
    θ * (c - cN) * Real.log 2 = c * Real.log 3 - (Real.log 3 - Real.log 2) := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [show θ = Real.log 3 / Real.log 2 from rfl, cN]
  field_simp

/-- **Prop 1, explicit-hypothesis form.** Let `κ = θ(c − c_N)`, `0 < κ < β′`, `δ = 1 − κ/β′`,
`X ≥ 1`, `t ≥ (log₂ X + 1)/β′`, `M ≥ 4 X^δ`, `t ≤ 2M`. Then
`floorCount X M t ≤ cnt T (2^{β′t}) t ⌊ct⌋`. -/
theorem floorCount_le_cnt_ratio {c β' : ℝ} (hκ : 0 < θ * (c - cN)) (hκβ : θ * (c - cN) < β')
    {X : ℕ} (hX : 1 ≤ X) {M : ℤ} {t : ℕ}
    (ht : (Real.logb 2 X + 1) / β' ≤ t)
    (hM : 4 * (X : ℝ) ^ (1 - θ * (c - cN) / β') ≤ M) (htM : (t : ℝ) ≤ 2 * M) :
    floorCount X M t ≤ cnt T ((2 : ℝ) ^ (β' * t)) t ⌊c * t⌋₊ := by
  set κ := θ * (c - cN) with hκdef
  set δ := 1 - κ / β' with hδdef
  have hβ : 0 < β' := hκ.trans hκβ
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < X := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hXδ : 0 < (X : ℝ) ^ δ := Real.rpow_pos_of_pos hXpos δ
  have hMr : (0 : ℝ) < M := by linarith
  have hM1 : (1 : ℤ) ≤ M := by
    have : (0 : ℤ) < M := by exact_mod_cast hMr
    omega
  have hlogX : Real.logb 2 X * Real.log 2 = Real.log X := by
    rw [Real.logb]; field_simp
  have hKt : Real.logb 2 X + 1 ≤ β' * t := by
    rw [div_le_iff₀ hβ] at ht; linarith
  apply floorCount_le_cnt hM1
  · -- 2X − 1 ≤ 2^{β′t}
    have h1 : (2 : ℝ) ^ (Real.logb 2 X + 1) = 2 * X := by
      rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hXpos,
        Real.rpow_one]; ring
    have h2 : (2 : ℝ) ^ (Real.logb 2 X + 1) ≤ 2 ^ (β' * t) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hKt
    push_cast
    linarith
  · -- the inclusion condition
    push_cast
    have hfl : c * t < (⌊c * t⌋₊ : ℝ) + 1 := by
      have hc : 0 ≤ c * t := by
        have hθ : 0 < θ := lt_trans zero_lt_one one_lt_θ
        have : 0 < c - cN := by
          by_contra hn; push Not at hn; nlinarith
        have hcN : 0 < cN := by
          rw [cN, sub_pos, div_lt_one hl3]
          exact Real.log_lt_log (by norm_num) (by norm_num)
        have : 0 ≤ c := by linarith
        positivity
      exact Nat.lt_floor_add_one _
    have hκl := kappa_mul_log_two c
    rw [← hκdef] at hκl
    -- log M ≥ log 4 + δ log X
    have hlogM : Real.log 4 + δ * Real.log X ≤ Real.log M := by
      have := Real.log_le_log (by positivity) hM
      rwa [Real.log_mul (by norm_num) hXδ.ne', Real.log_rpow hXpos] at this
    have hl4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    have hl2X : Real.log (2 * X) = Real.log 2 + Real.log X := Real.log_mul (by norm_num) hXpos.ne'
    -- κ t log 2 ≥ (1 − δ)(log X + log 2)
    have hκt : (1 - δ) * (Real.log X + Real.log 2) ≤ κ * t * Real.log 2 := by
      have e1 : (1 - δ) * (Real.log X + Real.log 2) =
          κ / β' * ((Real.logb 2 X + 1) * Real.log 2) := by
        rw [hδdef, add_mul, hlogX]; ring
      rw [e1]
      have : κ / β' * (Real.logb 2 X + 1) ≤ κ * t := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hβ]; nlinarith
      nlinarith
    have htM' : (t : ℝ) / (3 * M) ≤ Real.log 2 := by
      rw [div_le_iff₀ (by positivity)]
      have := Real.log_two_gt_d9
      nlinarith
    have hδ1 : δ < 1 := by
      rw [hδdef]; have : 0 < κ / β' := div_pos hκ hβ; linarith
    have hlogX0 : 0 ≤ Real.log X := Real.log_nonneg hXr
    nlinarith

/-- **Prop 1 (same-event), Lean form.** Let `κ = θ(c − c_N)` with `0 < κ < β′`, `0 ≤ ε`, and
assume the single-ratio counted bound `cnt T (2^{β′t}) t ⌊ct⌋ ≤ 2^{εt}` for all `t ≥ t₁`.
Then for all large `X` and every `M ≥ 4 X^δ`, `δ = 1 − κ/β′`, at `t = ⌈(log₂ X + 1)/β′⌉`:
`N_M(X) ≤ E_t(X, M) ≤ 2^{ε(1+1/β′)} X^{ε/β′}`. -/
theorem floorCount_le_of_terminal {c β' ε : ℝ} (hκ : 0 < θ * (c - cN))
    (hκβ : θ * (c - cN) < β') (hε : 0 ≤ ε) {t₁ : ℕ}
    (hCT : ∀ t : ℕ, t₁ ≤ t → (cnt T ((2 : ℝ) ^ (β' * t)) t ⌊c * t⌋₊ : ℝ) ≤ 2 ^ (ε * t)) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ M : ℤ,
      4 * (X : ℝ) ^ (1 - θ * (c - cN) / β') ≤ M →
      (neverBelowCount X M : ℝ) ≤ floorCount X M ⌈(Real.logb 2 X + 1) / β'⌉₊ ∧
      (floorCount X M ⌈(Real.logb 2 X + 1) / β'⌉₊ : ℝ) ≤
        2 ^ (ε * (1 + 1 / β')) * (X : ℝ) ^ (ε / β') := by
  set κ := θ * (c - cN) with hκdef
  set δ := 1 - κ / β' with hδdef
  have hβ : 0 < β' := hκ.trans hκβ
  have hδ0 : 0 < δ := by
    rw [hδdef, sub_pos, div_lt_one hβ]; exact hκβ
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- eventually (in real x): x ≥ 1, (logb 2 x + 1)/β' + 1 ≤ 8 x^δ, and (logb 2 x + 1)/β' ≥ t₁
  have hev : ∀ᶠ x : ℝ in atTop,
      1 ≤ x ∧ (Real.logb 2 x + 1) / β' + 1 ≤ 8 * x ^ δ ∧ (t₁ : ℝ) ≤ (Real.logb 2 x + 1) / β' := by
    have hlo := (isLittleO_log_rpow_atTop hδ0).bound
      (show (0 : ℝ) < β' * Real.log 2 by positivity)
    have hpow := (tendsto_rpow_atTop hδ0).eventually_ge_atTop
      ((1 / β' + 1) / 4)
    have hlog := Real.tendsto_log_atTop.eventually_ge_atTop ((t₁ * β' - 1) * Real.log 2)
    filter_upwards [hlo, hpow, hlog, eventually_ge_atTop (1 : ℝ)] with x h1 h2 h3 h4
    have hx0 : 0 < x := by linarith
    have hlx : 0 ≤ Real.log x := Real.log_nonneg h4
    have hxd : 0 < x ^ δ := Real.rpow_pos_of_pos hx0 δ
    rw [Real.norm_of_nonneg hlx, Real.norm_of_nonneg hxd.le] at h1
    have hlb : Real.logb 2 x = Real.log x / Real.log 2 := rfl
    refine ⟨h4, ?_, ?_⟩
    · -- logb 2 x ≤ β' x^δ
      have : Real.logb 2 x ≤ β' * x ^ δ := by
        rw [hlb, div_le_iff₀ hl2]; linarith
      have e : (Real.logb 2 x + 1) / β' + 1 = Real.logb 2 x / β' + (1 / β' + 1) := by
        field_simp; ring
      rw [e]
      have : Real.logb 2 x / β' ≤ x ^ δ := by rw [div_le_iff₀ hβ]; linarith
      linarith
    · rw [le_div_iff₀ hβ, hlb]
      have : (t₁ * β' - 1) ≤ Real.log x / Real.log 2 := by rw [le_div_iff₀ hl2]; exact h3
      linarith
  obtain ⟨X₀, hX₀⟩ := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hev |>.exists_forall_of_atTop
  refine ⟨X₀, fun X hX M hM => ?_⟩
  obtain ⟨hX1, hXt, hXt₁⟩ := hX₀ X hX
  set t := ⌈(Real.logb 2 X + 1) / β'⌉₊ with htdef
  refine ⟨by exact_mod_cast neverBelowCount_le_floorCount X M t, ?_⟩
  have hX1' : 1 ≤ X := by exact_mod_cast hX1
  have hXpos : (0 : ℝ) < X := by linarith
  have ht1 : (Real.logb 2 X + 1) / β' ≤ t := Nat.le_ceil _
  have ht2 : (t : ℝ) < (Real.logb 2 X + 1) / β' + 1 := by
    have h0 : 0 ≤ (Real.logb 2 X + 1) / β' := le_trans (Nat.cast_nonneg _) hXt₁
    exact Nat.ceil_lt_add_one h0
  have htM : (t : ℝ) ≤ 2 * M := by
    have : (X : ℝ) ^ δ * 4 ≤ M := by linarith
    nlinarith
  have hc := floorCount_le_cnt_ratio hκ hκβ hX1' ht1 hM htM
  have htt₁ : t₁ ≤ t := by exact_mod_cast hXt₁.trans ht1
  have h1 := hCT t htt₁
  -- 2^{εt} ≤ 2^{ε((log₂X+1)/β' + 1)} = 2^{ε(1+1/β')} X^{ε/β'}
  have h2 : (2 : ℝ) ^ (ε * t) ≤ 2 ^ (ε * ((Real.logb 2 X + 1) / β' + 1)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left ht2.le hε)
  have h3 : (2 : ℝ) ^ (ε * ((Real.logb 2 X + 1) / β' + 1)) =
      2 ^ (ε * (1 + 1 / β')) * (X : ℝ) ^ (ε / β') := by
    have e : ε * ((Real.logb 2 X + 1) / β' + 1) = ε * (1 + 1 / β') + Real.logb 2 X * (ε / β') := by
      field_simp; ring
    rw [e, Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) (Real.logb 2 X),
      Real.rpow_logb (by norm_num) (by norm_num) hXpos]
  calc (floorCount X M t : ℝ) ≤ cnt T ((2 : ℝ) ^ (β' * t)) t ⌊c * t⌋₊ := by exact_mod_cast hc
    _ ≤ _ := h1
    _ ≤ _ := h2
    _ = _ := h3

/-- **Prop 1, `(X/M) X^{−(κ−ε)/β′}` form**, at `M = ⌈4 X^δ⌉`:
`N_M(X) ≤ 5 · 2^{ε(1+1/β′)} · (X/M) · X^{−(κ−ε)/β′}` for all large `X`. -/
theorem neverBelowCount_le_of_terminal {c β' ε : ℝ} (hκ : 0 < θ * (c - cN))
    (hκβ : θ * (c - cN) < β') (hε : 0 ≤ ε) {t₁ : ℕ}
    (hCT : ∀ t : ℕ, t₁ ≤ t → (cnt T ((2 : ℝ) ^ (β' * t)) t ⌊c * t⌋₊ : ℝ) ≤ 2 ^ (ε * t)) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (neverBelowCount X ⌈4 * (X : ℝ) ^ (1 - θ * (c - cN) / β')⌉ : ℝ) ≤
        5 * 2 ^ (ε * (1 + 1 / β')) *
          ((X : ℝ) / ⌈4 * (X : ℝ) ^ (1 - θ * (c - cN) / β')⌉) *
          (X : ℝ) ^ (-(θ * (c - cN) - ε) / β') := by
  obtain ⟨X₀, hX₀⟩ := floorCount_le_of_terminal hκ hκβ hε hCT
  refine ⟨max X₀ 1, fun X hX => ?_⟩
  set κ := θ * (c - cN) with hκdef
  set δ := 1 - κ / β' with hδdef
  have hβ : 0 < β' := hκ.trans hκβ
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (le_max_right _ _).trans hX
  have hXpos : (0 : ℝ) < X := by linarith
  set M : ℤ := ⌈4 * (X : ℝ) ^ δ⌉ with hMdef
  obtain ⟨h1, h2⟩ := hX₀ X ((le_max_left _ _).trans hX) M (Int.le_ceil _)
  have hXδ1 : 1 ≤ (X : ℝ) ^ δ := Real.one_le_rpow hX1 (by
    rw [hδdef, sub_nonneg, div_le_one hβ]; exact hκβ.le)
  have hMle : (M : ℝ) ≤ 5 * (X : ℝ) ^ δ := by
    have := Int.ceil_lt_add_one (4 * (X : ℝ) ^ δ); linarith
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) (Int.le_ceil (4 * (X : ℝ) ^ δ))
  -- X^{ε/β'} = X^δ · X/X · X^{ε/β'} … : X^{ε/β'} = (X / X^δ) · X^{−(κ−ε)/β'}
  have hsplit : (X : ℝ) ^ (ε / β') = X / X ^ δ * (X : ℝ) ^ (-(κ - ε) / β') := by
    rw [div_mul_eq_mul_div, eq_div_iff (Real.rpow_pos_of_pos hXpos δ).ne',
      ← Real.rpow_add hXpos,
      show ε / β' + δ = 1 + (-(κ - ε) / β') by rw [hδdef]; field_simp; ring,
      Real.rpow_add hXpos, Real.rpow_one]
  have hXX : (X : ℝ) / X ^ δ ≤ 5 * (X / M) := by
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hXpos δ)]
    have hXM : (X : ℝ) / M * M = X := by field_simp
    have h0 : 0 ≤ (X : ℝ) / M := by positivity
    calc (X : ℝ) = X / M * M := hXM.symm
      _ ≤ X / M * (5 * X ^ δ) := mul_le_mul_of_nonneg_left hMle h0
      _ = 5 * (X / M) * X ^ δ := by ring
  have hpos : 0 ≤ (2 : ℝ) ^ (ε * (1 + 1 / β')) * (X : ℝ) ^ (-(κ - ε) / β') := by positivity
  calc (neverBelowCount X M : ℝ) ≤ _ := h1
    _ ≤ _ := h2
    _ = 2 ^ (ε * (1 + 1 / β')) * (X : ℝ) ^ (-(κ - ε) / β') * (X / X ^ δ) := by
        rw [hsplit]; ring
    _ ≤ 2 ^ (ε * (1 + 1 / β')) * (X : ℝ) ^ (-(κ - ε) / β') * (5 * (X / M)) :=
        mul_le_mul_of_nonneg_left hXX hpos
    _ = _ := by ring

/-! ## From the ledger's `CT` to the single-ratio hypothesis -/

/-- `CT T A′ ε (c − η) c t₁` with `0 ≤ A′`, `0 < c ≤ 1/2`, `0 < η` gives the single-ratio bound
at `β′ = 1 − A′ H(c)` for every `t ≥ max t₁ ⌈1/η⌉₊, t ≥ 1`. -/
theorem single_ratio_of_CT {A' ε c η : ℝ} (hA' : 0 ≤ A') (hc0 : 0 < c) (hc : c ≤ 1 / 2)
    (hη : 0 < η) {t₁ : ℕ} (hCT : CT T A' ε (c - η) c t₁) :
    ∀ t : ℕ, max (max t₁ ⌈1 / η⌉₊) 1 ≤ t →
      (cnt T ((2 : ℝ) ^ ((1 - A' * Hb c) * t)) t ⌊c * t⌋₊ : ℝ) ≤ 2 ^ (ε * t) := by
  intro t ht
  have ht₁ : t₁ ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have htη : ⌈1 / η⌉₊ ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
  have ht1 : 1 ≤ t := le_trans (le_max_right _ _) ht
  have htr : (0 : ℝ) < t := by exact_mod_cast ht1
  set e := ⌊c * t⌋₊
  have hct : 0 ≤ c * t := by positivity
  have he_le : (e : ℝ) ≤ c * t := Nat.floor_le hct
  have he_gt : c * t - 1 < e := by have := Nat.lt_floor_add_one (c * t); linarith
  have hr_le : (e : ℝ) / t ≤ c := by rw [div_le_iff₀ htr]; exact he_le
  have hr_ge : c - η ≤ (e : ℝ) / t := by
    rw [le_div_iff₀ htr]
    have : 1 / η ≤ t := le_trans (Nat.le_ceil _) (by exact_mod_cast htη)
    have : 1 ≤ η * t := by rw [div_le_iff₀ hη] at this; linarith
    nlinarith
  have h := hCT t e ht₁ hr_ge hr_le
  -- Hb(e/t) ≤ Hb(c), so thr ≥ 2^{(1 − A'Hb c) t}
  have hr0 : 0 ≤ (e : ℝ) / t := by positivity
  have hHb : Hb ((e : ℝ) / t) ≤ Hb c := by
    unfold Hb
    apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
    exact Real.binEntropy_strictMonoOn.monotoneOn ⟨hr0, by linarith⟩ ⟨hc0.le, by linarith⟩ hr_le
  have hthr : (2 : ℝ) ^ ((1 - A' * Hb c) * t) ≤ thr A' t e := by
    unfold thr
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : A' * Hb ((e : ℝ) / t) ≤ A' * Hb c := mul_le_mul_of_nonneg_left hHb hA'
    nlinarith
  have hmono : cnt T ((2 : ℝ) ^ ((1 - A' * Hb c) * t)) t e ≤ cnt T (thr A' t e) t e := by
    unfold cnt
    exact N_mono T (Int.floor_le_floor hthr) t e
  calc (cnt T ((2 : ℝ) ^ ((1 - A' * Hb c) * t)) t e : ℝ) ≤ cnt T (thr A' t e) t e := by
        exact_mod_cast hmono
    _ ≤ _ := h

/-- **Prop 1 from the ledger's `CT`.** `CT T A′ ε (c − η) c t₁`, `0 ≤ A′`, `c ≤ 1/2`, `0 < η`,
`0 < κ = θ(c − c_N) < β′ = 1 − A′H(c)`, `0 ≤ ε` ⇒ for all large `X`, at `M = ⌈4X^δ⌉`,
`δ = 1 − κ/β′`: `N_M(X) ≤ 5 · 2^{ε(1+1/β′)} · (X/M) · X^{−(κ−ε)/β′}`. -/
theorem neverBelowCount_le_of_CT {A' ε c η : ℝ} (hA' : 0 ≤ A') (hc : c ≤ 1 / 2) (hη : 0 < η)
    (hκ : 0 < θ * (c - cN)) (hκβ : θ * (c - cN) < 1 - A' * Hb c) (hε : 0 ≤ ε) {t₁ : ℕ}
    (hCT : CT T A' ε (c - η) c t₁) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (neverBelowCount X ⌈4 * (X : ℝ) ^ (1 - θ * (c - cN) / (1 - A' * Hb c))⌉ : ℝ) ≤
        5 * 2 ^ (ε * (1 + 1 / (1 - A' * Hb c))) *
          ((X : ℝ) / ⌈4 * (X : ℝ) ^ (1 - θ * (c - cN) / (1 - A' * Hb c))⌉) *
          (X : ℝ) ^ (-(θ * (c - cN) - ε) / (1 - A' * Hb c)) := by
  have hc0 : 0 < c := by
    have hθ : 0 < θ := lt_trans zero_lt_one one_lt_θ
    have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hcN : 0 < cN := by
      rw [cN, sub_pos, div_lt_one hl3]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    have : 0 < c - cN := by
      by_contra hn; push Not at hn; nlinarith
    linarith
  exact neverBelowCount_le_of_terminal hκ hκβ hε (single_ratio_of_CT hA' hc0 hc hη hCT)

end CollatzConjecture.Ledger.BarrierTerminal
