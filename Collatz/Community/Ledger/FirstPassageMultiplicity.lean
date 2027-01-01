import Collatz.Community.Ledger.OffCoherentDecay

/-!
# First passage at bounded time is flat in ℓ^∞: pinning, multiplicity, transfer (flat2 §§1–2)

`Tm x = x/2` (`x` even), `(3x+1)/2` (`x` odd) on `ℕ` (`T_int`: it agrees with the landed
`Td 1` on `ℕ ⊂ ℤ`). `oc t x` = number of odd iterates among `x, Tm x, …, Tm^{t-1} x`.

* `pinning` (flat2 Lemma 1): if `2Y ≤ T^i x` for all `i < t`, `a = T^t x`, `j = oc t x`, then
  `3^j·x ≤ 2^t·a` and `2^t·a·(6Y)^j ≤ 3^j·x·(6Y+1)^j`; `pinning_real`: the same as
  `3^j x ≤ 2^t a ≤ 3^j x (1 + 1/(6Y))^j` over `ℝ`.
* `type_count` (flat2 Lemma 2, constant `2/3` in place of `.394`): for `j ≤ Y`, the starts
  `x ∈ [X, 2X)` with orbit `≥ 2Y` before `t`, `T^t x = a`, `oc t x = j` number `c` with
  `3Y·c ≤ 3Y + 2jX`.
* `multiplicity` (flat2 Prop 3, critic-376 safe statement (a)): for `1 ≤ Y`, `T ≤ Y`, `2Y ≤ X`
  and any `a`, `#{x ∈ [X,2X) : first passage below 2Y at time ≤ T, landing on a}` `=: μ` has
  `3Y·μ ≤ 6Y(T+1) + 2T(T+1)X` and `Y·μ ≤ (T+1)²·X` (`multiplicity_real`: `μ ≤ (T+1)²X/Y`).
* `transfer` (flat2 Theorem 5, critic-376 (b)): `Y·N_M(X) ≤ Y·E_T(X,Y) + (T+1)²·X·N_M(Y)`,
  `N_M(Z) = #{x ∈ [Z,2Z) : ∀ n, M ≤ T^n x}`, `E_T(X,Y) = #{x ∈ [X,2X) : ∀ i ≤ T, 2Y ≤ T^i x}`;
  `transfer_real`: `N_M(X) ≤ E_T(X,Y) + (T+1)²(X/Y)·N_M(Y)`.
-/

namespace CollatzConjecture.Ledger.FirstPassageMultiplicity

open Finset

/-- `Tm x = x/2` for even `x`, `(3x+1)/2` for odd `x`. -/
def Tm (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- Number of odd iterates among `x, Tm x, …, Tm^{t-1} x`. -/
def oc (t x : ℕ) : ℕ := ((range t).filter (fun i => Tm^[i] x % 2 = 1)).card

/-- Bridge to the landed `Td 1` on integers. -/
lemma T_int (x : ℕ) : ((Tm x : ℕ) : ℤ) = CollatzConjecture.Ledger.OffCoherentDecay.Td 1 x := by
  unfold Tm CollatzConjecture.Ledger.OffCoherentDecay.Td
  split_ifs with h1 h2 h2 <;> omega

lemma two_mul_T_even {x : ℕ} (h : x % 2 = 0) : 2 * Tm x = x := by
  unfold Tm; simp only [h, ite_true]; omega

lemma two_mul_T_odd {x : ℕ} (h : x % 2 = 1) : 2 * Tm x = 3 * x + 1 := by
  unfold Tm; simp only [show ¬ x % 2 = 0 by omega, ite_false]; omega

lemma le_two_mul_T (x : ℕ) : x ≤ 2 * Tm x := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [two_mul_T_even h]
  · rw [two_mul_T_odd h]; omega

lemma oc_succ (t x : ℕ) : oc (t + 1) x = oc t (Tm x) + (if x % 2 = 1 then 1 else 0) := by
  unfold oc
  rw [card_filter, card_filter, sum_range_succ']
  simp only [Function.iterate_succ_apply, Function.iterate_zero, id]
  rfl

lemma oc_le (t x : ℕ) : oc t x ≤ t := by
  unfold oc
  calc _ ≤ (range t).card := card_filter_le _ _
    _ = t := card_range t

/-! ## Lemma 1: pinning -/

/-- **Pinning** (flat2 Lemma 1), cleared denominators. -/
theorem pinning (Y : ℕ) : ∀ (t x : ℕ), (∀ i < t, 2 * Y ≤ Tm^[i] x) →
    3 ^ oc t x * x ≤ 2 ^ t * Tm^[t] x ∧
    2 ^ t * Tm^[t] x * (6 * Y) ^ oc t x ≤ 3 ^ oc t x * x * (6 * Y + 1) ^ oc t x := by
  intro t
  induction t with
  | zero => intro x _; simp [oc]
  | succ t ih =>
    intro x hx
    have hx' : ∀ i < t, 2 * Y ≤ Tm^[i] (Tm x) := by
      intro i hi
      have := hx (i + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this
    obtain ⟨h1, h2⟩ := ih (Tm x) hx'
    have hx0 : 2 * Y ≤ x := by simpa using hx 0 (by omega)
    rw [oc_succ, Function.iterate_succ_apply]
    set j := oc t (Tm x)
    set a := Tm^[t] (Tm x)
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · have e := two_mul_T_even h
      simp only [h, zero_ne_one, ite_false, add_zero]
      constructor
      · calc 3 ^ j * x = 3 ^ j * (2 * Tm x) := by rw [e]
          _ = 2 * (3 ^ j * Tm x) := by ring
          _ ≤ 2 * (2 ^ t * a) := Nat.mul_le_mul_left 2 h1
          _ = 2 ^ (t + 1) * a := by ring
      · calc 2 ^ (t + 1) * a * (6 * Y) ^ j = 2 * (2 ^ t * a * (6 * Y) ^ j) := by ring
          _ ≤ 2 * (3 ^ j * Tm x * (6 * Y + 1) ^ j) := Nat.mul_le_mul_left 2 h2
          _ = 3 ^ j * (2 * Tm x) * (6 * Y + 1) ^ j := by ring
          _ = 3 ^ j * x * (6 * Y + 1) ^ j := by rw [e]
    · have e := two_mul_T_odd h
      simp only [h, ite_true]
      have hstep : (3 * x + 1) * (6 * Y) ≤ 3 * x * (6 * Y + 1) := by nlinarith
      constructor
      · calc 3 ^ (j + 1) * x = 3 ^ j * (3 * x) := by ring
          _ ≤ 3 ^ j * (2 * Tm x) := Nat.mul_le_mul_left _ (by omega)
          _ = 2 * (3 ^ j * Tm x) := by ring
          _ ≤ 2 * (2 ^ t * a) := Nat.mul_le_mul_left 2 h1
          _ = 2 ^ (t + 1) * a := by ring
      · calc 2 ^ (t + 1) * a * (6 * Y) ^ (j + 1)
            = 2 * (2 ^ t * a * (6 * Y) ^ j) * (6 * Y) := by ring
          _ ≤ 2 * (3 ^ j * Tm x * (6 * Y + 1) ^ j) * (6 * Y) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h2)
          _ = 3 ^ j * (6 * Y + 1) ^ j * ((2 * Tm x) * (6 * Y)) := by ring
          _ = 3 ^ j * (6 * Y + 1) ^ j * ((3 * x + 1) * (6 * Y)) := by rw [e]
          _ ≤ 3 ^ j * (6 * Y + 1) ^ j * (3 * x * (6 * Y + 1)) := Nat.mul_le_mul_left _ hstep
          _ = 3 ^ (j + 1) * x * (6 * Y + 1) ^ (j + 1) := by ring

/-- **Pinning** over `ℝ`: `3^j x ≤ 2^t a ≤ 3^j x (1 + 1/(6Y))^j`. -/
theorem pinning_real {Y t x : ℕ} (hY : 1 ≤ Y) (hx : ∀ i < t, 2 * Y ≤ Tm^[i] x) :
    (3 : ℝ) ^ oc t x * x ≤ 2 ^ t * (Tm^[t] x : ℕ) ∧
    (2 : ℝ) ^ t * (Tm^[t] x : ℕ) ≤ 3 ^ oc t x * x * (1 + 1 / (6 * Y)) ^ oc t x := by
  obtain ⟨h1, h2⟩ := pinning Y t x hx
  have h1' : ((3 ^ oc t x * x : ℕ) : ℝ) ≤ ((2 ^ t * Tm^[t] x : ℕ) : ℝ) := by exact_mod_cast h1
  have h2' : ((2 ^ t * Tm^[t] x * (6 * Y) ^ oc t x : ℕ) : ℝ) ≤
      ((3 ^ oc t x * x * (6 * Y + 1) ^ oc t x : ℕ) : ℝ) := by exact_mod_cast h2
  push_cast at h1' h2'
  refine ⟨h1', ?_⟩
  have hD : (0 : ℝ) < 6 * Y := by have : (1 : ℝ) ≤ Y := by exact_mod_cast hY
                                  linarith
  have hDj : (0 : ℝ) < (6 * Y) ^ oc t x := pow_pos hD _
  have e : (1 + 1 / (6 * (Y : ℝ))) ^ oc t x = (6 * Y + 1) ^ oc t x / (6 * Y) ^ oc t x := by
    rw [← div_pow]; congr 1; field_simp
  rw [e, ← mul_div_assoc, le_div_iff₀ hDj]
  exact h2'

/-! ## Lemma 2: one type -/

/-- `(D+1)^j·(D − j) ≤ D^{j+1}` over `ℤ`, `D ≥ 0`. -/
lemma pow_succ_sub_le (D : ℤ) (hD : 0 ≤ D) : ∀ j : ℕ,
    (D + 1) ^ j * (D - j) ≤ D ^ (j + 1) := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have hp : 0 ≤ (D + 1) ^ j := pow_nonneg (by linarith) j
    have e : (D + 1) ^ (j + 1) * (D - ((j + 1 : ℕ) : ℤ)) =
        (D + 1) ^ j * (D * (D - j)) - (D + 1) ^ j * (j + 1) := by push_cast; ring
    rw [e]
    have h3 : 0 ≤ (D + 1) ^ j * ((j : ℤ) + 1) := mul_nonneg hp (by positivity)
    calc (D + 1) ^ j * (D * (D - j)) - (D + 1) ^ j * (j + 1)
        ≤ D * ((D + 1) ^ j * (D - j)) := by nlinarith
      _ ≤ D * D ^ (j + 1) := mul_le_mul_of_nonneg_left ih hD
      _ = D ^ (j + 1 + 1) := by ring

/-- `(1 + 1/(6Y))^j ≤ 2` for `j ≤ Y`, cleared: `(6Y+1)^j ≤ 2·(6Y)^j`. -/
lemma pow_le_two_mul {Y j : ℕ} (hY : 1 ≤ Y) (hj : j ≤ Y) :
    (6 * Y + 1) ^ j ≤ 2 * (6 * Y) ^ j := by
  have h := pow_succ_sub_le (6 * Y : ℤ) (by positivity) j
  have hjz : (j : ℤ) ≤ Y := by exact_mod_cast hj
  have hYz : (1 : ℤ) ≤ Y := by exact_mod_cast hY
  have hp : (0 : ℤ) ≤ (6 * Y + 1) ^ j := by positivity
  have key : (6 * (Y : ℤ)) * (6 * Y + 1) ^ j ≤ (6 * Y) * (2 * (6 * Y) ^ j) := by
    have : (6 * (Y : ℤ)) * (6 * Y + 1) ^ j ≤ 2 * ((6 * Y + 1) ^ j * (6 * Y - j)) := by
      nlinarith
    have e : (2 : ℤ) * (6 * Y) ^ (j + 1) = (6 * Y) * (2 * (6 * Y) ^ j) := by ring
    linarith
  have : (6 * Y + 1 : ℤ) ^ j ≤ 2 * (6 * Y) ^ j :=
    le_of_mul_le_mul_left key (by positivity)
  exact_mod_cast this

/-- `(D+1)·(D+1)^j ≤ (D+1)·D^j + j·(D+1)^j`. -/
lemma succ_pow_le (D : ℕ) : ∀ j : ℕ, (D + 1) * (D + 1) ^ j ≤ (D + 1) * D ^ j + j * (D + 1) ^ j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have hDj : D ^ j ≤ (D + 1) ^ j := Nat.pow_le_pow_left (by omega) j
    calc (D + 1) * (D + 1) ^ (j + 1) = (D + 1) * ((D + 1) * (D + 1) ^ j) := by ring
      _ ≤ (D + 1) * ((D + 1) * D ^ j + j * (D + 1) ^ j) := Nat.mul_le_mul_left _ ih
      _ = (D + 1) * D ^ (j + 1) + (D + 1) * D ^ j + j * (D + 1) ^ (j + 1) := by ring
      _ ≤ (D + 1) * D ^ (j + 1) + (D + 1) * (D + 1) ^ j + j * (D + 1) ^ (j + 1) := by
          gcongr
      _ = (D + 1) * D ^ (j + 1) + (j + 1) * (D + 1) ^ (j + 1) := by ring

/-- Starts in `[X, 2X)` whose orbit stays `≥ 2Y` before time `t`, with `T^t x = a` and
`j` odd steps among the first `t`. -/
def typeSet (X Y a t j : ℕ) : Finset ℕ :=
  (Ico X (2 * X)).filter (fun x => (∀ i < t, 2 * Y ≤ Tm^[i] x) ∧ Tm^[t] x = a ∧ oc t x = j)

/-- Two elements of one type are close: `6Y·(x₂ − x₁) ≤ 4jX` (as `6Y·x₂ ≤ 6Y·x₁ + 4jX`). -/
lemma type_spread {X Y a t j : ℕ} (hY : 1 ≤ Y) (hj : j ≤ Y) {x₁ x₂ : ℕ}
    (h₁ : x₁ ∈ typeSet X Y a t j) (h₂ : x₂ ∈ typeSet X Y a t j) :
    6 * Y * x₂ ≤ 6 * Y * x₁ + 4 * j * X := by
  simp only [typeSet, mem_filter, mem_Ico] at h₁ h₂
  obtain ⟨⟨-, -⟩, hp₁, ha₁, hj₁⟩ := h₁
  obtain ⟨⟨-, hx₂⟩, hp₂, ha₂, hj₂⟩ := h₂
  obtain ⟨-, u₁⟩ := pinning Y t x₁ hp₁
  obtain ⟨l₂, u₂⟩ := pinning Y t x₂ hp₂
  rw [ha₁, hj₁] at u₁
  rw [ha₂, hj₂] at l₂ u₂
  set D := 6 * Y
  set N := 2 ^ t * a
  set K := (D + 1) ^ j
  set P := D ^ j
  set A := 3 ^ j
  have hP : 0 < P := by positivity
  have hA : 0 < A := by positivity
  have hK2 : K ≤ 2 * P := pow_le_two_mul hY hj
  -- `N ≤ 2·A·x₂`
  have h3 : N ≤ 2 * A * x₂ := by
    have : N * P ≤ (2 * A * x₂) * P := by
      calc N * P ≤ A * x₂ * K := u₂
        _ ≤ A * x₂ * (2 * P) := Nat.mul_le_mul_left _ hK2
        _ = (2 * A * x₂) * P := by ring
    exact Nat.le_of_mul_le_mul_right this hP
  have h5 := succ_pow_le D j
  -- `A·K·((D+1)·x₂) ≤ A·K·((D+1)·x₁ + 2j·x₂)`
  have key : A * K * ((D + 1) * x₂) ≤ A * K * ((D + 1) * x₁ + 2 * j * x₂) := by
    have e1 : (D + 1) * K * (A * x₂) ≤ (D + 1) * K * N := Nat.mul_le_mul_left _ l₂
    have e2 : N * ((D + 1) * K) ≤ N * ((D + 1) * P + j * K) := Nat.mul_le_mul_left _ h5
    have e3 : (D + 1) * (N * P) ≤ (D + 1) * (A * x₁ * K) := Nat.mul_le_mul_left _ u₁
    have e4 : j * K * N ≤ j * K * (2 * A * x₂) := Nat.mul_le_mul_left _ h3
    calc A * K * ((D + 1) * x₂) = (D + 1) * K * (A * x₂) := by ring
      _ ≤ (D + 1) * K * N := e1
      _ = N * ((D + 1) * K) := by ring
      _ ≤ N * ((D + 1) * P + j * K) := e2
      _ = (D + 1) * (N * P) + j * K * N := by ring
      _ ≤ (D + 1) * (A * x₁ * K) + j * K * (2 * A * x₂) := Nat.add_le_add e3 e4
      _ = A * K * ((D + 1) * x₁ + 2 * j * x₂) := by ring
  have hAK : 0 < A * K := by positivity
  have k2 := Nat.le_of_mul_le_mul_left key hAK
  -- `(D+1)x₂ ≤ (D+1)x₁ + 2j x₂`, so `D x₂ ≤ D x₁ + 2j x₂ - (x₂ - x₁)`; use `x₂ < 2X`.
  rcases le_or_gt x₂ x₁ with hle | hlt
  · have : D * x₂ ≤ D * x₁ := Nat.mul_le_mul_left _ hle
    omega
  · have : 2 * j * x₂ ≤ 4 * j * X := by
      have := Nat.mul_le_mul_left (2 * j) hx₂.le
      linarith
    nlinarith

/-- `#S ≤ max − min + 1` for a nonempty finset of naturals, as a two-sided closeness bound. -/
lemma card_le_of_spread (S : Finset ℕ) (c B : ℕ) (_hc : 0 < c)
    (h : ∀ x₁ ∈ S, ∀ x₂ ∈ S, c * x₂ ≤ c * x₁ + B) : c * S.card ≤ c + B := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  · set m := S.min' hS
    set M := S.max' hS
    have hsub : S ⊆ Icc m M := fun x hx => mem_Icc.2 ⟨S.min'_le x hx, S.le_max' x hx⟩
    have hcard : S.card ≤ M + 1 - m := by
      calc S.card ≤ (Icc m M).card := card_le_card hsub
        _ = M + 1 - m := Nat.card_Icc m M
    have hmM : m ≤ M := S.min'_le_max' hS
    have := h m (S.min'_mem hS) M (S.max'_mem hS)
    have hc' : c * S.card ≤ c * (M + 1 - m) := Nat.mul_le_mul_left _ hcard
    have e : c * (M + 1 - m) + c * m = c * M + c := by
      rw [← mul_add, Nat.sub_add_cancel (by omega), mul_add, mul_one]
    linarith

/-- **One type** (flat2 Lemma 2, constant `2/3`): `3Y·#typeSet ≤ 3Y + 2jX` for `j ≤ Y`. -/
theorem type_count {X Y a t j : ℕ} (hY : 1 ≤ Y) (hj : j ≤ Y) :
    3 * Y * (typeSet X Y a t j).card ≤ 3 * Y + 2 * j * X := by
  have h := card_le_of_spread (typeSet X Y a t j) (6 * Y) (4 * j * X) (by omega)
    (fun x₁ h₁ x₂ h₂ => type_spread hY hj h₁ h₂)
  linarith

/-- A type is nonempty only for `X·3^j ≤ 2^t a < 4X·3^j`. -/
lemma type_window {X Y a t j : ℕ} (hY : 1 ≤ Y) (hj : j ≤ Y)
    (hne : (typeSet X Y a t j).Nonempty) : X * 3 ^ j ≤ 2 ^ t * a ∧ 2 ^ t * a < 4 * X * 3 ^ j := by
  obtain ⟨x, hx⟩ := hne
  simp only [typeSet, mem_filter, mem_Ico] at hx
  obtain ⟨⟨hX1, hX2⟩, hp, ha, hjx⟩ := hx
  obtain ⟨l, u⟩ := pinning Y t x hp
  rw [ha, hjx] at l u
  have hK2 := pow_le_two_mul hY hj
  have hP : 0 < (6 * Y) ^ j := by positivity
  constructor
  · calc X * 3 ^ j ≤ x * 3 ^ j := Nat.mul_le_mul_right _ hX1
      _ = 3 ^ j * x := by ring
      _ ≤ _ := l
  · have : 2 ^ t * a * (6 * Y) ^ j ≤ (2 * 3 ^ j * x) * (6 * Y) ^ j := by
      calc _ ≤ 3 ^ j * x * (6 * Y + 1) ^ j := u
        _ ≤ 3 ^ j * x * (2 * (6 * Y) ^ j) := Nat.mul_le_mul_left _ hK2
        _ = _ := by ring
    have h' := Nat.le_of_mul_le_mul_right this hP
    have h3 : 0 < 3 ^ j := by positivity
    nlinarith

/-- The window `{t ≤ T : X·3^j ≤ 2^t a < 4X·3^j}` has at most two elements. -/
lemma window_card (X a j T : ℕ) :
    ((range (T + 1)).filter (fun t => X * 3 ^ j ≤ 2 ^ t * a ∧ 2 ^ t * a < 4 * X * 3 ^ j)).card ≤ 2 := by
  set V := (range (T + 1)).filter (fun t => X * 3 ^ j ≤ 2 ^ t * a ∧ 2 ^ t * a < 4 * X * 3 ^ j)
  rcases V.eq_empty_or_nonempty with hV | hV
  · simp [hV]
  · obtain ⟨t₀, ht₀, hmin⟩ : ∃ t₀ ∈ V, ∀ t ∈ V, t₀ ≤ t :=
      ⟨V.min' hV, V.min'_mem hV, fun t ht => V.min'_le t ht⟩
    have hsub : V ⊆ {t₀, t₀ + 1} := by
      intro t ht
      have hle : t₀ ≤ t := hmin t ht
      simp only [mem_insert, mem_singleton]
      by_contra hne
      have h2 : t₀ + 2 ≤ t := by omega
      have hA := (mem_filter.1 ht₀).2.1
      have hB := (mem_filter.1 ht).2.2
      have e4 : 4 * X * 3 ^ j = 4 * (X * 3 ^ j) := by ring
      have hp : 2 ^ (t₀ + 2) ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) h2
      have : 4 * (2 ^ t₀ * a) ≤ 2 ^ t * a := by
        calc 4 * (2 ^ t₀ * a) = 2 ^ (t₀ + 2) * a := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ hp
      omega
    calc V.card ≤ ({t₀, t₀ + 1} : Finset ℕ).card := card_le_card hsub
      _ ≤ 2 := card_insert_le _ _

/-! ## Prop 3: multiplicity at bounded passage time -/

open Classical in
/-- Starts in `[X, 2X)` whose first passage below `2Y` happens at a time `t ≤ T` and lands on `a`. -/
noncomputable def passSet (X Y T a : ℕ) : Finset ℕ :=
  (Ico X (2 * X)).filter (fun x => ∃ t ∈ range (T + 1),
    (∀ i < t, 2 * Y ≤ Tm^[i] x) ∧ Tm^[t] x < 2 * Y ∧ Tm^[t] x = a)

/-- **Multiplicity** (flat2 Prop 3), sharp form: `3Y·μ ≤ 6Y(T+1) + 2T(T+1)X`. -/
theorem multiplicity_sharp {X Y T a : ℕ} (hY : 1 ≤ Y) (hTY : T ≤ Y) :
    3 * Y * (passSet X Y T a).card ≤ 6 * Y * (T + 1) + 2 * T * (T + 1) * X := by
  set W : ℕ → Finset ℕ := fun j =>
    (range (T + 1)).filter (fun t => X * 3 ^ j ≤ 2 ^ t * a ∧ 2 ^ t * a < 4 * X * 3 ^ j)
  have hsub : passSet X Y T a ⊆
      (range (T + 1)).biUnion (fun j => (W j).biUnion (fun t => typeSet X Y a t j)) := by
    intro x hx
    simp only [passSet, mem_filter, mem_range] at hx
    obtain ⟨hxI, t, ht, hp, -, ha⟩ := hx
    have hjT : oc t x ≤ T := le_trans (oc_le t x) (by omega)
    have hmem : x ∈ typeSet X Y a t (oc t x) := mem_filter.2 ⟨hxI, hp, ha, rfl⟩
    have hwin := type_window hY (le_trans hjT hTY) ⟨x, hmem⟩
    simp only [mem_biUnion, mem_range]
    refine ⟨oc t x, by omega, t, ?_, hmem⟩
    simp only [W, mem_filter, mem_range]
    exact ⟨ht, hwin⟩
  have hc := card_le_card hsub
  have h1 : 3 * Y * ((range (T + 1)).biUnion
      (fun j => (W j).biUnion (fun t => typeSet X Y a t j))).card ≤
      ∑ j ∈ range (T + 1), 2 * (3 * Y + 2 * j * X) := by
    calc _ ≤ 3 * Y * ∑ j ∈ range (T + 1), ((W j).biUnion (fun t => typeSet X Y a t j)).card :=
          Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ j ∈ range (T + 1), 3 * Y * ((W j).biUnion (fun t => typeSet X Y a t j)).card := by
          rw [mul_sum]
      _ ≤ ∑ j ∈ range (T + 1), 2 * (3 * Y + 2 * j * X) := by
          apply sum_le_sum
          intro j hj
          have hjY : j ≤ Y := by simp only [mem_range] at hj; omega
          calc 3 * Y * ((W j).biUnion (fun t => typeSet X Y a t j)).card
              ≤ 3 * Y * ∑ t ∈ W j, (typeSet X Y a t j).card :=
                Nat.mul_le_mul_left _ card_biUnion_le
            _ = ∑ t ∈ W j, 3 * Y * (typeSet X Y a t j).card := by rw [mul_sum]
            _ ≤ ∑ t ∈ W j, (3 * Y + 2 * j * X) := sum_le_sum (fun t _ => type_count hY hjY)
            _ = (W j).card * (3 * Y + 2 * j * X) := by rw [sum_const, smul_eq_mul]
            _ ≤ 2 * (3 * Y + 2 * j * X) := Nat.mul_le_mul_right _ (window_card X a j T)
  have h2 : ∀ n : ℕ, ∑ j ∈ range (n + 1), 2 * (3 * Y + 2 * j * X) =
      6 * Y * (n + 1) + 2 * n * (n + 1) * X := by
    intro n
    induction n with
    | zero => simp; ring
    | succ n ih => rw [sum_range_succ, ih]; ring
  calc 3 * Y * (passSet X Y T a).card ≤ 3 * Y * ((range (T + 1)).biUnion
      (fun j => (W j).biUnion (fun t => typeSet X Y a t j))).card := Nat.mul_le_mul_left _ hc
    _ ≤ _ := h1
    _ = _ := h2 T

/-- **Multiplicity** (flat2 Prop 3; critic-376 (a)): `Y·μ ≤ (T+1)²·X` for `1 ≤ Y`, `T ≤ Y`, `2Y ≤ X`. -/
theorem multiplicity {X Y T a : ℕ} (hY : 1 ≤ Y) (hTY : T ≤ Y) (hYX : 2 * Y ≤ X) :
    Y * (passSet X Y T a).card ≤ (T + 1) ^ 2 * X := by
  have h := multiplicity_sharp (X := X) (a := a) hY hTY
  have h' : 6 * Y * (T + 1) ≤ 3 * X * (T + 1) := by nlinarith
  have h'' : 2 * T * (T + 1) * X ≤ 3 * T * (T + 1) * X := by gcongr; norm_num
  have h3 : 3 * (Y * (passSet X Y T a).card) ≤ 3 * ((T + 1) ^ 2 * X) := by
    have e1 : 3 * (Y * (passSet X Y T a).card) = 3 * Y * (passSet X Y T a).card := by ring
    have e2 : 3 * ((T + 1) ^ 2 * X) = 3 * X * (T + 1) + 3 * T * (T + 1) * X := by ring
    rw [e1, e2]; omega
  exact Nat.le_of_mul_le_mul_left h3 (by norm_num)

/-- **Multiplicity**, real form: `μ ≤ (T+1)²·X/Y`. -/
theorem multiplicity_real {X Y T a : ℕ} (hY : 1 ≤ Y) (hTY : T ≤ Y) (hYX : 2 * Y ≤ X) :
    ((passSet X Y T a).card : ℝ) ≤ (T + 1) ^ 2 * X / Y := by
  have h := multiplicity (a := a) hY hTY hYX
  have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
  rw [le_div_iff₀ hY']
  have : ((Y * (passSet X Y T a).card : ℕ) : ℝ) ≤ (((T + 1) ^ 2 * X : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at this
  linarith

/-! ## Transfer -/

open Classical in
/-- `N_M(Z) = #{x ∈ [Z, 2Z) : ∀ n, M ≤ T^n x}`. -/
noncomputable def NM (M Z : ℕ) : ℕ := ((Ico Z (2 * Z)).filter (fun x => ∀ n, M ≤ Tm^[n] x)).card

/-- `E_T(X, Y) = #{x ∈ [X, 2X) : 2Y ≤ T^i x for all i ≤ T}` (survival above `2Y` for `T` steps). -/
def ET (X Y T : ℕ) : ℕ := ((Ico X (2 * X)).filter (fun x => ∀ i ≤ T, 2 * Y ≤ Tm^[i] x)).card

/-- **Transfer** (flat2 Theorem 5; critic-376 (b)), cleared:
`Y·N_M(X) ≤ Y·E_T(X,Y) + (T+1)²·X·N_M(Y)` for `1 ≤ Y`, `T ≤ Y`, `2Y ≤ X` (any `M`). -/
theorem transfer {M X Y T : ℕ} (hY : 1 ≤ Y) (hTY : T ≤ Y) (hYX : 2 * Y ≤ X) :
    Y * NM M X ≤ Y * ET X Y T + (T + 1) ^ 2 * X * NM M Y := by
  classical
  set E := (Ico X (2 * X)).filter (fun x => ∀ i ≤ T, 2 * Y ≤ Tm^[i] x)
  set B := (Ico Y (2 * Y)).filter (fun x => ∀ n, M ≤ Tm^[n] x)
  have hsub : (Ico X (2 * X)).filter (fun x => ∀ n, M ≤ Tm^[n] x) ⊆
      E ∪ B.biUnion (fun a => passSet X Y T a) := by
    intro x hx
    simp only [mem_filter, mem_Ico] at hx
    obtain ⟨⟨hX1, hX2⟩, hM⟩ := hx
    by_cases hE : ∀ i ≤ T, 2 * Y ≤ Tm^[i] x
    · exact mem_union_left _ (by simp only [E, mem_filter, mem_Ico]; exact ⟨⟨hX1, hX2⟩, hE⟩)
    · push Not at hE
      have hex : ∃ i, i ≤ T ∧ Tm^[i] x < 2 * Y := hE
      set t := Nat.find hex
      obtain ⟨htT, htlt⟩ := Nat.find_spec hex
      have hbefore : ∀ i < t, 2 * Y ≤ Tm^[i] x := by
        intro i hi
        by_contra hc
        exact Nat.find_min hex hi ⟨by omega, by omega⟩
      have ht0 : t ≠ 0 := by
        intro h0
        have : Tm^[t] x < 2 * Y := htlt
        rw [h0] at this
        simp at this
        omega
      have hlow : Y ≤ Tm^[t] x := by
        obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero ht0
        have h1 := hbefore s (by omega)
        have h2 := le_two_mul_T (Tm^[s] x)
        rw [hs, Function.iterate_succ_apply']
        omega
      apply mem_union_right
      simp only [mem_biUnion]
      refine ⟨Tm^[t] x, ?_, ?_⟩
      · simp only [B, mem_filter, mem_Ico]
        refine ⟨⟨hlow, htlt⟩, fun n => ?_⟩
        rw [← Function.iterate_add_apply]
        exact hM _
      · simp only [passSet, mem_filter, mem_Ico, mem_range]
        exact ⟨⟨hX1, hX2⟩, t, by omega, hbefore, htlt, rfl⟩
  have hc := card_le_card hsub
  have hcu := card_union_le E (B.biUnion (fun a => passSet X Y T a))
  have hcb := card_biUnion_le (s := B) (t := fun a => passSet X Y T a)
  have hsum : Y * ∑ a ∈ B, (passSet X Y T a).card ≤ (T + 1) ^ 2 * X * B.card := by
    rw [mul_sum]
    calc ∑ a ∈ B, Y * (passSet X Y T a).card ≤ ∑ a ∈ B, (T + 1) ^ 2 * X :=
          sum_le_sum (fun a _ => multiplicity hY hTY hYX)
      _ = (T + 1) ^ 2 * X * B.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hNX : NM M X = ((Ico X (2 * X)).filter (fun x => ∀ n, M ≤ Tm^[n] x)).card := by
    unfold NM; congr 1
  have hNY : NM M Y = B.card := by unfold NM; congr 1
  have hET : ET X Y T = E.card := rfl
  rw [hNX, hNY, hET]
  have := Nat.mul_le_mul_left Y (le_trans hc (le_trans hcu (Nat.add_le_add_left hcb _)))
  rw [mul_add] at this
  omega

/-- **Transfer**, real form: `N_M(X) ≤ E_T(X,Y) + (T+1)²·(X/Y)·N_M(Y)`. -/
theorem transfer_real {M X Y T : ℕ} (hY : 1 ≤ Y) (hTY : T ≤ Y) (hYX : 2 * Y ≤ X) :
    (NM M X : ℝ) ≤ ET X Y T + (T + 1) ^ 2 * ((X : ℝ) / Y) * NM M Y := by
  have h := transfer (M := M) hY hTY hYX
  have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
  have h' : ((Y * NM M X : ℕ) : ℝ) ≤ ((Y * ET X Y T + (T + 1) ^ 2 * X * NM M Y : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at h'
  have e : (T + 1 : ℝ) ^ 2 * ((X : ℝ) / Y) * NM M Y = ((T + 1) ^ 2 * X * NM M Y) / Y := by
    field_simp
  rw [e, ← sub_le_iff_le_add', le_div_iff₀ hY']
  nlinarith

end CollatzConjecture.Ledger.FirstPassageMultiplicity
