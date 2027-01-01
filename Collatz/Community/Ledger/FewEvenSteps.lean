import Mathlib

/-!
# Few even steps: the exact identity, the run bound, and the positive elimination step

Elementary parts of Theorem E (break-T3b, confirmed in critic-337).

* `T` is the shortcut map `x ↦ x/2` (even) or `(3x+1)/2` (odd) on `ℤ`; `Tm` is the `3x−1` mirror.
* `oddCount f x t` and `evenCount f x t` count odd / even values among `x₀, …, x_{t−1}`.
* `evenSum f x t = ∑_{i<t, xᵢ even} 2^i · 3^(a_t − a_i)` with `a_i = oddCount f x i`
  (`a_i` is the number of odd steps before the even step at time `i`, i.e. `o_k`).

**(a) `two_pow_mul_iterate_add_one`.** `2^t (x_t + 1) = 3^{a_t} (x₀ + 1) + evenSum T x t`
for every integer `x₀`. This is P1 of break-T3 cleared of denominators
(`x_t + 1 = 3^a 2^{-t}(x₀ + 1 + ∑_k 2^{i_k} 3^{-o_k})`).
Mirror `two_pow_mul_iterate_sub_one`: `2^t (n_t − 1) = 3^{a_t} (n₀ − 1) − evenSum Tm n t`.

**(b) `run_bound`.** If `m : ℕ` has at most `e` even values among its first `t` iterates, then
`t (θ − 1) ≤ θ^{e+1} (log₂(m+1) + 1)` with `θ = log₂ 3` (L2 of break-T3b). The sharper
`run_bound_strong` gives `(t+1)(θ−1) + (log₂(m+1)+1) ≤ θ^{e_t+1}(log₂(m+1)+1)`; the integer
core is `two_pow_le_of_odd_run`: if `x_s, …, x_{t−1}` are all odd then `2^t ≤ 3^s (m+1)`.

**(c) `elim_positive`.** Lemma L5: positive coefficients `b` on `J ∋ i₀`, positive `y`, and a
nonzero relation `∑_J c_j y_j = 0`. Then for `j₁ = argmin_{j ∈ P} b_j/c_j` over the sign class
`P` of `c` avoiding `i₀`, the vector `b' = b − (b_{j₁}/c_{j₁}) c` is `≥ 0` on `J`, vanishes at
`j₁ ≠ i₀`, has `b'_{i₀} ≥ b_{i₀}`, and `∑_J b' y = ∑_J b y`. `elim_positive_card` drops the zeros:
`J' ⊆ J`, `i₀ ∈ J'`, `|J'| < |J|`, `b' > 0` on `J'`. `elim_numerators` is the height step:
for `b = a/D` and integer `c`, `b'_j · (D c_{j₁}) = a_j c_{j₁} − a_{j₁} c_j`.
-/

namespace CollatzConjecture.Ledger.FewEvenSteps

open Finset

/-- The shortcut map on `ℤ`. -/
def T (x : ℤ) : ℤ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- The `3x − 1` shortcut map on `ℤ`. -/
def Tm (x : ℤ) : ℤ := if x % 2 = 0 then x / 2 else (3 * x - 1) / 2

/-- Number of odd values among `x₀, …, x_{t−1}` of the orbit of `x` under `f`. -/
def oddCount (f : ℤ → ℤ) (x : ℤ) (t : ℕ) : ℕ :=
  ((range t).filter (fun i => f^[i] x % 2 = 1)).card

/-- Number of even values among `x₀, …, x_{t−1}` of the orbit of `x` under `f`. -/
def evenCount (f : ℤ → ℤ) (x : ℤ) (t : ℕ) : ℕ :=
  ((range t).filter (fun i => f^[i] x % 2 = 0)).card

/-- `∑_{i<t, xᵢ even} 2^i · 3^(a_t − a_i)`, `a_i = oddCount f x i`. -/
def evenSum (f : ℤ → ℤ) (x : ℤ) (t : ℕ) : ℤ :=
  ∑ i ∈ (range t).filter (fun i => f^[i] x % 2 = 0), 2 ^ i * 3 ^ (oddCount f x t - oddCount f x i)

theorem oddCount_succ (f : ℤ → ℤ) (x : ℤ) (t : ℕ) :
    oddCount f x (t + 1) = oddCount f x t + if f^[t] x % 2 = 1 then 1 else 0 := by
  unfold oddCount
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · simp

theorem evenCount_succ (f : ℤ → ℤ) (x : ℤ) (t : ℕ) :
    evenCount f x (t + 1) = evenCount f x t + if f^[t] x % 2 = 0 then 1 else 0 := by
  unfold evenCount
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · simp

theorem oddCount_mono (f : ℤ → ℤ) (x : ℤ) {i t : ℕ} (h : i ≤ t) :
    oddCount f x i ≤ oddCount f x t := by
  unfold oddCount
  exact card_le_card (filter_subset_filter _ (range_subset_range.mpr h))

theorem evenSum_succ_odd (f : ℤ → ℤ) (x : ℤ) (t : ℕ) (h : f^[t] x % 2 = 1) :
    evenSum f x (t + 1) = 3 * evenSum f x t := by
  unfold evenSum
  rw [range_add_one, filter_insert, ite_eq_right (by omega), oddCount_succ, ite_eq_left h, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hit : i ≤ t := by simp at hi; omega
  have := oddCount_mono f x hit
  rw [show oddCount f x t + 1 - oddCount f x i = (oddCount f x t - oddCount f x i) + 1 by omega,
    pow_succ]
  ring

theorem evenSum_succ_even (f : ℤ → ℤ) (x : ℤ) (t : ℕ) (h : f^[t] x % 2 = 0) :
    evenSum f x (t + 1) = evenSum f x t + 2 ^ t := by
  unfold evenSum
  rw [range_add_one, filter_insert, ite_eq_left h, sum_insert (by simp), oddCount_succ,
    ite_eq_right (by omega), add_zero, Nat.sub_self, pow_zero, mul_one, add_comm]

theorem T_mod (x : ℤ) : x % 2 = 0 ∨ x % 2 = 1 := by omega

theorem T_even {x : ℤ} (h : x % 2 = 0) : 2 * T x = x := by
  unfold T; rw [ite_eq_left h]; omega

theorem T_odd {x : ℤ} (h : x % 2 = 1) : 2 * T x = 3 * x + 1 := by
  unfold T; rw [ite_eq_right (by omega)]; omega

theorem Tm_even {x : ℤ} (h : x % 2 = 0) : 2 * Tm x = x := by
  unfold Tm; rw [ite_eq_left h]; omega

theorem Tm_odd {x : ℤ} (h : x % 2 = 1) : 2 * Tm x = 3 * x - 1 := by
  unfold Tm; rw [ite_eq_right (by omega)]; omega

/-- **(a) The exact identity** (P1 of break-T3, cleared of denominators):
`2^t (x_t + 1) = 3^{a} (x₀ + 1) + ∑_{i<t, xᵢ even} 2^i 3^{a − a_i}`. -/
theorem two_pow_mul_iterate_add_one (x : ℤ) (t : ℕ) :
    2 ^ t * (T^[t] x + 1) = 3 ^ oddCount T x t * (x + 1) + evenSum T x t := by
  induction t with
  | zero => simp [oddCount, evenSum]
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    rcases T_mod (T^[t] x) with h | h
    · rw [evenSum_succ_even T x t h, oddCount_succ, ite_eq_right (by omega), add_zero]
      have := T_even h
      rw [pow_succ]
      linear_combination ih + 2 ^ t * this
    · rw [evenSum_succ_odd T x t h, oddCount_succ, ite_eq_left h]
      have := T_odd h
      rw [pow_succ, pow_succ]
      linear_combination 3 * ih + 2 ^ t * this

/-- **(a′) The `3x − 1` mirror:** `2^t (n_t − 1) = 3^{a} (n₀ − 1) − ∑_{i<t, nᵢ even} 2^i 3^{a − a_i}`. -/
theorem two_pow_mul_iterate_sub_one (x : ℤ) (t : ℕ) :
    2 ^ t * (Tm^[t] x - 1) = 3 ^ oddCount Tm x t * (x - 1) - evenSum Tm x t := by
  induction t with
  | zero => simp [oddCount, evenSum]
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    rcases T_mod (Tm^[t] x) with h | h
    · rw [evenSum_succ_even Tm x t h, oddCount_succ, ite_eq_right (by omega), add_zero]
      have := Tm_even h
      rw [pow_succ]
      linear_combination ih + 2 ^ t * this
    · rw [evenSum_succ_odd Tm x t h, oddCount_succ, ite_eq_left h]
      have := Tm_odd h
      rw [pow_succ, pow_succ]
      linear_combination 3 * ih + 2 ^ t * this

/-! ## (b) The run bound -/

theorem T_nonneg {x : ℤ} (hx : 0 ≤ x) : 0 ≤ T x := by
  unfold T; split_ifs <;> omega

theorem iterate_T_nonneg {x : ℤ} (hx : 0 ≤ x) (s : ℕ) : 0 ≤ T^[s] x := by
  induction s with
  | zero => simpa
  | succ s ih => rw [Function.iterate_succ_apply']; exact T_nonneg ih

/-- Growth: `2^s (x_s + 1) ≤ 3^s (x₀ + 1)` for `x₀ ≥ 0`. -/
theorem two_pow_mul_iterate_le {x : ℤ} (hx : 0 ≤ x) (s : ℕ) :
    2 ^ s * (T^[s] x + 1) ≤ 3 ^ s * (x + 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', pow_succ, pow_succ]
    have h0 := iterate_T_nonneg hx s
    have h1 : 2 * (T (T^[s] x) + 1) ≤ 3 * (T^[s] x + 1) := by
      rcases T_mod (T^[s] x) with h | h
      · have := T_even h; omega
      · have := T_odd h; omega
    have h2 : (0 : ℤ) ≤ 2 ^ s := by positivity
    nlinarith

/-- An odd run of length `ℓ` from `y`: `2^ℓ (y_ℓ + 1) = 3^ℓ (y + 1)`. -/
theorem odd_run_identity (y : ℤ) (ℓ : ℕ) (h : ∀ i < ℓ, T^[i] y % 2 = 1) :
    2 ^ ℓ * (T^[ℓ] y + 1) = 3 ^ ℓ * (y + 1) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [Function.iterate_succ_apply', pow_succ, pow_succ]
    have := T_odd (h ℓ (by omega))
    have ih' := ih (fun i hi => h i (by omega))
    linear_combination 3 * ih' + 2 ^ ℓ * this

/-- An odd run of length `ℓ` from `y ≥ 0` forces `2^ℓ ≤ y + 1`. -/
theorem two_pow_le_of_odd_run {y : ℤ} (hy : 0 ≤ y) (ℓ : ℕ) (h : ∀ i < ℓ, T^[i] y % 2 = 1) :
    2 ^ ℓ ≤ y + 1 := by
  have hid := odd_run_identity y ℓ h
  have hdvd : (2 : ℤ) ^ ℓ ∣ 3 ^ ℓ * (y + 1) := ⟨_, hid.symm⟩
  have hcop : IsCoprime ((2 : ℤ) ^ ℓ) (3 ^ ℓ) :=
    IsCoprime.pow (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num))
  exact Int.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_left hdvd)

/-- **Integer core of the run bound.** If `x_s, …, x_{t−1}` are all odd (`x₀ = m ≥ 0`), then
`2^t ≤ 3^s (m + 1)`. -/
theorem two_pow_le_of_odd_from {m : ℤ} (hm : 0 ≤ m) {s t : ℕ} (hst : s ≤ t)
    (h : ∀ i, s ≤ i → i < t → T^[i] m % 2 = 1) : 2 ^ t ≤ 3 ^ s * (m + 1) := by
  have hrun : ∀ i < t - s, T^[i] (T^[s] m) % 2 = 1 := by
    intro i hi
    rw [← Function.iterate_add_apply]
    exact h _ (by omega) (by omega)
  have h1 := two_pow_le_of_odd_run (iterate_T_nonneg hm s) (t - s) hrun
  have h2 := two_pow_mul_iterate_le hm s
  have h3 : (2 : ℤ) ^ t = 2 ^ s * 2 ^ (t - s) := by rw [← pow_add]; congr 1; omega
  have h4 : (0 : ℤ) ≤ 2 ^ s := by positivity
  rw [h3]
  nlinarith

/-- `θ = log₂ 3`. -/
noncomputable def θ : ℝ := Real.logb 2 3

theorem one_lt_θ : 1 < θ := by
  unfold θ
  rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
  exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)

/-- Real form of the integer core: `t ≤ θ s + log₂(m+1)`. -/
theorem le_of_odd_from {m : ℕ} {s t : ℕ} (hst : s ≤ t)
    (h : ∀ i, s ≤ i → i < t → T^[i] (m : ℤ) % 2 = 1) :
    (t : ℝ) ≤ θ * s + Real.logb 2 (m + 1) := by
  have hz := two_pow_le_of_odd_from (Int.natCast_nonneg m) hst h
  have hr : (2 : ℝ) ^ t ≤ 3 ^ s * ((m : ℝ) + 1) := by exact_mod_cast hz
  have hpos : (0 : ℝ) < 2 ^ t := by positivity
  have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos hr
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)] at hl
  unfold θ
  linarith

/-- The run-start invariant behind the run bound (`M = log₂(m+1)`, `λ = θ − 1`):
at time `t` there is a run start `s ≤ t` with `s λ + (M+1) ≤ θ^{e_s}(M+1)`, all of
`x_s, …, x_{t−1}` odd, and `e_s = e_t`. -/
theorem run_invariant (m : ℕ) (t : ℕ) :
    ∃ s ≤ t, (s : ℝ) * (θ - 1) + (Real.logb 2 (m + 1) + 1) ≤
        θ ^ evenCount T m s * (Real.logb 2 (m + 1) + 1) ∧
      (∀ i, s ≤ i → i < t → T^[i] (m : ℤ) % 2 = 1) ∧ evenCount T m s = evenCount T m t := by
  have hθ := one_lt_θ
  have hM : 0 ≤ Real.logb 2 ((m : ℝ) + 1) :=
    Real.logb_nonneg (by norm_num) (by have := (Nat.cast_nonneg m : (0:ℝ) ≤ m); linarith)
  induction t with
  | zero => exact ⟨0, le_rfl, by simp [evenCount], fun i h1 h2 => by omega, rfl⟩
  | succ t ih =>
    obtain ⟨s, hst, hinv, hodd, hcount⟩ := ih
    rcases T_mod (T^[t] (m : ℤ)) with h | h
    · refine ⟨t + 1, le_rfl, ?_, fun i h1 h2 => by omega, rfl⟩
      rw [evenCount_succ, ite_eq_left h, ← hcount, pow_succ]
      have hrun := le_of_odd_from hst hodd
      have hp : 0 ≤ θ ^ evenCount T m s := by positivity
      push_cast
      nlinarith
    · refine ⟨s, by omega, hinv, fun i h1 h2 => ?_, ?_⟩
      · rcases Nat.lt_or_ge i t with hi | hi
        · exact hodd i h1 hi
        · rw [show i = t by omega]; exact h
      · rw [evenCount_succ, ite_eq_right (by omega), add_zero, hcount]

/-- **Run bound, sharp form:** `(t+1)(θ−1) + (M+1) ≤ θ^{e_t+1}(M+1)`, `M = log₂(m+1)`. -/
theorem run_bound_strong (m t : ℕ) :
    ((t : ℝ) + 1) * (θ - 1) + (Real.logb 2 (m + 1) + 1) ≤
      θ ^ (evenCount T m t + 1) * (Real.logb 2 (m + 1) + 1) := by
  have hθ := one_lt_θ
  obtain ⟨s, hst, hinv, hodd, hcount⟩ := run_invariant m t
  have hrun := le_of_odd_from hst hodd
  rw [pow_succ, ← hcount]
  have hp : 0 ≤ θ ^ evenCount T m s := by positivity
  nlinarith

/-- **(b) Run bound** (L2 of break-T3b): if `m ≥ 0` has at most `e` even values among
`x₀, …, x_{t−1}`, then `t (θ − 1) ≤ θ^{e+1} (log₂(m+1) + 1)`, `θ = log₂ 3`. -/
theorem run_bound (m t e : ℕ) (he : evenCount T m t ≤ e) :
    (t : ℝ) * (θ - 1) ≤ θ ^ (e + 1) * (Real.logb 2 (m + 1) + 1) := by
  have hθ := one_lt_θ
  have hM : 0 ≤ Real.logb 2 ((m : ℝ) + 1) :=
    Real.logb_nonneg (by norm_num) (by have := (Nat.cast_nonneg m : (0:ℝ) ≤ m); linarith)
  have h1 := run_bound_strong m t
  have h2 : θ ^ (evenCount T m t + 1) ≤ θ ^ (e + 1) := pow_le_pow_right₀ hθ.le (by omega)
  nlinarith

/-- Run bound, divided form: `t ≤ θ^{e+1}(log₂(m+1) + 1)/(θ − 1)`. -/
theorem run_bound_div (m t e : ℕ) (he : evenCount T m t ≤ e) :
    (t : ℝ) ≤ θ ^ (e + 1) * (Real.logb 2 (m + 1) + 1) / (θ - 1) := by
  have hθ := one_lt_θ
  rw [le_div_iff₀ (by linarith)]
  exact run_bound m t e he

/-- The unconditional comparison of critic-337: `log₂(m+1) ≥ (θ−1) t / θ^{e+1} − 1`. -/
theorem logb_ge_of_evenCount_le (m t e : ℕ) (he : evenCount T m t ≤ e) :
    (θ - 1) * t / θ ^ (e + 1) - 1 ≤ Real.logb 2 (m + 1) := by
  have hθ := one_lt_θ
  have hp : 0 < θ ^ (e + 1) := by positivity
  have h := run_bound m t e he
  rw [sub_le_iff_le_add, div_le_iff₀ hp]
  linarith

/-! ## (c) Lemma L5: elimination keeps positivity and the index `i₀` -/

/-- A nonzero relation among positive reals has a strictly positive entry. -/
theorem exists_pos_of_relation {ι : Type*} (J : Finset ι) (y c : ι → ℝ)
    (hy : ∀ j ∈ J, 0 < y j) (hc : ∑ j ∈ J, c j * y j = 0) (hc0 : ∃ j ∈ J, c j ≠ 0) :
    ∃ j ∈ J, 0 < c j := by
  by_contra hneg
  push Not at hneg
  have hle : ∀ j ∈ J, c j * y j ≤ 0 := fun j hj =>
    mul_nonpos_of_nonpos_of_nonneg (hneg j hj) (hy j hj).le
  have hz := (Finset.sum_eq_zero_iff_of_nonpos hle).mp hc
  obtain ⟨j, hj, hcj⟩ := hc0
  have := hz j hj
  rcases mul_eq_zero.mp this with h | h
  · exact hcj h
  · exact (hy j hj).ne' h

/-- Core of L5 for a relation whose entry at `i₀` is `≤ 0`. -/
theorem elim_positive_aux {ι : Type*} (J : Finset ι) (i₀ : ι) (y b c : ι → ℝ)
    (hy : ∀ j ∈ J, 0 < y j) (hb : ∀ j ∈ J, 0 < b j)
    (hc : ∑ j ∈ J, c j * y j = 0) (hc0 : ∃ j ∈ J, c j ≠ 0) (hci : c i₀ ≤ 0) :
    ∃ j₁ ∈ J, j₁ ≠ i₀ ∧ c j₁ ≠ 0 ∧
      (∀ j ∈ J, 0 ≤ b j - b j₁ / c j₁ * c j) ∧ b i₀ ≤ b i₀ - b j₁ / c j₁ * c i₀ := by
  classical
  obtain ⟨k, hk, hck⟩ := exists_pos_of_relation J y c hy hc hc0
  set P := J.filter (fun j => 0 < c j)
  have hP : P.Nonempty := ⟨k, by simp [P, hk, hck]⟩
  obtain ⟨j₁, hj₁P, hmin⟩ := P.exists_min_image (fun j => b j / c j) hP
  simp only [P, Finset.mem_filter] at hj₁P
  obtain ⟨hj₁, hcj₁⟩ := hj₁P
  have hr : 0 < b j₁ / c j₁ := div_pos (hb j₁ hj₁) hcj₁
  refine ⟨j₁, hj₁, fun h => by rw [h] at hcj₁; linarith, hcj₁.ne', fun j hj => ?_, ?_⟩
  · rcases le_or_gt (c j) 0 with h | h
    · nlinarith [hb j hj]
    · have := hmin j (by simp [P, hj, h])
      rw [le_div_iff₀ h] at this
      linarith
  · nlinarith

/-- **(c) Lemma L5** (break-T3b §1). Let `b > 0` on `J ∋ i₀`, `y > 0` on `J`, and let `c` be a
relation `∑_J c_j y_j = 0`, not identically zero on `J`. Then there is `j₁ ∈ J`, `j₁ ≠ i₀`,
`c_{j₁} ≠ 0`, such that `b' = b − (b_{j₁}/c_{j₁}) c` satisfies: `b' ≥ 0` on `J`, `b'_{j₁} = 0`,
`b'_{i₀} ≥ b_{i₀}`, and `∑_J b'_j y_j = ∑_J b_j y_j`. (`j₁` minimises `b_j/c_j` over the sign
class of `c` that avoids `i₀`.) -/
theorem elim_positive {ι : Type*} (J : Finset ι) (i₀ : ι) (y b c : ι → ℝ)
    (hy : ∀ j ∈ J, 0 < y j) (hb : ∀ j ∈ J, 0 < b j)
    (hc : ∑ j ∈ J, c j * y j = 0) (hc0 : ∃ j ∈ J, c j ≠ 0) :
    ∃ j₁ ∈ J, j₁ ≠ i₀ ∧ c j₁ ≠ 0 ∧
      (∀ j ∈ J, 0 ≤ b j - b j₁ / c j₁ * c j) ∧
      b j₁ - b j₁ / c j₁ * c j₁ = 0 ∧
      b i₀ ≤ b i₀ - b j₁ / c j₁ * c i₀ ∧
      ∑ j ∈ J, (b j - b j₁ / c j₁ * c j) * y j = ∑ j ∈ J, b j * y j := by
  have key : ∃ j₁ ∈ J, j₁ ≠ i₀ ∧ c j₁ ≠ 0 ∧
      (∀ j ∈ J, 0 ≤ b j - b j₁ / c j₁ * c j) ∧ b i₀ ≤ b i₀ - b j₁ / c j₁ * c i₀ := by
    rcases le_or_gt (c i₀) 0 with h | h
    · exact elim_positive_aux J i₀ y b c hy hb hc hc0 h
    · have hc' : ∑ j ∈ J, (-c j) * y j = 0 := by
        simp only [neg_mul, Finset.sum_neg_distrib, hc, neg_zero]
      have hc0' : ∃ j ∈ J, -c j ≠ 0 := by
        obtain ⟨j, hj, hcj⟩ := hc0; exact ⟨j, hj, neg_ne_zero.mpr hcj⟩
      obtain ⟨j₁, hj₁, hne, hcj₁, hnn, hi⟩ :=
        elim_positive_aux J i₀ y b (fun j => -c j) hy hb hc' hc0' (by simp; linarith)
      have hcj₁' : c j₁ ≠ 0 := fun h0 => hcj₁ (by simp [h0])
      have e : ∀ j, b j₁ / -c j₁ * -c j = b j₁ / c j₁ * c j := fun j => by
        rw [div_neg, neg_mul_neg]
      refine ⟨j₁, hj₁, hne, hcj₁', fun j hj => ?_, ?_⟩
      · have := hnn j hj; rwa [e] at this
      · rwa [e] at hi
  obtain ⟨j₁, hj₁, hne, hcj₁, hnn, hi⟩ := key
  refine ⟨j₁, hj₁, hne, hcj₁, hnn, by field_simp; ring, hi, ?_⟩
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hc, mul_zero,
    sub_zero]

/-- **(c′) L5 with the zeros dropped:** `J' ⊆ J`, `i₀ ∈ J'`, `|J'| < |J|`, `b' > 0` on `J'`, and
`∑_{J'} b' y = ∑_J b y`, with `b' = b − μ c` for an explicit `μ = b_{j₁}/c_{j₁}`. -/
theorem elim_positive_card {ι : Type*} [DecidableEq ι] (J : Finset ι) (i₀ : ι) (hi₀ : i₀ ∈ J)
    (y b c : ι → ℝ) (hy : ∀ j ∈ J, 0 < y j) (hb : ∀ j ∈ J, 0 < b j)
    (hc : ∑ j ∈ J, c j * y j = 0) (hc0 : ∃ j ∈ J, c j ≠ 0) :
    ∃ (J' : Finset ι) (μ : ℝ), J' ⊆ J ∧ i₀ ∈ J' ∧ J'.card < J.card ∧
      (∀ j ∈ J', 0 < b j - μ * c j) ∧
      b i₀ ≤ b i₀ - μ * c i₀ ∧
      ∑ j ∈ J', (b j - μ * c j) * y j = ∑ j ∈ J, b j * y j := by
  obtain ⟨j₁, hj₁, hne, _, hnn, hz, hi, hsum⟩ := elim_positive J i₀ y b c hy hb hc hc0
  set μ := b j₁ / c j₁
  refine ⟨J.filter (fun j => b j - μ * c j ≠ 0), μ, Finset.filter_subset _ _, ?_, ?_,
    fun j hj => ?_, hi, ?_⟩
  · simp only [Finset.mem_filter]
    exact ⟨hi₀, by linarith [hb i₀ hi₀]⟩
  · apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
    have := h hj₁
    simp only [Finset.mem_filter] at this
    exact this.2 hz
  · simp only [Finset.mem_filter] at hj
    exact lt_of_le_of_ne (hnn j hj.1) (Ne.symm hj.2)
  · rw [← hsum]
    apply Finset.sum_filter_of_ne
    intro j _ h h0
    exact h (by rw [h0, zero_mul])

/-- **Height step of L5.** If `b_j = a_j / D` and `c` is integral with `c_{j₁} ≠ 0`, then
`b'_j = b_j − (b_{j₁}/c_{j₁}) c_j` satisfies `b'_j · (D c_{j₁}) = a_j c_{j₁} − a_{j₁} c_j`; with
`|a_j|, |D| ≤ A` and `|c_j| ≤ C` the new numerators are `≤ 2AC` and the denominator `≤ AC`
in absolute value (so `h(1 : b') ≤ h(1 : b) + log C + log 2`). -/
theorem elim_numerators {ι : Type*} (a c : ι → ℤ) (D : ℤ) (hD : D ≠ 0) (j₁ : ι)
    (hc : c j₁ ≠ 0) (A C : ℤ) (ha : ∀ j, |a j| ≤ A) (hcC : ∀ j, |c j| ≤ C) (hDA : |D| ≤ A) :
    (∀ j, ((a j : ℝ) / D - (a j₁ : ℝ) / D / c j₁ * c j) * (D * c j₁) =
        ((a j * c j₁ - a j₁ * c j : ℤ) : ℝ)) ∧
      (∀ j, |a j * c j₁ - a j₁ * c j| ≤ 2 * A * C) ∧ |D * c j₁| ≤ A * C := by
  have hA : 0 ≤ A := le_trans (abs_nonneg _) hDA
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (hcC j₁)
  refine ⟨fun j => ?_, fun j => ?_, ?_⟩
  · have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD
    have hc' : (c j₁ : ℝ) ≠ 0 := by exact_mod_cast hc
    push_cast
    field_simp
  · calc |a j * c j₁ - a j₁ * c j| ≤ |a j * c j₁| + |a j₁ * c j| := abs_sub _ _
      _ = |a j| * |c j₁| + |a j₁| * |c j| := by rw [abs_mul, abs_mul]
      _ ≤ A * C + A * C := by
          gcongr <;> first | exact ha _ | exact hcC _
      _ = 2 * A * C := by ring
  · rw [abs_mul]
    exact mul_le_mul hDA (hcC j₁) (abs_nonneg _) hA

end CollatzConjecture.Ledger.FewEvenSteps
