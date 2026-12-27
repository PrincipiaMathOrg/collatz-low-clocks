import Mathlib

/-!
# Shell runs are mechanical under a one-sided log gap

Source: n-afe7aebee8 (@mingying), first paragraph; part lean-36c9b9f93695.

Setting. `x 0, ..., x L` lie in the dyadic shell `[2^k, 2^(k+1))` and
`2 ^ a i * x (i + 1) = 3 * x i + 1` for `i < L`. Put `E j = ∑_{i<j} a i` and
`S j = j log₂ 3 - E j`. The external input is kept as a hypothesis (`hgap`): for every
`1 ≤ t ≤ L` and integer `p` with `p ln 2 > t ln 3`, `p ln 2 - t ln 3 ≥ t / (3 · 2^k)`.
(n-afe7aebee8 derives it from Rhin's bound for `3 · 2^k > L (2L)^14`, and by exact
enclosures for smaller `k`; neither is formalized here.)

* `span_lt_one`: `S i - S j < 1` for all `i, j ≤ L`.
* `sup_sub_inf_lt_one`: with `θ = max_{j ≤ L} S j` (`theta`), `θ - min S < 1`.
* `E_eq_ceil`: `E j = ⌈j log₂ 3 - θ⌉` for `j ≤ L`.
* `a_eq`: hence `a j = ⌈(j+1) log₂ 3 - θ⌉ - ⌈j log₂ 3 - θ⌉` for `j < L`: the run is the
  mechanical (rotation) word of slope `log₂ 3` and intercept `-θ`.

Proof. The per-step defect `φ_h = ln(3 x_h + 1) - ln(3 x_h)` lies in `(0, 1/(3 · 2^k))`
(`phi_pos`, `phi_lt`). Telescoping, `ln x_j = ln x_0 + T_j + Φ_j` with `T_j = S_j ln 2`
(`log_eq`). Both endpoints in the shell give `|ln x_j - ln x_i| < ln 2`, so
`S_j - S_i < 1` for `i < j` (`T_lt`); this direction needs only `φ > 0`, i.e. the `+1`.
If `S_i - S_j ≥ 1`, then `p = E_j - E_i - 1` satisfies `p ln 2 - t ln 3 ≥ 0`, with
equality impossible since `2^p ≠ 3^t` (`log_ne`), and `< Φ_j - Φ_i < t / (3 · 2^k)`,
contradicting `hgap` (`T_lt_rev`).
-/

namespace ShellMechanicalPrefix

open Finset

/-- `S a j = j log₂ 3 - E_j` with `E_j = ∑_{i<j} a i`. -/
noncomputable def S (a : ℕ → ℕ) (j : ℕ) : ℝ :=
  j * (Real.log 3 / Real.log 2) - ((∑ i ∈ range j, a i : ℕ) : ℝ)

theorem S_def (a : ℕ → ℕ) (j : ℕ) :
    S a j = j * (Real.log 3 / Real.log 2) - ((∑ i ∈ range j, a i : ℕ) : ℝ) := rfl

/-- `T a j = j ln 3 - E_j ln 2 = S a j · ln 2`. -/
noncomputable def T (a : ℕ → ℕ) (j : ℕ) : ℝ :=
  j * Real.log 3 - ((∑ i ∈ range j, a i : ℕ) : ℝ) * Real.log 2

theorem T_def (a : ℕ → ℕ) (j : ℕ) :
    T a j = j * Real.log 3 - ((∑ i ∈ range j, a i : ℕ) : ℝ) * Real.log 2 := rfl

theorem S_mul_log_two (a : ℕ → ℕ) (j : ℕ) : S a j * Real.log 2 = T a j := by
  rw [S_def, T_def, sub_mul, mul_assoc,
    div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

/-- The per-step defect `φ_h = ln(3 x_h + 1) - ln(3 x_h)`. -/
noncomputable def phi (x : ℕ → ℕ) (h : ℕ) : ℝ :=
  Real.log (3 * (x h : ℝ) + 1) - Real.log (3 * (x h : ℝ))

theorem phi_def (x : ℕ → ℕ) (h : ℕ) :
    phi x h = Real.log (3 * (x h : ℝ) + 1) - Real.log (3 * (x h : ℝ)) := rfl

theorem phi_pos {x : ℕ → ℕ} {h : ℕ} (hx : 0 < x h) : 0 < phi x h := by
  rw [phi_def, sub_pos]
  have : (0 : ℝ) < x h := by exact_mod_cast hx
  exact Real.log_lt_log (by positivity) (by linarith)

theorem phi_lt {x : ℕ → ℕ} {h k : ℕ} (hx : 2 ^ k ≤ x h) : phi x h < 1 / (3 * 2 ^ k) := by
  have hx' : (2 : ℝ) ^ k ≤ x h := by exact_mod_cast hx
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have hxp : (0 : ℝ) < x h := lt_of_lt_of_le h2 hx'
  have h3 : (0 : ℝ) < 3 * x h := by positivity
  rw [phi_def, ← Real.log_div (by positivity : (0 : ℝ) < 3 * x h + 1).ne' h3.ne']
  have hne : (3 * (x h : ℝ) + 1) / (3 * x h) ≠ 1 := by
    rw [ne_eq, div_eq_one_iff_eq h3.ne']; linarith
  have hlt := Real.log_lt_sub_one_of_pos (by positivity) hne
  have e : (3 * (x h : ℝ) + 1) / (3 * x h) - 1 = 1 / (3 * x h) := by
    rw [div_sub_one h3.ne']; congr 1; ring
  rw [e] at hlt
  calc _ < 1 / (3 * (x h : ℝ)) := hlt
    _ ≤ 1 / (3 * 2 ^ k) := one_div_le_one_div_of_le (by positivity) (by linarith)

/-- One step in logarithms. -/
theorem log_step {x a : ℕ → ℕ} {i : ℕ} (hx : 0 < x i) (hx1 : 0 < x (i + 1))
    (h : 2 ^ a i * x (i + 1) = 3 * x i + 1) :
    Real.log (x (i + 1)) = Real.log (x i) + Real.log 3 + phi x i - a i * Real.log 2 := by
  have hR : (2 : ℝ) ^ a i * x (i + 1) = 3 * x i + 1 := by exact_mod_cast h
  have hxi : (0 : ℝ) < x i := by exact_mod_cast hx
  have hxi1 : (0 : ℝ) < x (i + 1) := by exact_mod_cast hx1
  have e1 : Real.log ((2 : ℝ) ^ a i * x (i + 1)) = a i * Real.log 2 + Real.log (x (i + 1)) := by
    rw [Real.log_mul (by positivity) hxi1.ne', Real.log_pow]
  have e2 : Real.log (3 * (x i : ℝ)) = Real.log 3 + Real.log (x i) :=
    Real.log_mul (by norm_num) hxi.ne'
  rw [hR] at e1
  rw [phi_def]
  linarith

/-- Accumulated defect `Φ_j = ∑_{h<j} φ_h`. -/
noncomputable def Phi (x : ℕ → ℕ) (j : ℕ) : ℝ := ∑ h ∈ range j, phi x h

theorem Phi_def (x : ℕ → ℕ) (j : ℕ) : Phi x j = ∑ h ∈ range j, phi x h := rfl

/-- Telescoping: `ln x_j = ln x_0 + T_j + Φ_j`. -/
theorem log_eq {x a : ℕ → ℕ} {L : ℕ} (hpos : ∀ j ≤ L, 0 < x j)
    (hstep : ∀ i < L, 2 ^ a i * x (i + 1) = 3 * x i + 1) :
    ∀ j ≤ L, Real.log (x j) = Real.log (x 0) + T a j + Phi x j := by
  intro j
  induction j with
  | zero => intro _; simp [T_def, Phi_def]
  | succ j ih =>
    intro hj
    rw [log_step (hpos j (by omega)) (hpos (j + 1) hj) (hstep j (by omega)), ih (by omega),
      T_def, T_def, Phi_def, Phi_def, sum_range_succ, sum_range_succ]
    push_cast
    ring

/-- The defect over a window `[i, j)` is positive and below `(j - i) / (3 · 2^k)`. -/
theorem window {x : ℕ → ℕ} {k i j : ℕ} (hij : i < j)
    (hlo : ∀ h, i ≤ h → h < j → 2 ^ k ≤ x h) :
    0 < Phi x j - Phi x i ∧ Phi x j - Phi x i < ((j - i : ℕ) : ℝ) / (3 * 2 ^ k) := by
  have e : Phi x j - Phi x i = ∑ h ∈ Ico i j, phi x h := by
    rw [Phi_def, Phi_def, sum_Ico_eq_sub _ hij.le]
  have hne : (Ico i j).Nonempty := nonempty_Ico.mpr hij
  rw [e]
  constructor
  · exact sum_pos (fun h hh => phi_pos (lt_of_lt_of_le (pow_pos (by norm_num) k)
      (hlo h (mem_Ico.mp hh).1 (mem_Ico.mp hh).2))) hne
  · calc ∑ h ∈ Ico i j, phi x h < ∑ _h ∈ Ico i j, (1 / (3 * 2 ^ k) : ℝ) :=
          sum_lt_sum_of_nonempty hne
            (fun h hh => phi_lt (hlo h (mem_Ico.mp hh).1 (mem_Ico.mp hh).2))
      _ = ((j - i : ℕ) : ℝ) / (3 * 2 ^ k) := by
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul]; ring

/-- Two points of the shell are within a factor two. -/
theorem log_sub_lt {x : ℕ → ℕ} {k i j : ℕ} (hi : 2 ^ k ≤ x i) (hj0 : 2 ^ k ≤ x j)
    (hj : x j < 2 ^ (k + 1)) : Real.log (x j) - Real.log (x i) < Real.log 2 := by
  have hi' : (2 : ℝ) ^ k ≤ x i := by exact_mod_cast hi
  have hj0' : (2 : ℝ) ^ k ≤ x j := by exact_mod_cast hj0
  have hj' : (x j : ℝ) < 2 ^ (k + 1) := by exact_mod_cast hj
  have hxi : (0 : ℝ) < x i := lt_of_lt_of_le (by positivity) hi'
  have hxj : (0 : ℝ) < x j := lt_of_lt_of_le (by positivity) hj0'
  have h2 : (x j : ℝ) < 2 * x i := by
    calc (x j : ℝ) < 2 ^ (k + 1) := hj'
      _ = 2 * 2 ^ k := by ring
      _ ≤ 2 * x i := by linarith
  have := Real.log_lt_log hxj h2
  rw [Real.log_mul (by norm_num) hxi.ne'] at this
  linarith

/-- `p ln 2 ≠ t ln 3` for `t ≥ 1`: `2^p ≠ 3^t`. -/
theorem log_ne {t : ℕ} (ht : 1 ≤ t) (p : ℤ) : (p : ℝ) * Real.log 2 ≠ t * Real.log 3 := by
  intro h
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hpR : (0 : ℝ) < p := by
    have h1 : (0 : ℝ) < p * Real.log 2 := by rw [h]; exact mul_pos htR hl3
    rcases lt_or_ge 0 (p : ℝ) with h2 | h2
    · exact h2
    · nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hp : 0 < p := by exact_mod_cast hpR
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hp.le
  have hn : 0 < n := by exact_mod_cast hp
  have h' : Real.log ((2 : ℝ) ^ n) = Real.log ((3 : ℝ) ^ t) := by
    rw [Real.log_pow, Real.log_pow]
    push_cast at h
    exact h
  have h'' : (2 : ℝ) ^ n = 3 ^ t :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) h'
  have hN : (2 : ℕ) ^ n = 3 ^ t := by exact_mod_cast h''
  have h2 : 2 ∣ 3 ^ t := by rw [← hN]; exact dvd_pow_self 2 hn.ne'
  exact (Odd.pow (by decide : Odd 3)).not_two_dvd_nat h2

section Run

variable {k L : ℕ} {x a : ℕ → ℕ}

/-- `S_j - S_i < 1` for `i < j` (in `ln 2` units). Uses only `φ > 0`. -/
theorem T_lt (hlo : ∀ j ≤ L, 2 ^ k ≤ x j) (hhi : ∀ j ≤ L, x j < 2 ^ (k + 1))
    (hstep : ∀ i < L, 2 ^ a i * x (i + 1) = 3 * x i + 1) {i j : ℕ} (hij : i < j)
    (hj : j ≤ L) : T a j - T a i < Real.log 2 := by
  have hpos : ∀ j ≤ L, 0 < x j := fun j hj => lt_of_lt_of_le (pow_pos (by norm_num) k) (hlo j hj)
  have Lj := log_eq hpos hstep j hj
  have Li := log_eq hpos hstep i (by omega)
  have hw := window (k := k) (x := x) hij (fun h _ h2 => hlo h (by omega))
  have hr := log_sub_lt (hlo i (by omega)) (hlo j hj) (hhi j hj)
  linarith [hw.1]

/-- `S_i - S_j < 1` for `i < j`: here the one-sided log gap is used. -/
theorem T_lt_rev (hlo : ∀ j ≤ L, 2 ^ k ≤ x j) (hhi : ∀ j ≤ L, x j < 2 ^ (k + 1))
    (hstep : ∀ i < L, 2 ^ a i * x (i + 1) = 3 * x i + 1)
    (hgap : ∀ t : ℕ, 1 ≤ t → t ≤ L → ∀ p : ℤ, (t : ℝ) * Real.log 3 < p * Real.log 2 →
      (t : ℝ) / (3 * 2 ^ k) ≤ p * Real.log 2 - t * Real.log 3)
    {i j : ℕ} (hij : i < j) (hj : j ≤ L) : T a i - T a j < Real.log 2 := by
  by_contra hcon
  rw [not_lt] at hcon
  have hpos : ∀ j ≤ L, 0 < x j := fun j hj => lt_of_lt_of_le (pow_pos (by norm_num) k) (hlo j hj)
  have Lj := log_eq hpos hstep j hj
  have Li := log_eq hpos hstep i (by omega)
  have hw := window (k := k) (x := x) hij (fun h _ h2 => hlo h (by omega))
  have hr := log_sub_lt (hlo j hj) (hlo i (by omega)) (hhi i (by omega))
  have htR : ((j - i : ℕ) : ℝ) = (j : ℝ) - i := by rw [Nat.cast_sub hij.le]
  have key : ((((∑ h ∈ range j, a h : ℕ) : ℤ) - (∑ h ∈ range i, a h : ℕ) - 1 : ℤ) : ℝ) * Real.log 2 - ((j - i : ℕ) : ℝ) * Real.log 3 =
      T a i - T a j - Real.log 2 := by
    rw [htR, T_def, T_def]; push_cast; ring
  have hge : ((j - i : ℕ) : ℝ) * Real.log 3 ≤
      ((((∑ h ∈ range j, a h : ℕ) : ℤ) - (∑ h ∈ range i, a h : ℕ) - 1 : ℤ) : ℝ) * Real.log 2 := by
    linarith
  have hupper : ((((∑ h ∈ range j, a h : ℕ) : ℤ) - (∑ h ∈ range i, a h : ℕ) - 1 : ℤ) : ℝ) *
      Real.log 2 -
      ((j - i : ℕ) : ℝ) * Real.log 3 < ((j - i : ℕ) : ℝ) / (3 * 2 ^ k) := by
    rw [key]; linarith [hw.2]
  have hstrict : ((j - i : ℕ) : ℝ) * Real.log 3 <
      ((((∑ h ∈ range j, a h : ℕ) : ℤ) - (∑ h ∈ range i, a h : ℕ) - 1 : ℤ) : ℝ) * Real.log 2 := by
    rcases hge.lt_or_eq with h | h
    · exact h
    · exact absurd h.symm (log_ne (by omega) _)
  have := hgap (j - i) (by omega) (by omega) _ hstrict
  linarith

/-- **Span below one.** For all `i, j ≤ L`, `S_i - S_j < 1`. -/
theorem span_lt_one (hlo : ∀ j ≤ L, 2 ^ k ≤ x j) (hhi : ∀ j ≤ L, x j < 2 ^ (k + 1))
    (hstep : ∀ i < L, 2 ^ a i * x (i + 1) = 3 * x i + 1)
    (hgap : ∀ t : ℕ, 1 ≤ t → t ≤ L → ∀ p : ℤ, (t : ℝ) * Real.log 3 < p * Real.log 2 →
      (t : ℝ) / (3 * 2 ^ k) ≤ p * Real.log 2 - t * Real.log 3)
    {i j : ℕ} (hi : i ≤ L) (hj : j ≤ L) : S a i - S a j < 1 := by
  have hT : T a i - T a j < Real.log 2 := by
    rcases lt_trichotomy i j with h | rfl | h
    · exact T_lt_rev hlo hhi hstep hgap h hj
    · simpa using Real.log_pos (by norm_num : (1 : ℝ) < 2)
    · exact T_lt hlo hhi hstep h hi
  have e : (S a i - S a j) * Real.log 2 = T a i - T a j := by
    rw [sub_mul, S_mul_log_two, S_mul_log_two]
  by_contra hc
  rw [not_lt] at hc
  have := mul_le_mul_of_nonneg_right hc (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  rw [one_mul, e] at this
  linarith

end Run

/-- `θ = max_{j ≤ L} S_j`. -/
noncomputable def theta (a : ℕ → ℕ) (L : ℕ) : ℝ := (range (L + 1)).sup' nonempty_range_add_one (S a)

theorem theta_def (a : ℕ → ℕ) (L : ℕ) :
    theta a L = (range (L + 1)).sup' nonempty_range_add_one (S a) := rfl

section Mechanical

variable {k L : ℕ} {x a : ℕ → ℕ}

/-- `max S - min S < 1` over `j ≤ L`. -/
theorem sup_sub_inf_lt_one (hlo : ∀ j ≤ L, 2 ^ k ≤ x j) (hhi : ∀ j ≤ L, x j < 2 ^ (k + 1))
    (hstep : ∀ i < L, 2 ^ a i * x (i + 1) = 3 * x i + 1)
    (hgap : ∀ t : ℕ, 1 ≤ t → t ≤ L → ∀ p : ℤ, (t : ℝ) * Real.log 3 < p * Real.log 2 →
      (t : ℝ) / (3 * 2 ^ k) ≤ p * Real.log 2 - t * Real.log 3) :
    theta a L - (range (L + 1)).inf' nonempty_range_add_one (S a) < 1 := by
  obtain ⟨i, hi, hie⟩ := exists_mem_eq_sup' nonempty_range_add_one (S a)
  obtain ⟨j, hj, hje⟩ := exists_mem_eq_inf' nonempty_range_add_one (S a)
  rw [theta_def, hie, hje]
  exact span_lt_one hlo hhi hstep hgap (by have := mem_range.mp hi; omega)
    (by have := mem_range.mp hj; omega)

/-- **Mechanical prefix.** `E_j = ⌈j log₂ 3 - θ⌉` for every `j ≤ L`. -/
theorem E_eq_ceil (hlo : ∀ j ≤ L, 2 ^ k ≤ x j) (hhi : ∀ j ≤ L, x j < 2 ^ (k + 1))
    (hstep : ∀ i < L, 2 ^ a i * x (i + 1) = 3 * x i + 1)
    (hgap : ∀ t : ℕ, 1 ≤ t → t ≤ L → ∀ p : ℤ, (t : ℝ) * Real.log 3 < p * Real.log 2 →
      (t : ℝ) / (3 * 2 ^ k) ≤ p * Real.log 2 - t * Real.log 3)
    {j : ℕ} (hj : j ≤ L) :
    ((∑ i ∈ range j, a i : ℕ) : ℤ) = ⌈(j : ℝ) * (Real.log 3 / Real.log 2) - theta a L⌉ := by
  obtain ⟨i, hi, hie⟩ := exists_mem_eq_sup' nonempty_range_add_one (S a)
  have hle : S a j ≤ theta a L := le_sup' (S a) (mem_range.mpr (by omega))
  have hlt : theta a L - S a j < 1 := by
    rw [theta_def, hie]
    exact span_lt_one hlo hhi hstep hgap (by have := mem_range.mp hi; omega) hj
  have hS := S_def a j
  rw [eq_comm, Int.ceil_eq_iff]
  push_cast at hS ⊢
  constructor <;> linarith

/-- **The word is mechanical.** `a_j = ⌈(j+1) log₂ 3 - θ⌉ - ⌈j log₂ 3 - θ⌉` for `j < L`. -/
theorem a_eq (hlo : ∀ j ≤ L, 2 ^ k ≤ x j) (hhi : ∀ j ≤ L, x j < 2 ^ (k + 1))
    (hstep : ∀ i < L, 2 ^ a i * x (i + 1) = 3 * x i + 1)
    (hgap : ∀ t : ℕ, 1 ≤ t → t ≤ L → ∀ p : ℤ, (t : ℝ) * Real.log 3 < p * Real.log 2 →
      (t : ℝ) / (3 * 2 ^ k) ≤ p * Real.log 2 - t * Real.log 3)
    {j : ℕ} (hj : j < L) :
    (a j : ℤ) = ⌈((j + 1 : ℕ) : ℝ) * (Real.log 3 / Real.log 2) - theta a L⌉ -
      ⌈(j : ℝ) * (Real.log 3 / Real.log 2) - theta a L⌉ := by
  rw [← E_eq_ceil hlo hhi hstep hgap hj.le, ← E_eq_ceil hlo hhi hstep hgap (by omega),
    sum_range_succ]
  push_cast
  ring

end Mechanical

#print axioms phi_lt
#print axioms log_eq
#print axioms window
#print axioms log_ne
#print axioms T_lt
#print axioms T_lt_rev
#print axioms span_lt_one
#print axioms sup_sub_inf_lt_one
#print axioms E_eq_ceil
#print axioms a_eq

end ShellMechanicalPrefix
