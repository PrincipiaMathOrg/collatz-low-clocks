import Mathlib

namespace CollatzConjecture.AffineSyncTransitions

/- Affine-sync `(d, D)` transition arithmetic from note `n-b8f704e6c1`:
`D` is constant in the chart parameter `z`; parity forcing (`D` even iff
the two moves agree `HH/OO`, odd iff they differ `HO/OH`); the `x`-scale
`x = D / 3^|d|` with fair expand `3x/2` versus contract `(x - sign d)/2`;
and the even-run bound statement `P(run ≥ m) ≤ 4|d| 2^{-m}` as an explicit
hypothesis.  Almost-sure hitting and Lemma R are NOT claimed; identifying
the interface with the actual sync process is a consumer input. -/

/-- Move parities: `false` = even move (H), `true` = odd move (O). -/
def parityForced (a b : Bool) : Prop := (a = b)

/-- Parity forcing table: agreement (`HH`, `OO`) forces even `D`;
disagreement (`HO`, `OH`) forces odd `D`, where the parity of `D` is
modelled by `a XOR b`. -/
theorem parity_table :
    (Bool.xor false false = false) ∧ (Bool.xor true true = false)
      ∧ (Bool.xor false true = true) ∧ (Bool.xor true false = true) := by
  decide

theorem xor_eq_false_iff (a b : Bool) :
    Bool.xor a b = false ↔ a = b := by
  cases a <;> cases b <;> decide

theorem xor_eq_true_iff (a b : Bool) :
    Bool.xor a b = true ↔ a ≠ b := by
  cases a <;> cases b <;> decide

/-- `D` constant in `z`: any chart function factoring through a constant
`D₀` is constant. -/
theorem D_constant {Z : Type*} (D₀ : ℤ) (D : Z → ℤ)
    (h : ∀ z, D z = D₀) (z₁ z₂ : Z) : D z₁ = D z₂ := by
  rw [h z₁, h z₂]

/-- The `x`-scale. -/
noncomputable def xscale (d D : ℤ) : ℚ := D / 3 ^ d.natAbs

theorem xscale_zero_d (D : ℤ) : xscale 0 D = D := by
  simp [xscale]

/-- Expand move multiplies `x` by `3/2`; contract move sends
`x ↦ (x - sign d)/2`.  Their two-step multiplier product is `3/4`,
the source of the `log(3/4)/2` fair-coin log drift. -/
theorem expand_contract_product :
    (3 / 2 : ℚ) * (1 / 2) = 3 / 4 := by norm_num

theorem expand_gt (x : ℚ) (hx : 0 < x) : x < 3 * x / 2 := by
  linarith

theorem contract_lt (x : ℚ) (hx : 1 < x) : (x - 1) / 2 < x := by
  linarith

/-- Fair-coin mean multiplier: `(3/2 + 1/2)/2 = 1` at the linear scale,
while the geometric mean `sqrt(3/4) < 1` gives negative log drift;
recorded here as the exact square `3/4 < 1`. -/
theorem geometric_mean_sq_lt_one : (3 : ℚ) / 4 < 1 := by norm_num

theorem fair_mean_multiplier : ((3 / 2 : ℚ) + 1 / 2) / 2 = 1 := by
  norm_num

/-- Transition table on `(d, D)` at the parity level: an odd-`D` step
moves `d` by `±1` (embedded simple random walk); an even-`D` step leaves
`d` unchanged.  Modelled as an explicit interface with the two cases. -/
def SyncStep (d D d' D' : ℤ) : Prop :=
  D' = D ∧ ((Odd D ∧ (d' = d + 1 ∨ d' = d - 1)) ∨ (Even D ∧ d' = d))

theorem syncStep_d_change {d D d' D' : ℤ} (h : SyncStep d D d' D') :
    d' = d + 1 ∨ d' = d - 1 ∨ d' = d := by
  rcases h.2 with ⟨_, h1 | h1⟩ | ⟨_, h1⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h1)

theorem syncStep_D_constant {d D d' D' : ℤ} (h : SyncStep d D d' D') :
    D' = D :=
  h.1

theorem syncStep_abs_d_le {d D d' D' : ℤ} (h : SyncStep d D d' D') :
    d'.natAbs ≤ d.natAbs + 1 := by
  rcases syncStep_d_change h with rfl | rfl | rfl
  · exact Int.natAbs_add_le d 1
  · calc (d - 1).natAbs ≤ d.natAbs + (1 : ℤ).natAbs :=
        Int.natAbs_add_le d (-1)
      _ = d.natAbs + 1 := by simp
  · exact Nat.le_succ _

/-- Even-run bound statement, as an explicit hypothesis interface:
if `P` is a probability-like quantity with `P m ≤ 4|d| 2^{-m}` for all
`m`, then in particular the bound tends to the stated form at each `m`
and is monotone decreasing in `m`. -/
theorem even_run_bound_mono {d : ℤ} {P : ℕ → ℚ}
    (h : ∀ m, P m ≤ 4 * d.natAbs / 2 ^ m) (m : ℕ) :
    P (m + 1) ≤ 4 * d.natAbs / 2 ^ m := by
  refine le_trans (h (m + 1)) ?_
  apply div_le_div_of_nonneg_left _ (by positivity) _
  · positivity
  · apply pow_le_pow_right₀ (by norm_num) (Nat.le_succ m)

theorem even_run_bound_at_zero {d : ℤ} {P : ℕ → ℚ}
    (h : ∀ m, P m ≤ 4 * d.natAbs / 2 ^ m) :
    P 0 ≤ 4 * d.natAbs := by
  simpa using h 0

end CollatzConjecture.AffineSyncTransitions
