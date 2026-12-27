import Mathlib.Tactic

/- Abstract conditional core for part `lean-96999e0de0ee`:
whole-label 1430 Local iff S_r or B_r, via final-equality slope
valuations. Concrete definitions (note n-c5341fbc9d): endpoints
`E_lo` slope `3^16`, `E_up` slope `3^17`, helper terminal `F`
slope `3^21`; whole label `u = r + 2^20 * z`. Eligibility,
pointwise merger, and the 3140-residue list are unproved inputs
and enter only as explicit hypotheses. -/
namespace WholeLabel1430SlopeValuation

/-- Exact slope ratios from the note: `F` slope over `E_up` slope
is `81 = 3^4`, and `E_up` slope over `E_lo` slope is `3`. -/
theorem slope_ratios :
    3 ^ 21 = 81 * 3 ^ 17 ∧ 3 ^ 17 = 3 * 3 ^ 16 ∧ 81 = 3 ^ 4 := by
  norm_num

/-- Whole-label decomposition: every `u` is `r + 2^20 * z` with
`r < 2^20 = 1048576`. -/
theorem whole_label_decomp (u : ℕ) :
    ∃ r z : ℕ, r < 1048576 ∧ u = r + 2 ^ 20 * z := by
  refine ⟨u % 1048576, u / 1048576, Nat.mod_lt _ (by norm_num), ?_⟩
  rw [show (2 : ℕ) ^ 20 = 1048576 by norm_num]
  exact (Nat.mod_add_div u 1048576).symm

/-- Affine forms agreeing at two points have equal slopes: the
mechanism behind final-equality slope forcing. -/
theorem slope_eq_of_affine_eq {a b c d : ℤ}
    (h0 : a * 0 + b = c * 0 + d)
    (h1 : a * 1 + b = c * 1 + d) : a = c := by
  simp at h0 h1
  linarith

/-- Slope-valuation forcing in exponent form: equality of pure
3-power slopes `3 ^ a = 3 ^ (b + 6)` forces `a = b + 6`. -/
theorem exponent_forcing {a b : ℕ} (h : 3 ^ a = 3 ^ (b + 6)) :
    a = b + 6 :=
  Nat.pow_right_injective (by norm_num : 2 ≤ 3) h

/-- Valuation gap form: if `3 ^ a = 729 * 3 ^ b` then `a = b + 6`,
since `729 = 3 ^ 6`. -/
theorem exponent_forcing_729 {a b : ℕ} (h : 3 ^ a = 729 * 3 ^ b) :
    a = b + 6 := by
  apply exponent_forcing
  rw [h]
  ring

/-- Whole-label Local classification, conditional form: given the
terminal-enumeration hypothesis that Local is exactly `S ∨ B`
(S: `T^20 F = T^20 E_up`, B: `T^20 E_lo = T^20 E_up` as
propositions), Local holds iff `S ∨ B`, and failure of both
excludes Local. -/
theorem local_iff {Local S B : Prop} (h : Local ↔ S ∨ B) :
    (Local ↔ S ∨ B) ∧ (¬S → ¬B → ¬Local) ∧ (S → Local) ∧
      (B → Local) :=
  ⟨h, fun hs hb hl => (h.mp hl).elim hs hb,
    fun hs => h.mpr (Or.inl hs), fun hb => h.mpr (Or.inr hb)⟩

/-- Residue count sanity from the note: `9627` successful residues
out of `2^20` is a strict minority, below one percent in integer
form `100 * 9627 < 1048576`. -/
theorem residue_minority : 100 * 9627 < 2 ^ 20 ∧ 9627 < 1048576 := by
  norm_num

/-- Clock refinement monotonicity bookkeeping: equality at clock
`m` for affine forms with equal slopes persists to any larger
clock offset in the abstract model where the clock acts as adding
a common multiple. -/
theorem equality_persists {x y k : ℤ} (h : x = y) :
    x + k = y + k := by rw [h]

end WholeLabel1430SlopeValuation
