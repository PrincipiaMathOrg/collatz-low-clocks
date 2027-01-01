import Mathlib

/-!
# S46 protected descent intervals and wide-right secondary-door exclusion (n-c5a54a63dc §§1–2)

`left`, `right`, `turn`, `factor` restate `Collatz.Ledger.PowerCofactorJoins` and
`Collatz.Ledger.PowerTradedPrice` formula for formula (not imported). Standalone formalization of the exact `ρ` ordering, `p₀` formulas, and
wide-right secondary-door exclusion from `n-c5a54a63dc` §§1–2:

* `4 * cap(L v) = 8 * H * (4 * v) - 4 * δ_LD`
* `4 * cap(D v) = 8 * H * (9 * v) - 4 * δ_LD`
* `4 * cap(J v) = 8 * H * (4 * 4608 * factor v * v) - 4 * δ_J(v)`
* Both `0 < δ_LD < 2 * H` and `0 < δ_J(v) < 2 * H`, so strictly distinct `ρ` (spacing `≥ 1/4`)
  order the caps strictly.
* At `Wide u` (`factor u = 65537`), no `w < u` can satisfy `factor w * w ≥ factor u * u`
  (excluding the on-door secondary branch `c = J(w)`).

No `sorry`, no axioms beyond standard, no `native_decide`.
-/

namespace S46ProtectedDescentIntervals

def H : ℕ := 9 * 2 ^ 80
def δ_LD : ℕ := 8 * 2056814
def δ_J (f : ℕ) : ℕ := 36864 * 877166 * f

def left (v : ℕ) : ℕ := 7570 + 294912 * (2 ^ 65 * v - 7)
def right (v : ℕ) : ℕ := 7570 + 294912 * (2 ^ 65 * v - 3)
def turn (v : ℕ) : ℕ := 7570 + 294912 * (2 ^ 63 * (9 * v) - 7)

def factor (u : ℕ) : ℕ :=
  if 3 ∣ u then 257
  else if 2048 ∣ u then 257
  else if 1024 ∣ u then 513
  else if 512 ∣ u then 1025
  else if 256 ∣ u then 2049
  else if 128 ∣ u then 4097
  else if 64 ∣ u then 8193
  else if 32 ∣ u then 16385
  else if 16 ∣ u then 32769
  else 65537

def Wide (u : ℕ) : Prop := ¬ 3 ∣ u ∧ ¬ 16 ∣ u

theorem factor_band (u : ℕ) : 257 ≤ factor u ∧ factor u ≤ 65537 := by
  unfold factor; split_ifs <;> decide

theorem factor_high {u : ℕ} (h : Wide u) : factor u = 65537 := by
  unfold factor; unfold Wide at h; split_ifs <;> omega

theorem delta_LD_bounds : 0 < δ_LD ∧ δ_LD < 2 * H := by
  unfold δ_LD H; norm_num

theorem delta_J_bounds (u : ℕ) : 0 < δ_J (factor u) ∧ δ_J (factor u) < 2 * H := by
  have hb := factor_band u
  unfold δ_J H
  have h1 : 0 < 36864 * 877166 * factor u := Nat.mul_pos (by norm_num) (by omega)
  have h2 : 36864 * 877166 * factor u ≤ 36864 * 877166 * 65537 :=
    Nat.mul_le_mul_left _ hb.2
  norm_num at h2 ⊢; omega

/-- Exact scaled `ρ`-formulas (`4 * cap = 8 * H * ρ₄ - 4 * δ`). -/
theorem capL_formula {v : ℕ} (hv : 0 < v) :
    4 * (8 * left v) + 4 * δ_LD = 8 * H * (4 * v) := by
  unfold left H δ_LD; norm_num; omega

theorem capT_formula {v : ℕ} (hv : 0 < v) :
    4 * (8 * turn v) + 4 * δ_LD = 8 * H * (9 * v) := by
  unfold turn H δ_LD; norm_num; omega

theorem capR_formula {v : ℕ} (hv : 0 < v) :
    4 * (36864 * factor v * right v) + 4 * δ_J (factor v) =
      8 * H * (4 * (4608 * factor v * v)) := by
  unfold right H δ_J
  have hr : 7570 + 294912 * (2 ^ 65 * v - 3) + 877166 = 9 * 2 ^ 80 * v := by
    norm_num; omega
  have h := congrArg (4 * 36864 * factor v * ·) hr
  linarith

/-- Generic `ρ₄`-ordering lemma: with `δ₂ < 2 * H` (no condition on `δ₁` is needed), strictly smaller `ρ₄` gives
strictly smaller cap (spacing `1` in `ρ₄` corresponds to `1/4` in `ρ`). -/
theorem cap_lt_of_rho4_lt {h₁ h₂ ρ₁ ρ₂ δ₁ δ₂ : ℕ}
    (he₁ : 4 * h₁ + 4 * δ₁ = 8 * H * ρ₁)
    (he₂ : 4 * h₂ + 4 * δ₂ = 8 * H * ρ₂)
    (hδ₂ : δ₂ < 2 * H) (hρ : ρ₁ < ρ₂) : h₁ < h₂ := by
  have hstep : 8 * H * (ρ₁ + 1) ≤ 8 * H * ρ₂ := Nat.mul_le_mul_left (8 * H) hρ
  have hs : 8 * H * ρ₁ + 8 * H ≤ 8 * H * ρ₂ := by rw [Nat.mul_succ] at hstep; exact hstep
  generalize 8 * H * ρ₁ = X at *
  generalize 8 * H * ρ₂ = Y at *
  omega

/-- Wide-right exclusion of secondary door `c = J(w)` (`n-c5a54a63dc` §2):
for `Wide u` and `w < u`, `factor w * w < factor u * u`, so `cap (J w) < cap (J u)`. -/
theorem wide_excludes_smaller_right {u w : ℕ} (hu : Wide u) (hw : 0 < w) (hlu : w < u) :
    factor w * w < factor u * u ∧
    36864 * factor w * right w < 36864 * factor u * right u := by
  have hfu : factor u = 65537 := factor_high hu
  have hfw : factor w ≤ 65537 := (factor_band w).2
  have hprod : factor w * w < factor u * u := by
    rw [hfu]
    calc factor w * w ≤ 65537 * w := Nat.mul_le_mul_right w hfw
      _ < 65537 * u := Nat.mul_lt_mul_of_pos_left hlu (by decide)
  refine ⟨hprod, ?_⟩
  have h1 := capR_formula hw
  have h2 := capR_formula (show 0 < u by omega)
  have hρ : 4 * (4608 * factor w * w) < 4 * (4608 * factor u * u) := by
    have := Nat.mul_lt_mul_of_pos_left hprod (by decide : 0 < 4 * 4608)
    linarith
  exact cap_lt_of_rho4_lt h1 h2 (delta_J_bounds u).2 hρ

end S46ProtectedDescentIntervals
