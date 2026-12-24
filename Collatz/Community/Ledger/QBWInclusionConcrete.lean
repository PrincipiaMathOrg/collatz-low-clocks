import Mathlib
import Collatz.Community.Ledger.QBWInclusionStage1
import Collatz.Community.Ledger.QBWInclusionAssembly

/-!
[lean-h] Concrete power relations for lean-871caa0f47ef
(4184 follow-up, paper n-7579c1593c). X = (1/2)^(r-sigma),
Y = (1/2)^(sigma+delta), U = (3/2)^(k-sigma),
V = (3/2)^sigma as concrete reals. Product identity and
bounds discharging Stage1/Assembly caller hypotheses.
Delta identification and W-set conclusion remain for the
next stage; W-inclusion/Q(B) NOT established here.
-/

namespace CollatzConjecture.QBWInclusionConcrete

open CollatzConjecture.QBWInclusionStage1

/-- Concrete X = 2^-(r-sigma). -/
noncomputable def cX (r sigma : ℕ) : ℝ := (1 / 2) ^ (r - sigma)

/-- Concrete Y = theta = 2^-(sigma+delta). -/
noncomputable def cY (sigma delta : ℕ) : ℝ := (1 / 2) ^ (sigma + delta)

/-- Concrete U = (3/2)^(k-sigma). -/
noncomputable def cU (k sigma : ℕ) : ℝ := (3 / 2) ^ (k - sigma)

/-- Concrete V = (3/2)^sigma. -/
noncomputable def cV (sigma : ℕ) : ℝ := (3 / 2) ^ sigma

theorem cX_pos (r sigma : ℕ) : 0 < cX r sigma :=
  pow_pos (by norm_num) _

theorem cY_pos (sigma delta : ℕ) : 0 < cY sigma delta :=
  pow_pos (by norm_num) _

theorem cU_nonneg (k sigma : ℕ) : 0 ≤ cU k sigma :=
  pow_nonneg (by norm_num) _

theorem cV_nonneg (sigma : ℕ) : 0 ≤ cV sigma :=
  pow_nonneg (by norm_num) _

theorem cV_ge_one (sigma : ℕ) : 1 ≤ cV sigma :=
  one_le_pow₀ (by norm_num)

/-- X ≤ 1, with the Stage1 case split: X ≤ 1/2 when
    sigma < r, X = 1 when sigma = r. -/
theorem cX_cases {r sigma : ℕ} (h : sigma ≤ r) :
    cX r sigma ≤ 1 / 2 ∨ (cX r sigma = 1 ∧ 1 ≤ cV sigma) := by
  by_cases hlt : sigma < r
  · left
    unfold cX
    have h1 : 1 ≤ r - sigma := by omega
    calc (1 / 2 : ℝ) ^ (r - sigma)
        ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) h1
      _ = 1 / 2 := by norm_num
  · right
    have heq : sigma = r := by omega
    refine ⟨?_, cV_ge_one sigma⟩
    unfold cX
    rw [heq]
    simp

/-- Theta bound: delta ≥ 1 gives Y ≤ 1/2 < 1. -/
theorem cY_le_half {sigma delta : ℕ} (h : 1 ≤ delta) :
    cY sigma delta ≤ 1 / 2 := by
  unfold cY
  have h1 : 1 ≤ sigma + delta := by omega
  calc (1 / 2 : ℝ) ^ (sigma + delta)
      ≤ (1 / 2 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) h1
    _ = 1 / 2 := by norm_num

/-- Product identity: Y * U * V * X = 3^k * (1/2)^(k+r+delta),
    independent of sigma (step 1 key). -/
theorem product_eq {r k sigma delta : ℕ}
    (hr : sigma ≤ r) (hk : sigma ≤ k) :
    cY sigma delta * cU k sigma * cV sigma * cX r sigma
      = 3 ^ k * (1 / 2) ^ (k + r + delta) := by
  unfold cY cU cV cX
  have h1 : (1 / 2 : ℝ) ^ (sigma + delta)
        * (1 / 2) ^ (r - sigma)
      = (1 / 2) ^ (r + delta) := by
    rw [← pow_add]
    congr 1
    omega
  have h2 : (3 / 2 : ℝ) ^ (k - sigma) * (3 / 2) ^ sigma
      = (3 / 2) ^ k := by
    rw [← pow_add]
    congr 1
    omega
  have h3 : (1 / 2 : ℝ) ^ (sigma + delta)
        * (3 / 2) ^ (k - sigma) * (3 / 2) ^ sigma
        * (1 / 2) ^ (r - sigma)
      = ((1 / 2) ^ (sigma + delta) * (1 / 2) ^ (r - sigma))
        * ((3 / 2) ^ (k - sigma) * (3 / 2) ^ sigma) := by
    ring
  have h4 : (3 : ℝ) ^ k * (1 / 2) ^ k = (3 / 2) ^ k := by
    rw [← mul_pow]
    congr 1
    norm_num
  rw [h3, h1, h2, show k + r + delta = k + (r + delta) by omega,
    pow_add (1 / 2 : ℝ) k (r + delta), ← h4]
  ring

/-- Halving Y at delta+1: cY sigma (delta+1) = cY sigma delta / 2,
    matching Stage1 increments at Y/2. -/
theorem cY_succ (sigma delta : ℕ) :
    cY sigma (delta + 1) = cY sigma delta / 2 := by
  unfold cY
  rw [show sigma + (delta + 1) = (sigma + delta) + 1 by omega,
    pow_succ]
  ring

end CollatzConjecture.QBWInclusionConcrete
