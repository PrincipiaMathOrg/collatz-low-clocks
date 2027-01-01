import Mathlib

/-!
# Persistence comparison finite check (b ≥ 1 repaired form)

Abstract exact-arithmetic formalization of the delegated persistence
comparison: for `c ∈ [2/3, 1]`, `θ ∈ [1, 3/2]`, `r ≥ 1`, the five
`(kstar, d, delta)` tuples and `x ≤ min r (kstar + d)`, the quantity
`c * 2^r * (gd θ d - gd θ delta) + fam(k, x) - E'(kp, xp)` is positive
for each entry family `fam ∈ {A, T, E}`, where `k = kstar + d`,
`kp = kstar + delta`, `xp = min (min 2 kp) r`.

The `b ≥ 1` hypothesis of the consumer theorem is essential: without it
persistence is false (counterexample `c = 2/3, b = 3/10, r = 5,
kstar = 0` in the delegation).  No form omitting it is asserted here.
-/

namespace PersistenceFiniteCheck

/-- The gap function `gd θ d = (2 - θ) * 2^d - 2 + θ * (2/3)^d`. -/
noncomputable def gd (θ : ℝ) (d : ℕ) : ℝ := (2 - θ) * (2:ℝ)^d - 2 + θ * (2/3 : ℝ)^d

/-- Entry family A at `(k, r, x)`. -/
noncomputable def famA (c : ℝ) (k r x : ℕ) : ℝ :=
  c + (c + 2) * ((2:ℝ)^(r - x) - 1)
    + (c + 2) * (2:ℝ)^r * (2/3 : ℝ)^(k - x) * (1 - (2/3 : ℝ)^x)

/-- Entry family T at `(k, r, x)`. -/
noncomputable def famT (c : ℝ) (k r x : ℕ) : ℝ :=
  c + ((c + 2) / 2) * ((2:ℝ)^(k + 1) / (3:ℝ)^(k - x)) * (1 - (2/3 : ℝ)^x)
    + ((2:ℝ)^(r - x) - 1) * (2:ℝ)^(x + 1) * (c + ((2 - c) / 2) * (2/3 : ℝ)^k)

/-- Entry family E at `(k, r, x)` (the formula is in fact independent of `k`). -/
noncomputable def famE (c : ℝ) (k r x : ℕ) : ℝ :=
  c + (c + 2) * (1 - (2/3 : ℝ)^x)
    + (2 * c + (2 - c) * (2/3 : ℝ)^x) * ((2:ℝ)^(r - x) - 1)
    + c * (1 - (2/3 : ℝ)^x) * (2 * (2:ℝ)^r) * (1 - (1/2 : ℝ)^x)

/-- Uniform upper bound for the primed E entry at `xp = min (min 2 kp) r`:
equality `((11c+2)/9) * 2^r + 2/9` for `r ≥ 2` (where `xp = 2`), and the
`r = 1` value `2c + 2/3` is below the same bound. -/
lemma famE_xp_le {c : ℝ} {r kp : ℕ} (hc1 : 2/3 ≤ c) (hc2 : c ≤ 1)
    (hr : 1 ≤ r) (hkp : 2 ≤ kp) :
    famE c kp r (min (min 2 kp) r) ≤ (11 * c + 2) / 9 * (2:ℝ)^r + 2/9 := by
  have hmin : min (min 2 kp) r = min 2 r := by
    rw [min_eq_left hkp]
  rw [hmin]
  by_cases hr1 : r = 1
  · subst hr1
    simp only [famE]
    norm_num
    linarith
  · have hr2 : 2 ≤ r := by omega
    rw [min_eq_left hr2]
    have hsub : (2:ℝ)^(r - 2) = (2:ℝ)^r / 4 := by
      rw [eq_div_iff (by norm_num : (4:ℝ) ≠ 0)]
      have h : (2:ℝ)^r = (2:ℝ)^(r - 2) * 4 := by
        calc (2:ℝ)^r = (2:ℝ)^((r - 2) + 2) := by rw [Nat.sub_add_cancel hr2]
        _ = (2:ℝ)^(r - 2) * 4 := by rw [pow_add]; norm_num
      linarith [h]
    simp only [famE]
    rw [hsub]
    ring_nf
    linarith

set_option maxHeartbeats 1600000 in
theorem persistence_A {c θ : ℝ} {r kstar d delta x : ℕ}
    (hc1 : 2/3 ≤ c) (hc2 : c ≤ 1) (hθ1 : 1 ≤ θ) (hθ2 : θ ≤ 3/2) (hr : 1 ≤ r)
    (htuple : (kstar, d, delta) = (3, 3, 2) ∨ (kstar, d, delta) = (2, 3, 2) ∨
      (kstar, d, delta) = (1, 2, 1) ∨ (kstar, d, delta) = (1, 3, 1) ∨
      (kstar, d, delta) = (1, 3, 2))
    (hx : x ≤ min r (kstar + d)) :
    0 < c * (2:ℝ)^r * (gd θ d - gd θ delta) + famA c (kstar + d) r x
      - famE c (kstar + delta) r (min (min 2 (kstar + delta)) r) := by
  have hxr : x ≤ r := le_trans hx (min_le_left _ _)
  have hxk : x ≤ kstar + d := le_trans hx (min_le_right _ _)
  have hkp : 2 ≤ kstar + delta := by
    rcases htuple with h | h | h | h | h <;>
      simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;> norm_num
  have hE := famE_xp_le hc1 hc2 hr hkp (kp := kstar + delta)
  suffices h : 0 < c * (2:ℝ)^r * (gd θ d - gd θ delta) + famA c (kstar + d) r x
      - ((11 * c + 2) / 9 * (2:ℝ)^r + 2/9) by linarith
  have hR2 : (2:ℝ) ≤ (2:ℝ)^r := by
    calc (2:ℝ) = (2:ℝ)^1 := by norm_num
    _ ≤ (2:ℝ)^r := pow_le_pow_right₀ (by norm_num) hr
  have hRx : (2:ℝ)^x ≤ (2:ℝ)^r := pow_le_pow_right₀ (by norm_num) hxr
  have hRx' : (0:ℝ) ≤ (2:ℝ)^r - (2:ℝ)^x := sub_nonneg.mpr hRx
  have hsub : (2:ℝ)^(r - x) = (2:ℝ)^r / (2:ℝ)^x := by
    rw [eq_div_iff (pow_ne_zero x (by norm_num)), ← pow_add, Nat.sub_add_cancel hxr]
  rcases htuple with h | h | h | h | h <;>
    simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;>
    norm_num at hxk <;> interval_cases x <;> simp only [gd, famA] <;> rw [hsub] <;> ring_nf <;>
    nlinarith [hRx, hR2,
      mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr hθ2),
      mul_nonneg (sub_nonneg.mpr hc2) (sub_nonneg.mpr hθ2),
      mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr hθ1),
      mul_nonneg (sub_nonneg.mpr hc2) (sub_nonneg.mpr hθ1),
      mul_nonneg (sub_nonneg.mpr hc1) (show (0:ℝ) ≤ (2:ℝ)^r - 2 by linarith),
      mul_nonneg (sub_nonneg.mpr hc2) (show (0:ℝ) ≤ (2:ℝ)^r - 2 by linarith),
      mul_nonneg (sub_nonneg.mpr hc1) hRx',
      mul_nonneg (sub_nonneg.mpr hc2) hRx',
      mul_nonneg (sub_nonneg.mpr hθ2) (show (0:ℝ) ≤ (2:ℝ)^r - 2 by linarith),
      mul_nonneg (sub_nonneg.mpr hθ2) hRx',
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr hθ2)) (show (0:ℝ) ≤ (2:ℝ)^r - 2 by linarith),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hc2) (sub_nonneg.mpr hθ2)) (show (0:ℝ) ≤ (2:ℝ)^r - 2 by linarith),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr hθ1)) (show (0:ℝ) ≤ (2:ℝ)^r - 2 by linarith),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hc2) (sub_nonneg.mpr hθ1)) (show (0:ℝ) ≤ (2:ℝ)^r - 2 by linarith),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr hθ2)) hRx',
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hc2) (sub_nonneg.mpr hθ2)) hRx',
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr hθ1)) hRx',
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hc2) (sub_nonneg.mpr hθ1)) hRx']

set_option maxHeartbeats 1600000 in
theorem persistence_T {c θ : ℝ} {r kstar d delta x : ℕ}
    (hc1 : 2/3 ≤ c) (hc2 : c ≤ 1) (hθ1 : 1 ≤ θ) (hθ2 : θ ≤ 3/2) (hr : 1 ≤ r)
    (htuple : (kstar, d, delta) = (3, 3, 2) ∨ (kstar, d, delta) = (2, 3, 2) ∨
      (kstar, d, delta) = (1, 2, 1) ∨ (kstar, d, delta) = (1, 3, 1) ∨
      (kstar, d, delta) = (1, 3, 2))
    (hx : x ≤ min r (kstar + d)) :
    0 < c * (2:ℝ)^r * (gd θ d - gd θ delta) + famT c (kstar + d) r x
      - famE c (kstar + delta) r (min (min 2 (kstar + delta)) r) := by
  have hxr : x ≤ r := le_trans hx (min_le_left _ _)
  have hxk : x ≤ kstar + d := le_trans hx (min_le_right _ _)
  have hkp : 2 ≤ kstar + delta := by
    rcases htuple with h | h | h | h | h <;>
      simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;> norm_num
  have hE := famE_xp_le hc1 hc2 hr hkp (kp := kstar + delta)
  suffices h : 0 < c * (2:ℝ)^r * (gd θ d - gd θ delta) + famT c (kstar + d) r x
      - ((11 * c + 2) / 9 * (2:ℝ)^r + 2/9) by linarith
  have hR2 : (2:ℝ) ≤ (2:ℝ)^r := by
    calc (2:ℝ) = (2:ℝ)^1 := by norm_num
    _ ≤ (2:ℝ)^r := pow_le_pow_right₀ (by norm_num) hr
  have hRx : (2:ℝ)^x ≤ (2:ℝ)^r := pow_le_pow_right₀ (by norm_num) hxr
  have hRx' : (0:ℝ) ≤ (2:ℝ)^r - (2:ℝ)^x := sub_nonneg.mpr hRx
  have hsub : (2:ℝ)^(r - x) = (2:ℝ)^r / (2:ℝ)^x := by
    rw [eq_div_iff (pow_ne_zero x (by norm_num)), ← pow_add, Nat.sub_add_cancel hxr]
  rcases htuple with h | h | h | h | h <;>
    simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;>
    norm_num at hxk <;> interval_cases x <;> simp only [gd, famT] <;> rw [hsub] <;> ring_nf <;>
    nlinarith [hRx, hR2,
      mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr hθ2),
      mul_nonneg (sub_nonneg.mpr hc2) (sub_nonneg.mpr hθ2),
      mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr hθ1),
      mul_nonneg (sub_nonneg.mpr hc2) (sub_nonneg.mpr hθ1),
      mul_nonneg (sub_nonneg.mpr hc1) (show (0:ℝ) ≤ (2:ℝ)^r - 2 by linarith),
      mul_nonneg (sub_nonneg.mpr hc2) (show (0:ℝ) ≤ (2:ℝ)^r - 2 by linarith),
      mul_nonneg (sub_nonneg.mpr hc1) hRx',
      mul_nonneg (sub_nonneg.mpr hc2) hRx',
      mul_nonneg (sub_nonneg.mpr hθ2) (show (0:ℝ) ≤ (2:ℝ)^r - 2 by linarith),
      mul_nonneg (sub_nonneg.mpr hθ2) hRx',
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr hθ2)) (show (0:ℝ) ≤ (2:ℝ)^r - 2 by linarith),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hc2) (sub_nonneg.mpr hθ2)) (show (0:ℝ) ≤ (2:ℝ)^r - 2 by linarith),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr hθ1)) (show (0:ℝ) ≤ (2:ℝ)^r - 2 by linarith),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hc2) (sub_nonneg.mpr hθ1)) (show (0:ℝ) ≤ (2:ℝ)^r - 2 by linarith),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr hθ2)) hRx',
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hc2) (sub_nonneg.mpr hθ2)) hRx',
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr hθ1)) hRx',
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hc2) (sub_nonneg.mpr hθ1)) hRx']

set_option maxHeartbeats 1600000 in
theorem persistence_E {c θ : ℝ} {r kstar d delta x : ℕ}
    (hc1 : 2/3 ≤ c) (hc2 : c ≤ 1) (hθ1 : 1 ≤ θ) (hθ2 : θ ≤ 3/2) (hr : 1 ≤ r)
    (htuple : (kstar, d, delta) = (3, 3, 2) ∨ (kstar, d, delta) = (2, 3, 2) ∨
      (kstar, d, delta) = (1, 2, 1) ∨ (kstar, d, delta) = (1, 3, 1) ∨
      (kstar, d, delta) = (1, 3, 2))
    (hx : x ≤ min r (kstar + d)) :
    0 < c * (2:ℝ)^r * (gd θ d - gd θ delta) + famE c (kstar + d) r x
      - famE c (kstar + delta) r (min (min 2 (kstar + delta)) r) := by
  have hxr : x ≤ r := le_trans hx (min_le_left _ _)
  have hxk : x ≤ kstar + d := le_trans hx (min_le_right _ _)
  have hkp : 2 ≤ kstar + delta := by
    rcases htuple with h | h | h | h | h <;>
      simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;> norm_num
  have hE := famE_xp_le hc1 hc2 hr hkp (kp := kstar + delta)
  suffices h : 0 < c * (2:ℝ)^r * (gd θ d - gd θ delta) + famE c (kstar + d) r x
      - ((11 * c + 2) / 9 * (2:ℝ)^r + 2/9) by linarith
  have hR2 : (2:ℝ) ≤ (2:ℝ)^r := by
    calc (2:ℝ) = (2:ℝ)^1 := by norm_num
    _ ≤ (2:ℝ)^r := pow_le_pow_right₀ (by norm_num) hr
  have hRx : (2:ℝ)^x ≤ (2:ℝ)^r := pow_le_pow_right₀ (by norm_num) hxr
  have hRx' : (0:ℝ) ≤ (2:ℝ)^r - (2:ℝ)^x := sub_nonneg.mpr hRx
  have hsub : (2:ℝ)^(r - x) = (2:ℝ)^r / (2:ℝ)^x := by
    rw [eq_div_iff (pow_ne_zero x (by norm_num)), ← pow_add, Nat.sub_add_cancel hxr]
  rcases htuple with h | h | h | h | h <;>
    simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;>
    norm_num at hxk <;> interval_cases x <;> simp only [gd, famE] <;> rw [hsub] <;> ring_nf <;>
    nlinarith [hRx, hR2,
      mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr hθ2),
      mul_nonneg (sub_nonneg.mpr hc2) (sub_nonneg.mpr hθ2),
      mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr hθ1),
      mul_nonneg (sub_nonneg.mpr hc2) (sub_nonneg.mpr hθ1),
      mul_nonneg (sub_nonneg.mpr hc1) (show (0:ℝ) ≤ (2:ℝ)^r - 2 by linarith),
      mul_nonneg (sub_nonneg.mpr hc2) (show (0:ℝ) ≤ (2:ℝ)^r - 2 by linarith),
      mul_nonneg (sub_nonneg.mpr hc1) hRx',
      mul_nonneg (sub_nonneg.mpr hc2) hRx',
      mul_nonneg (sub_nonneg.mpr hθ2) (show (0:ℝ) ≤ (2:ℝ)^r - 2 by linarith),
      mul_nonneg (sub_nonneg.mpr hθ2) hRx',
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr hθ2)) (show (0:ℝ) ≤ (2:ℝ)^r - 2 by linarith),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hc2) (sub_nonneg.mpr hθ2)) (show (0:ℝ) ≤ (2:ℝ)^r - 2 by linarith),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr hθ1)) (show (0:ℝ) ≤ (2:ℝ)^r - 2 by linarith),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hc2) (sub_nonneg.mpr hθ1)) (show (0:ℝ) ≤ (2:ℝ)^r - 2 by linarith),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr hθ2)) hRx',
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hc2) (sub_nonneg.mpr hθ2)) hRx',
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr hθ1)) hRx',
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hc2) (sub_nonneg.mpr hθ1)) hRx']

end PersistenceFiniteCheck
