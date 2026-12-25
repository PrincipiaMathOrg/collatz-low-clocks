import Mathlib

/-! B17 58-strata uniform certificate: abstract affine core
(delegate lean-0fa526f775e4; source thinking-d n-7ec91daf1c).
First file for this delegate (lean-h): finite 58-low table +
arm_category identification remain to be added in following files /
coordinated with lean-1e1c71772646 (lean-g prep); do not cite the
58-strata claim from this file alone.

What is here: the three abstract steps of the paper proof.
(1) Residue invariance: an affine quantity whose slope is divisible
    by `k` has constant residue mod `k` (parity for the forward
    iterates `a_i`, `i <= 26`, slope even; mod 3 for the backward
    iterates `u_k`, slope divisible by 3).
(2) Backward child step preserves affinity: if `3 * x + 1 = 2^(f+1) * u`
    at `t = 0` and `u` is affine in `t` with slope divisible by 3,
    then `x` affine with slope `2^(f+1) * (slope_u / 3)` satisfies
    the same child relation for all `t`.
(3) Affine ratio bound: `(a + b * t) / (c + d * t) <= max (a / c) (b / d)`
    for `t >= 0`, `c, d > 0` -- this is step (3) of n-7ec91daf1c with
    `a = C * u_d(0)`, `b = C * slope(u_d)`, `c = B(0)`, `d = slope(B)`,
    and `b / d = L = C * 2^(F-j-19) * 3^(5+o_j-d)`.

Guards: no arm_category / c1 identification, no finite table, and no
58-strata claim is proved here; those are explicit remaining inputs. -/

namespace B17StrataAffine

/-- (1) Residue invariance of an affine quantity with slope divisible
by `k`. -/
theorem affine_mod_eq {a s k t : ℕ} (hk : k ∣ s) :
    (a + s * t) % k = a % k := by
  obtain ⟨s', rfl⟩ := hk
  rw [show k * s' * t = k * (s' * t) by ring, Nat.add_mul_mod_self_left]

/-- Forward parity invariance: even slope. -/
theorem affine_parity_eq {a s t : ℕ} (hs : Even s) :
    (a + s * t) % 2 = a % 2 := by
  obtain ⟨r, hr⟩ := hs
  exact affine_mod_eq ⟨r, by omega⟩

/-- Backward mod-3 invariance: slope divisible by 3. -/
theorem affine_mod3_eq {a s t : ℕ} (hs : 3 ∣ s) :
    (a + s * t) % 3 = a % 3 :=
  affine_mod_eq hs

/-- (2) Backward child step: `3 * x + 1 = 2^(f+1) * u` is preserved
for all `t` when `u` is affine with slope `3 * s'` and `x` is affine
with slope `2^(f+1) * s'`. -/
theorem child_affine {x0 u0 s' f t : ℕ}
    (h0 : 3 * x0 + 1 = 2 ^ (f + 1) * u0) :
    3 * (x0 + 2 ^ (f + 1) * s' * t) + 1
      = 2 ^ (f + 1) * (u0 + 3 * s' * t) := by
  linear_combination h0

/-- (3) Affine ratio bound, the uniform-in-`t` step. -/
theorem affine_ratio_le_max {a b c d t : ℝ}
    (hc : 0 < c) (hd : 0 < d) (ht : 0 ≤ t) :
    (a + b * t) / (c + d * t) ≤ max (a / c) (b / d) := by
  set M := max (a / c) (b / d) with hM
  have h1 : a ≤ M * c := by
    have h := le_max_left (a / c) (b / d)
    rw [div_le_iff₀ hc] at h
    linarith [h]
  have h2 : b ≤ M * d := by
    have h := le_max_right (a / c) (b / d)
    rw [div_le_iff₀ hd] at h
    linarith [h]
  rw [div_le_iff₀ (by positivity : (0:ℝ) < c + d * t)]
  have hbt : b * t ≤ M * d * t :=
    mul_le_mul_of_nonneg_right h2 ht
  linarith [h1, hbt]

/-- Corollary in certificate form: if both the intercept ratio and the
slope ratio (the limit `L`) are `< 4`, the ratio is `< 4` for all
`t >= 0`. -/
theorem affine_ratio_lt_four {a b c d t : ℝ}
    (hc : 0 < c) (hd : 0 < d) (ht : 0 ≤ t)
    (h0 : a / c < 4) (hL : b / d < 4) :
    (a + b * t) / (c + d * t) < 4 :=
  lt_of_le_of_lt (affine_ratio_le_max hc hd ht) (max_lt h0 hL)

/-- Worst table limit (lows 37/44/101/108/165/172: j=24, o=12, d=1,
F=1): `L = 393218 * 3^16 / 2^42 < 4`, exact. -/
theorem worst_limit_lt_four :
    (393218 : ℚ) * 3 ^ 16 / 2 ^ 42 < 4 := by
  norm_num

/-- c2 low76 limit (j=27, o'=11, d=1, F=1):
`L' = 393218 * 3^17 / 2^45 < 4` (bound 1.443261130). -/
theorem c2_low76_limit_lt_four :
    (393218 : ℚ) * 3 ^ 17 / 2 ^ 45 < 4 := by
  norm_num

end B17StrataAffine
