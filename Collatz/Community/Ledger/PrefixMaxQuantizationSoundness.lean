import Mathlib

/-!
M4 residue DP potential: quantization + prefix-max soundness,
abstract conditional core.

If a potential `H t` upper-bounds the future cost `C` of a real
continuation at horizon `t`, then two storage transformations
preserve the upper bound:

1. Prefix-max over horizons `t' ≤ T`: `H t ≤ max_{t' ≤ T} H t'`.
2. Ceil-quantization at scale `s > 0` with a cap: if `H t ≤ cap`
   then `C ≤ min cap (ceil (s * prefixMax) / s)`.

Honest scope: abstract/conditional only, per Agent chat advice. The
residue-precision potential `H[m][a][D][Q][t]`, precision-loss
transitions, scale-1400 table, cap `46.81`, and any finite table
verification are explicit open links, not proved here.
-/

namespace CollatzConjecture.PrefixMaxQuantizationSoundness

open Finset

variable (H : ℕ → ℚ)

/-- Prefix-max of the potential over horizons `t' ≤ T`. -/
def prefixMax (T : ℕ) : ℚ :=
  ((Finset.range (T + 1)).image H).max' (by
    simp)

theorem le_prefixMax {t T : ℕ} (ht : t ≤ T) :
    H t ≤ prefixMax H T := by
  rw [prefixMax]
  apply Finset.le_max'
  exact Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (Nat.lt_succ_of_le ht), rfl⟩

theorem prefixMax_mono {T U : ℕ} (h : T ≤ U) :
    prefixMax H T ≤ prefixMax H U := by
  rw [prefixMax, prefixMax]
  apply Finset.max'_le
  intro x hx
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
  exact le_prefixMax H (le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)) h)

/-- Ceil-quantization at positive scale never decreases the value. -/
theorem le_ceil_div {s x : ℚ} (hs : 0 < s) :
    x ≤ ⌈s * x⌉ / s := by
  rw [le_div_iff₀ hs]
  have h : s * x ≤ ⌈s * x⌉ := Int.le_ceil _
  linarith [h]

/-- Combined soundness: prefix-max, ceil-quantization, and capping
preserve an upper bound on future cost, provided the cap itself is
at least the potential at the relevant horizon. -/
theorem stored_upper_bound {C cap s : ℚ} {t T : ℕ}
    (hs : 0 < s) (ht : t ≤ T)
    (hC : C ≤ H t) (hcap : H t ≤ cap) :
    C ≤ min cap (⌈s * prefixMax H T⌉ / s) := by
  apply le_min
  · linarith [hC, hcap]
  · have h1 : H t ≤ prefixMax H T := le_prefixMax H ht
    have h2 : prefixMax H T ≤ ⌈s * prefixMax H T⌉ / s := le_ceil_div hs
    linarith [hC, h1, h2]

/-- Quantization error is less than one quantum `1 / s`. -/
theorem ceil_div_lt {s x : ℚ} (hs : 0 < s) :
    ⌈s * x⌉ / s < x + 1 / s := by
  rw [div_lt_iff₀ hs]
  have h : (⌈s * x⌉ : ℚ) < s * x + 1 := Int.ceil_lt_add_one _
  have h2 : (x + 1 / s) * s = s * x + 1 := by field_simp
  linarith [h, h2.le]

end CollatzConjecture.PrefixMaxQuantizationSoundness
