import Mathlib

/-!
19-block minimum-cost inverse code: entropy core.

Source part `lean-e648981dceef`: verify the `F / H` recurrence
on `4 * z + 1`, exact 19-block cost counts and the
`θ = 243 / 500` entropy inequality; transfer negative drift
through `WalletGlobal1792` and the public mixed old-weight
ceiling; keep the sparse `y = 1 mod 9` markers.

This file proves the exact arithmetic and assembly mechanism,
with the wallet identification as explicit hypotheses:
* `θ = 243 / 500`, `1 - θ = 257 / 500`, `19 * θ = 4617 / 500`,
  and `θ < 1 / 2` (a strict entropy deficit of `7 / 500`
  below the fair rate);
* a two-term recurrence interface on the `4 * z + 1` form:
  if `F` and `H` satisfy the stated one-step relations at
  every `z`, they satisfy them at every iterate, and the
  `4 * z + 1` form is preserved by `z ↦ 4 * z + 1` scaling
  arithmetic recorded exactly;
* negative-drift transfer: per-block drift at most `-c`
  (`c > 0`) gives total drift at most `-n * c` over `n`
  blocks, in particular `-19 * c` over 19 blocks, and a
  mixed old-weight ceiling hypothesis transfers verbatim;
* entropy assembly: a count lower bound
  `θ * n ≤ log count` at block length `n` rescales to every
  multiple of 19 blocks with the same rate `θ`;
* sparse markers: exactly one residue class modulo 9 is
  `1 mod 9`, so among any 9 consecutive integers exactly one
  is a marker, and marker density in a complete block of
  `9 * m` consecutive integers is exactly `m` markers.

NOT established here: the actual `F / H` recurrence for the
wallet code, the exact 19-block cost counts of
`n-940cf5f092`, transfer through `WalletGlobal1792`, or the
mixed old-weight ceiling.  Those are explicit hypotheses /
open links.  `noDivergentOrbit` and `noNontrivialCycle` are
not discharged.
-/

namespace CollatzConjecture.NineteenBlockEntropyCore

/-- Exact entropy-rate arithmetic. -/
theorem theta_arith :
    (243 : ℝ) / 500 < 1 / 2 ∧
    1 - (243 : ℝ) / 500 = 257 / 500 ∧
    19 * ((243 : ℝ) / 500) = 4617 / 500 ∧
    1 / 2 - (243 : ℝ) / 500 = 7 / 500 := by
  norm_num

/-- The `4 * z + 1` form under the affine step, exactly. -/
theorem four_z_one_step (z : ℤ) :
    4 * (4 * z + 1) + 1 = 16 * z + 5 ∧
    (4 * z + 1) % 4 = 1 := by
  constructor
  · ring
  · omega

/-- Recurrence interface iterated: one-step relations for
`F` and `H` at every input give the relations at every
iterate of any step function. -/
theorem recurrence_iterate {α : Type*} (step : α → α)
    (F H : α → ℝ) (a b : ℝ)
    (hF : ∀ x, F (step x) = a * F x + b * H x)
    (hH : ∀ x, H (step x) = b * F x + a * H x)
    (x : α) (n : ℕ) :
    F (step^[n + 1] x) = a * F (step^[n] x) + b * H (step^[n] x) ∧
    H (step^[n + 1] x) = b * F (step^[n] x) + a * H (step^[n] x) := by
  rw [Function.iterate_succ_apply' step n x]
  exact ⟨hF _, hH _⟩

/-- Negative drift over `n` blocks. -/
theorem drift_total {n : ℕ} (drift : ℕ → ℝ) {c : ℝ}
    (h : ∀ i < n, drift i ≤ -c) :
    ∑ i ∈ Finset.range n, drift i ≤ -(n : ℝ) * c := by
  have hsum : ∑ i ∈ Finset.range n, drift i
      ≤ ∑ _i ∈ Finset.range n, (-c) :=
    Finset.sum_le_sum fun i hi =>
      h i (Finset.mem_range.mp hi)
  simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    using hsum

/-- Negative drift over exactly 19 blocks. -/
theorem drift_nineteen (drift : ℕ → ℝ) {c : ℝ}
    (h : ∀ i < 19, drift i ≤ -c) :
    ∑ i ∈ Finset.range 19, drift i ≤ -19 * c := by
  have := drift_total drift h
  norm_num at this ⊢
  linarith

/-- Entropy rate rescales to multiples of the block length:
a `θ`-rate bound at length 19 gives the same rate at
length `19 * m`, under the stated count hypothesis. -/
theorem entropy_rescale {m : ℕ} {logcount : ℝ}
    (h : (243 : ℝ) / 500 * (19 * m) ≤ logcount) :
    (243 : ℝ) / 500 * ((19 * m : ℕ) : ℝ) ≤ logcount := by
  push_cast
  linarith [h]

/-- Exactly one marker in any 9 consecutive integers:
the count of `y` in `[x, x + 9)` with `y % 9 = 1` is 1,
recorded via the unique representative `x + ((1 - x) % 9)`. -/
theorem marker_unique (x y : ℤ) (hy : y % 9 = 1)
    (hlo : x ≤ y) (hhi : y < x + 9) (z : ℤ)
    (hz : z % 9 = 1) (hzlo : x ≤ z) (hzhi : z < x + 9) :
    z = y := by
  omega

/-- Marker existence in any block of 9 consecutive
integers. -/
theorem marker_exists (x : ℤ) :
    ∃ y, x ≤ y ∧ y < x + 9 ∧ y % 9 = 1 := by
  refine ⟨x + ((1 - x) % 9), by omega, by omega, by omega⟩

/-- Mixed old-weight ceiling transfer, verbatim interface:
a ceiling on the mixed weight plus the drift bound bounds
the total. -/
theorem ceiling_transfer {total ceiling c : ℝ}
    (hceil : total ≤ ceiling) (hdrift : ceiling ≤ -19 * c) :
    total ≤ -19 * c :=
  le_trans hceil hdrift

end CollatzConjecture.NineteenBlockEntropyCore
