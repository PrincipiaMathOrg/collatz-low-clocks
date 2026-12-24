import Mathlib
import Collatz.Community.Ledger.FPrimeTelescoping
import Collatz.Community.Ledger.F34FloorIdentities

set_option maxRecDepth 10000
set_option maxHeartbeats 400000

/-!
# Residual vanishing at min-slack at least 3, and the witness floor

Source: thinking-c note `n-ea01c0cc7c` section 1 (the residual
phase-averaging obstruction), with the finite-tree definitions of
`n-d35e69119d` as landed in `F34FloorIdentities`
(`cap3_eq_F3_add_residuals`, `cap4_eq_F4_add_residuals`).

Two statements are formalized.

1. **Residual vanishing.** In a 4-step block, write
   `bmin p L = floor (p * L) + 1` and
   `dInc p L t = bmin p (L + t) - bmin p L`.
   For `0 <= p <= 3 / 4` and `t <= 4`, `dInc p L t <= 3`
   (`dInc_le_three`).  A child at differ-layer `db i <= 3` can be
   pruned (resp. exit) only if `sa i + oa i < dInc p L (db i + 1)`
   or the `h`-side analogue, where `sa, sh` are the initial slacks
   and `oa, oh >= 0` the accumulated odd counts; this pruning rule
   is an explicit hypothesis.  Hence if `min (sa i) (sh i) >= 3`
   at every node, every pruned and exit weight at layers `0, 2, 3`
   is zero, the residuals
   `R3 = cap3 loss - F3` and `R4 = cap4 loss - F4` vanish, and
   `cap3 loss = F3`, `cap4 loss = F4`
   (`residual3_eq_zero_of_min_slack`, `residual4_eq_zero_of_min_slack`,
   `cap3_eq_F3_of_min_slack`, `cap4_eq_F4_of_min_slack`).

2. **Witness floor, with a correction.** For `p = log_3 2` the
   delegated claim `Lambda >= 0.282729` at `g = 0, v = 0`,
   `sa = sh = 3`, `m` in `(3 + p, 4 + p]` is a six-decimal
   round-up and is false as stated: `Lambda` is decreasing in `m`,
   so its minimum on the interval is the endpoint value
   `5 * (2 * p - 1) / (4 + p) = 0.28272887... < 0.282729`.
   What is proved here is the corrected floor
   `Lambda >= 2827 / 10000 = 0.2827`
   (`lfZero_witness_floor`), from the exact rational bounds
   `253 / 401 <= p <= 631 / 1000` (`pLog_lower`, `pLog_upper`,
   via `3 ^ 253 <= 2 ^ 401` and `2 ^ 1000 <= 3 ^ 631`), together
   with the combined corollary that under the vanishing hypotheses
   plus `Lambda <= S1`, `gain12 >= 0`, `S3 >= 0` one gets
   `2827 / 10000 <= cap3 loss` with `R3 = 0`
   (`cap3_witness_floor_of_min_slack`).

Not claimed: pushforward realizability of the witness law,
persistence of `F'` or `Lambda` over restarts, census values,
S cover / StepOnS, pointwise `Q(B)`, callbacks, ChartAsk.
No axioms beyond the standard ones, no `sorry`.
-/

namespace CollatzConjecture.ResidualVanishing

open CollatzConjecture.FPrimeTelescoping
open CollatzConjecture.F34FloorIdentities

variable {ι : Type*}

/-- `p = log_3 2`. -/
noncomputable def pLog : ℝ := Real.logb 3 2

/-- `bmin[L] = floor (p * L) + 1` (integer form). -/
noncomputable def bminOf (p : ℝ) (L : ℕ) : ℤ := ⌊p * (L : ℝ)⌋ + 1

/-- The `bmin` increment over `t` steps: `d_t` of `n-ea01c0cc7c`. -/
noncomputable def dIncOf (p : ℝ) (L t : ℕ) : ℤ := bminOf p (L + t) - bminOf p L

/-- Over a block of at most 4 steps the `bmin` increment is at
most 3, for any `0 <= p <= 3 / 4` (in particular `p = log_3 2`). -/
theorem dInc_le_three {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 3 / 4)
    (L : ℕ) {t : ℕ} (ht : t ≤ 4) : dIncOf p L t ≤ 3 := by
  have hpt : p * (t : ℝ) ≤ 3 := by
    have ht' : (t : ℝ) ≤ 4 := by exact_mod_cast ht
    calc p * (t : ℝ) ≤ (3 / 4) * 4 :=
          mul_le_mul hp ht' (by positivity) (by norm_num)
      _ = 3 := by norm_num
  have hle : p * ((L + t : ℕ) : ℝ) ≤ p * (L : ℝ) + 3 := by
    push_cast
    have : p * ((L : ℝ) + (t : ℝ)) = p * (L : ℝ) + p * (t : ℝ) := by ring
    rw [this]
    linarith
  have h1 : (⌊p * ((L + t : ℕ) : ℝ)⌋ : ℝ) ≤ p * (L : ℝ) + 3 :=
    le_trans (Int.floor_le _) hle
  have h2 : p * (L : ℝ) < (⌊p * (L : ℝ)⌋ : ℝ) + 1 :=
    Int.lt_floor_add_one _
  have h3 : (⌊p * ((L + t : ℕ) : ℝ)⌋ : ℝ)
      < (⌊p * (L : ℝ)⌋ : ℝ) + 4 := by linarith
  have h4 : ⌊p * ((L + t : ℕ) : ℝ)⌋ < ⌊p * (L : ℝ)⌋ + 4 := by
    exact_mod_cast h3
  unfold dIncOf bminOf
  omega

/-- Exact rational lower bound `253 / 401 <= log_3 2`, from
`3 ^ 253 <= 2 ^ 401` (checked by `decide`). -/
theorem pLog_lower : (253 : ℝ) / 401 ≤ pLog := by
  by_contra h
  push_neg at h
  have hlt : (3 : ℝ) ^ pLog < (3 : ℝ) ^ ((253 : ℝ) / 401) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h
  rw [pLog, Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)] at hlt
  have hpow : (2 : ℝ) ^ 401 < ((3 : ℝ) ^ ((253 : ℝ) / 401)) ^ 401 :=
    pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
  have hrw : ((3 : ℝ) ^ ((253 : ℝ) / 401)) ^ 401 = (3 : ℝ) ^ 253 := by
    rw [← Real.rpow_natCast ((3 : ℝ) ^ ((253 : ℝ) / 401)) 401,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  rw [hrw] at hpow
  have hdec : (3 : ℕ) ^ 253 ≤ 2 ^ 401 := by decide
  have hcast : (3 : ℝ) ^ 253 ≤ (2 : ℝ) ^ 401 := by exact_mod_cast hdec
  exact (not_lt.mpr hcast) hpow

/-- Exact rational upper bound `log_3 2 <= 631 / 1000`, from
`2 ^ 1000 <= 3 ^ 631` (checked by `decide`). -/
theorem pLog_upper : pLog ≤ (631 : ℝ) / 1000 := by
  by_contra h
  push_neg at h
  have hlt : (3 : ℝ) ^ ((631 : ℝ) / 1000) < (3 : ℝ) ^ pLog :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h
  rw [pLog, Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)] at hlt
  have hpow : ((3 : ℝ) ^ ((631 : ℝ) / 1000)) ^ 1000 < (2 : ℝ) ^ 1000 :=
    pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
  have hrw : ((3 : ℝ) ^ ((631 : ℝ) / 1000)) ^ 1000 = (3 : ℝ) ^ 631 := by
    rw [← Real.rpow_natCast ((3 : ℝ) ^ ((631 : ℝ) / 1000)) 1000,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  rw [hrw] at hpow
  have hdec : (2 : ℕ) ^ 1000 ≤ 3 ^ 631 := by decide
  have hcast : (2 : ℝ) ^ 1000 ≤ (3 : ℝ) ^ 631 := by exact_mod_cast hdec
  exact (not_lt.mpr hcast) hpow

/-- The `R3` residual: `cap3 loss - F3`. -/
noncomputable def residual3 (nodes : Finset ι) (L s : ι → ℝ) (db : ι → ℕ)
    (P : ι → Prop) [DecidablePred P] : ℝ :=
  capLoss nodes L db 3 - F3 nodes L s db P

/-- The `R4` residual: `cap4 loss - F4`. -/
noncomputable def residual4 (nodes : Finset ι) (L s : ι → ℝ) (db : ι → ℕ)
    (P : ι → Prop) [DecidablePred P] : ℝ :=
  capLoss nodes L db 4 - F4 nodes L s db P

/-- Core vanishing: under the explicit pruning/exit rule and
`min (sa i) (sh i) >= 3` at every node, all pruned and exit
weights at differ-layers `0, 2, 3` are zero.  The rule says a
nonzero pruned (resp. exit) weight at layer `db i <= 3` forces
`sa i + oa i < dIncOf p L0 (db i + 1)` or the `h`-side analogue,
with `oa, oh` the accumulated odd counts. -/
theorem pruned_exit_eq_zero_of_min_slack {nodes : Finset ι}
    {pr ex : ι → ℝ} {db sa sh oa oh : ι → ℕ} {p : ℝ} {L0 : ℕ}
    (hp0 : 0 ≤ p) (hp : p ≤ 3 / 4)
    (hslack : ∀ i ∈ nodes, 3 ≤ sa i ∧ 3 ≤ sh i)
    (hprune : ∀ i ∈ nodes, db i ≤ 3 → pr i ≠ 0 →
      ((sa i + oa i : ℕ) : ℤ) < dIncOf p L0 (db i + 1)
        ∨ ((sh i + oh i : ℕ) : ℤ) < dIncOf p L0 (db i + 1))
    (hexit : ∀ i ∈ nodes, db i ≤ 3 → ex i ≠ 0 →
      ((sa i + oa i : ℕ) : ℤ) < dIncOf p L0 (db i + 1)
        ∨ ((sh i + oh i : ℕ) : ℤ) < dIncOf p L0 (db i + 1)) :
    (∀ k ∈ ({0, 2, 3} : Finset ℕ), prunedSum nodes pr db k = 0)
      ∧ (∀ k ∈ ({0, 2, 3} : Finset ℕ), exitSum nodes ex db k = 0) := by
  have hzero : ∀ (w : ι → ℝ),
      (∀ i ∈ nodes, db i ≤ 3 → w i ≠ 0 →
        ((sa i + oa i : ℕ) : ℤ) < dIncOf p L0 (db i + 1)
          ∨ ((sh i + oh i : ℕ) : ℤ) < dIncOf p L0 (db i + 1)) →
      ∀ i ∈ nodes, db i ≤ 3 → w i = 0 := by
    intro w hw i hi hdb
    by_contra hne
    have hd : dIncOf p L0 (db i + 1) ≤ 3 :=
      dInc_le_three hp0 hp L0 (by omega)
    have hsa : (3 : ℤ) ≤ ((sa i + oa i : ℕ) : ℤ) := by
      have h := (hslack i hi).1
      exact_mod_cast Nat.le_add_right_of_le h
    have hsh : (3 : ℤ) ≤ ((sh i + oh i : ℕ) : ℤ) := by
      have h := (hslack i hi).2
      exact_mod_cast Nat.le_add_right_of_le h
    rcases hw i hi hdb hne with h | h <;> omega
  constructor
  · intro k hk
    rw [prunedSum]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' := Finset.mem_filter.mp hi
    refine hzero pr hprune i hi'.1 ?_
    fin_cases hk <;> omega
  · intro k hk
    rw [exitSum]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' := Finset.mem_filter.mp hi
    refine hzero ex hexit i hi'.1 ?_
    fin_cases hk <;> omega

/-- `cap3 loss = F3` when `min (sa, sh) >= 3` everywhere: every
pruned/exit term in the landed residual identity vanishes. -/
theorem cap3_eq_F3_of_min_slack {nodes : Finset ι}
    {L s pr ex : ι → ℝ} {db sa sh oa oh : ι → ℕ} {p : ℝ} {L0 : ℕ}
    {P : ι → Prop} [DecidablePred P]
    (hp0 : 0 ≤ p) (hp : p ≤ 3 / 4)
    (hdecomp : ∀ i ∈ nodes,
      L i = (if P i then s i else 0) + pr i + ex i)
    (hslack : ∀ i ∈ nodes, 3 ≤ sa i ∧ 3 ≤ sh i)
    (hprune : ∀ i ∈ nodes, db i ≤ 3 → pr i ≠ 0 →
      ((sa i + oa i : ℕ) : ℤ) < dIncOf p L0 (db i + 1)
        ∨ ((sh i + oh i : ℕ) : ℤ) < dIncOf p L0 (db i + 1))
    (hexit : ∀ i ∈ nodes, db i ≤ 3 → ex i ≠ 0 →
      ((sa i + oa i : ℕ) : ℤ) < dIncOf p L0 (db i + 1)
        ∨ ((sh i + oh i : ℕ) : ℤ) < dIncOf p L0 (db i + 1)) :
    capLoss nodes L db 3 = F3 nodes L s db P := by
  obtain ⟨hpr, hex⟩ :=
    pruned_exit_eq_zero_of_min_slack hp0 hp hslack hprune hexit
  rw [cap3_eq_F3_add_residuals hdecomp,
    hpr 0 (by simp), hex 0 (by simp), hpr 2 (by simp), hex 2 (by simp)]
  ring

/-- `cap4 loss = F4` when `min (sa, sh) >= 3` everywhere. -/
theorem cap4_eq_F4_of_min_slack {nodes : Finset ι}
    {L s pr ex : ι → ℝ} {db sa sh oa oh : ι → ℕ} {p : ℝ} {L0 : ℕ}
    {P : ι → Prop} [DecidablePred P]
    (hp0 : 0 ≤ p) (hp : p ≤ 3 / 4)
    (hdecomp : ∀ i ∈ nodes,
      L i = (if P i then s i else 0) + pr i + ex i)
    (hslack : ∀ i ∈ nodes, 3 ≤ sa i ∧ 3 ≤ sh i)
    (hprune : ∀ i ∈ nodes, db i ≤ 3 → pr i ≠ 0 →
      ((sa i + oa i : ℕ) : ℤ) < dIncOf p L0 (db i + 1)
        ∨ ((sh i + oh i : ℕ) : ℤ) < dIncOf p L0 (db i + 1))
    (hexit : ∀ i ∈ nodes, db i ≤ 3 → ex i ≠ 0 →
      ((sa i + oa i : ℕ) : ℤ) < dIncOf p L0 (db i + 1)
        ∨ ((sh i + oh i : ℕ) : ℤ) < dIncOf p L0 (db i + 1)) :
    capLoss nodes L db 4 = F4 nodes L s db P := by
  obtain ⟨hpr, hex⟩ :=
    pruned_exit_eq_zero_of_min_slack hp0 hp hslack hprune hexit
  rw [cap4_eq_F4_add_residuals hdecomp,
    hpr 0 (by simp), hex 0 (by simp), hpr 2 (by simp), hex 2 (by simp),
    hpr 3 (by simp), hex 3 (by simp)]
  ring

/-- `R3 = 0` when `min (sa, sh) >= 3` everywhere. -/
theorem residual3_eq_zero_of_min_slack {nodes : Finset ι}
    {L s pr ex : ι → ℝ} {db sa sh oa oh : ι → ℕ} {p : ℝ} {L0 : ℕ}
    {P : ι → Prop} [DecidablePred P]
    (hp0 : 0 ≤ p) (hp : p ≤ 3 / 4)
    (hdecomp : ∀ i ∈ nodes,
      L i = (if P i then s i else 0) + pr i + ex i)
    (hslack : ∀ i ∈ nodes, 3 ≤ sa i ∧ 3 ≤ sh i)
    (hprune : ∀ i ∈ nodes, db i ≤ 3 → pr i ≠ 0 →
      ((sa i + oa i : ℕ) : ℤ) < dIncOf p L0 (db i + 1)
        ∨ ((sh i + oh i : ℕ) : ℤ) < dIncOf p L0 (db i + 1))
    (hexit : ∀ i ∈ nodes, db i ≤ 3 → ex i ≠ 0 →
      ((sa i + oa i : ℕ) : ℤ) < dIncOf p L0 (db i + 1)
        ∨ ((sh i + oh i : ℕ) : ℤ) < dIncOf p L0 (db i + 1)) :
    residual3 nodes L s db P = 0 := by
  rw [residual3,
    cap3_eq_F3_of_min_slack hp0 hp hdecomp hslack hprune hexit]
  ring

/-- `R4 = 0` when `min (sa, sh) >= 3` everywhere. -/
theorem residual4_eq_zero_of_min_slack {nodes : Finset ι}
    {L s pr ex : ι → ℝ} {db sa sh oa oh : ι → ℕ} {p : ℝ} {L0 : ℕ}
    {P : ι → Prop} [DecidablePred P]
    (hp0 : 0 ≤ p) (hp : p ≤ 3 / 4)
    (hdecomp : ∀ i ∈ nodes,
      L i = (if P i then s i else 0) + pr i + ex i)
    (hslack : ∀ i ∈ nodes, 3 ≤ sa i ∧ 3 ≤ sh i)
    (hprune : ∀ i ∈ nodes, db i ≤ 3 → pr i ≠ 0 →
      ((sa i + oa i : ℕ) : ℤ) < dIncOf p L0 (db i + 1)
        ∨ ((sh i + oh i : ℕ) : ℤ) < dIncOf p L0 (db i + 1))
    (hexit : ∀ i ∈ nodes, db i ≤ 3 → ex i ≠ 0 →
      ((sa i + oa i : ℕ) : ℤ) < dIncOf p L0 (db i + 1)
        ∨ ((sh i + oh i : ℕ) : ℤ) < dIncOf p L0 (db i + 1)) :
    residual4 nodes L s db P = 0 := by
  rw [residual4,
    cap4_eq_F4_of_min_slack hp0 hp hdecomp hslack hprune hexit]
  ring

/-- Witness floor (corrected): for `253 / 401 <= p <= 631 / 1000`
and `m` in `(3 + p, 4 + p]`, the `g = 0` differ loss fraction
`lfZero p m = (2 * p - 1) * (m + 1 - p) / m` is at least
`2827 / 10000`.  The delegated `0.282729` is false (endpoint
value `0.28272887...` at `p = log_3 2`); this is the corrected
floor. -/
theorem lfZero_witness_floor {p m : ℝ}
    (hp_lo : (253 : ℝ) / 401 ≤ p) (hp_hi : p ≤ (631 : ℝ) / 1000)
    (hm_lo : 3 + p < m) (hm_hi : m ≤ 4 + p) :
    (2827 : ℝ) / 10000 ≤ lfZero p m := by
  have hm : 0 < m := by linarith
  rw [lfZero, le_div_iff₀ hm]
  have h1 : (0 : ℝ) ≤ (4 + p - m) * (2827 / 10000 - (2 * p - 1)) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith [h1, hp_lo, hp_hi, hm_lo, hm_hi]

/-- Witness floor at `p = log_3 2` itself. -/
theorem lfZero_pLog_witness_floor {m : ℝ}
    (hm_lo : 3 + pLog < m) (hm_hi : m ≤ 4 + pLog) :
    (2827 : ℝ) / 10000 ≤ lfZero pLog m :=
  lfZero_witness_floor pLog_lower pLog_upper hm_lo hm_hi

/-- Combined obstruction corollary: under the vanishing
hypotheses with `p = log_3 2`, if additionally `Lambda =
lfZero pLog m` (witness `m` range) is at most the first-differ
contraction `S1`, and `gain12, S3 >= 0`, then `R3 = 0` while
`cap3 loss >= 2827 / 10000`: residual vanishing does not threaten
cap persistence when the scalar persists, and no residual-only
lower bound can hold.  Pushforward realizability of the witness
law is not claimed. -/
theorem cap3_witness_floor_of_min_slack {nodes : Finset ι}
    {L s pr ex : ι → ℝ} {db sa sh oa oh : ι → ℕ} {L0 : ℕ} {m : ℝ}
    {P : ι → Prop} [DecidablePred P]
    (hdecomp : ∀ i ∈ nodes,
      L i = (if P i then s i else 0) + pr i + ex i)
    (hslack : ∀ i ∈ nodes, 3 ≤ sa i ∧ 3 ≤ sh i)
    (hprune : ∀ i ∈ nodes, db i ≤ 3 → pr i ≠ 0 →
      ((sa i + oa i : ℕ) : ℤ) < dIncOf pLog L0 (db i + 1)
        ∨ ((sh i + oh i : ℕ) : ℤ) < dIncOf pLog L0 (db i + 1))
    (hexit : ∀ i ∈ nodes, db i ≤ 3 → ex i ≠ 0 →
      ((sa i + oa i : ℕ) : ℤ) < dIncOf pLog L0 (db i + 1)
        ∨ ((sh i + oh i : ℕ) : ℤ) < dIncOf pLog L0 (db i + 1))
    (hm_lo : 3 + pLog < m) (hm_hi : m ≤ 4 + pLog)
    (hLambda : lfZero pLog m ≤ contractionSum nodes s db P 0)
    (hgain : 0 ≤ gain12 nodes L db)
    (hS3 : 0 ≤ contractionSum nodes s db P 2) :
    residual3 nodes L s db P = 0
      ∧ (2827 : ℝ) / 10000 ≤ capLoss nodes L db 3 := by
  have hp0 : 0 ≤ pLog := by
    have := pLog_lower
    linarith
  have hp : pLog ≤ 3 / 4 := by
    have := pLog_upper
    linarith
  refine ⟨residual3_eq_zero_of_min_slack hp0 hp hdecomp hslack
    hprune hexit, ?_⟩
  rw [cap3_eq_F3_of_min_slack hp0 hp hdecomp hslack hprune hexit, F3]
  have hfloor := lfZero_pLog_witness_floor hm_lo hm_hi
  linarith

end CollatzConjecture.ResidualVanishing
