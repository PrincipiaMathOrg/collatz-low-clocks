import Mathlib
import Collatz.Community.Ledger.CapTopKeyCorollaries

/-!
# CapTop aggregate gain and lossSum bridge (statement hygiene)

Follow-up to landed `CapTopEquality.lean` (lean-90cd721a2c5f) and
`CapTopKeyCorollaries.lean` (lean-b94eb427c495). Audit finding:
the `CapTopKeyCorollaries` header promises "the aggregate gain as
a difference of aggregate stopped sums supported on `v = 0`", but
only the per-key `R3_eq_R4_of_v_pos` / `gain_eq_zero_of_v_pos`
were landed; the aggregate difference form itself was not. This
file lands it, with the sign convention of the cap-loss
accounting (`FPrimeTelescoping.gain23 = cap3 loss - cap2 loss`):
raising the cap from `L - 1` to `L` gains
`R_{L-1} - R_L ≥ 0` in loss terms, where
`R_K = stoppedSum U differ L [] K`. Note
`gain_eq_zero_of_v_pos` states the same quantity with the
opposite sign (`R_L - R_{L-1} = 0`); zero is sign-insensitive,
but the aggregate form below uses the loss sign throughout.

Proved, importing landed files only, no new definitions:
(a) `R_eq_fullSum` / `R_pred_eq_fullSum_of_v_pos`: cap `L` never
    binds (`R_L = fullSum U L []` unconditionally), and on a
    `v ≥ 1` key cap `L - 1` does not bind either.
(b) `capGain_eq_lossSum_sub`: `R_{L-1} - R_L` equals the
    cap-loss increment `lossSum … L - lossSum … (L - 1)`, from
    landed `eq_stoppedSum_add_lossSum`. This is the bridge
    between the stopped-sum (`R_K`) and cap-loss (`capLoss`)
    accountings.
(c) `capGain_nonneg`: under the supermartingale hypothesis the
    gain is nonnegative (landed `antitone_stoppedSum`).
(d) `aggregate_capGain_supported_on_v_zero`: over any finite
    key set with masses, the aggregate cap-`(L-1)`→cap-`L` gain
    equals its restriction to `v = 0` keys, given the per-key
    `v ≥ 1` hypotheses of `R_pred_eq_R_of_v_pos`.
(e) `aggregate_lossGain_supported_on_v_zero`: same for the
    aggregate cap-loss increment, via (b) + (d).

Not claimed: census values, U-ratio formula, Lambda floors,
plateau, S cover / StepOnS.
-/

namespace CollatzConjecture.CapTopEquality

open CollatzConjecture.DifferCapMonotonicity

/-- (a) Cap `L` never binds at depth `L`: `R_L = fullSum`. -/
theorem R_eq_fullSum (U : List Bool → ℝ) (differ : List Bool → Bool)
    (L : ℕ) :
    stoppedSum U differ L [] L = fullSum U L [] :=
  stoppedSum_eq_fullSum_of_le L [] L le_rfl

/-- (a) On a `v ≥ 1` key, cap `L - 1` does not bind either:
`R_{L-1} = fullSum`. -/
theorem R_pred_eq_fullSum_of_v_pos
    (U : List Bool → ℝ) (differ : List Bool → Bool) {L ra rh da dh : ℕ}
    (hL : 2 ≤ L) (hv : ra % 2 = rh % 2)
    (hda : da % 2 = 1) (hdh : dh % 2 = 1)
    (hlabel : ∀ c : ℕ, c ≤ 1 →
      differ [decide (c = 1)] =
        decide ((ra + c * da) % 2 ≠ (rh + c * dh) % 2)) :
    stoppedSum U differ L [] (L - 1) = fullSum U L [] := by
  rw [R_pred_eq_R_of_v_pos U differ hL hv hda hdh hlabel]
  exact R_eq_fullSum U differ L

/-- (b) Loss-sign cap gain equals the cap-loss increment. -/
theorem capGain_eq_lossSum_sub
    (U : List Bool → ℝ) (differ : List Bool → Bool) (L : ℕ) :
    stoppedSum U differ L [] (L - 1) - stoppedSum U differ L [] L
      = lossSum U differ L [] L - lossSum U differ L [] (L - 1) := by
  have h1 := eq_stoppedSum_add_lossSum (U := U) (differ := differ) L [] (L - 1)
  have h2 := eq_stoppedSum_add_lossSum (U := U) (differ := differ) L [] L
  linarith

/-- (c) The loss-sign cap gain is nonnegative under the
supermartingale hypothesis. -/
theorem capGain_nonneg
    (U : List Bool → ℝ) (differ : List Bool → Bool) (L : ℕ)
    (hU : ∀ w, U (w ++ [false]) + U (w ++ [true]) ≤ U w) :
    0 ≤ stoppedSum U differ L [] (L - 1) - stoppedSum U differ L [] L := by
  have h := antitone_stoppedSum (U := U) (differ := differ) hU L
    (Nat.sub_le L 1)
  simp only at h
  linarith

/-- (d) Aggregate cap-`(L-1)`→cap-`L` gain (loss sign) over a
finite key set is supported on `v = 0` keys. -/
theorem aggregate_capGain_supported_on_v_zero
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → ℕ)
    (mass : ι → ℝ) (U : ι → List Bool → ℝ)
    (differ : ι → List Bool → Bool) {L : ℕ} (hL : 2 ≤ L)
    (ra rh da dh : ι → ℕ)
    (hkey : ∀ i ∈ s, 1 ≤ v i →
      ra i % 2 = rh i % 2 ∧ da i % 2 = 1 ∧ dh i % 2 = 1 ∧
        ∀ c : ℕ, c ≤ 1 →
          differ i [decide (c = 1)] =
            decide ((ra i + c * da i) % 2 ≠ (rh i + c * dh i) % 2)) :
    ∑ i ∈ s, mass i *
        (stoppedSum (U i) (differ i) L [] (L - 1)
          - stoppedSum (U i) (differ i) L [] L)
      = ∑ i ∈ s.filter (fun i => v i = 0), mass i *
        (stoppedSum (U i) (differ i) L [] (L - 1)
          - stoppedSum (U i) (differ i) L [] L) := by
  apply aggregate_gain_supported_on_v_zero s v mass
  intro i hi hvi
  obtain ⟨hv, hda, hdh, hlabel⟩ := hkey i hi hvi
  have h := gain_eq_zero_of_v_pos (U i) (differ i) hL hv hda hdh hlabel
  linarith

/-- (e) Aggregate cap-loss increment is supported on `v = 0`
keys, via (b) + (d). -/
theorem aggregate_lossGain_supported_on_v_zero
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → ℕ)
    (mass : ι → ℝ) (U : ι → List Bool → ℝ)
    (differ : ι → List Bool → Bool) {L : ℕ} (hL : 2 ≤ L)
    (ra rh da dh : ι → ℕ)
    (hkey : ∀ i ∈ s, 1 ≤ v i →
      ra i % 2 = rh i % 2 ∧ da i % 2 = 1 ∧ dh i % 2 = 1 ∧
        ∀ c : ℕ, c ≤ 1 →
          differ i [decide (c = 1)] =
            decide ((ra i + c * da i) % 2 ≠ (rh i + c * dh i) % 2)) :
    ∑ i ∈ s, mass i *
        (lossSum (U i) (differ i) L [] L
          - lossSum (U i) (differ i) L [] (L - 1))
      = ∑ i ∈ s.filter (fun i => v i = 0), mass i *
        (lossSum (U i) (differ i) L [] L
          - lossSum (U i) (differ i) L [] (L - 1)) := by
  have h := aggregate_capGain_supported_on_v_zero s v mass U differ hL
    ra rh da dh hkey
  have hcongr : ∀ t : Finset ι,
      ∑ i ∈ t, mass i *
          (lossSum (U i) (differ i) L [] L
            - lossSum (U i) (differ i) L [] (L - 1))
        = ∑ i ∈ t, mass i *
          (stoppedSum (U i) (differ i) L [] (L - 1)
            - stoppedSum (U i) (differ i) L [] L) := by
    intro t
    apply Finset.sum_congr rfl
    intro i _
    rw [capGain_eq_lossSum_sub]
  rw [hcongr s, hcongr (s.filter (fun i => v i = 0)), h]

#print axioms R_eq_fullSum
#print axioms R_pred_eq_fullSum_of_v_pos
#print axioms capGain_eq_lossSum_sub
#print axioms capGain_nonneg
#print axioms aggregate_capGain_supported_on_v_zero
#print axioms aggregate_lossGain_supported_on_v_zero

end CollatzConjecture.CapTopEquality
