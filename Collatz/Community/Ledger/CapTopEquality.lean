import Mathlib
import Collatz.Community.Ledger.DifferCapMonotonicity

/-!
# Top differ-cap equality on `v ≥ 1` keys: `R_{L-1} = R_L`

Delegate lean-90cd721a2c5f, finite core of compute-b note
n-708ec0b0ac §1. Setting: Sigma+ lift DP over an `L`-step block,
pair residues `(ra, rh)`, odd lift steps `da, dh`; child `c ∈ {0,1}`
has parities `(ra + c*da) % 2`, `(rh + c*dh) % 2`; `db` counts
differ steps; `R_K` is the stopped U-ratio sum with
`tau = min(step of K-th differ, L)`, exit children contributing `0`,
merger removal ignored. The U-ratio values are abstract path
weights here: the identity is purely about stopping times.

Reuses landed `DifferCapMonotonicity.stoppedSum` /
`stoppedSum_eq_fullSum_of_le` (lean-9c17422656e8): `R_K` is
`stoppedSum U differ L [] K` with `differ w` the differ label of
node `w`. No competing definition.

Proved:
(a) `step_one_parities_equal`: if `ra % 2 = rh % 2` (`v ≥ 1`) and
    `da, dh` odd, then for both `c` the step-1 child parities are
    equal, so the step-1 differ label is `false` on every path.
(b) `stoppedSum_pred_eq_of_first_not_differ`: if both depth-1
    children are non-differ, then for `L ≥ 2`,
    `stoppedSum U differ L [] (L-1) = stoppedSum U differ L [] L`
    (both equal `fullSum U L []`: after the non-differ first step
    the remaining depth is `L-1` and both caps `L-1, L` are
    `≥ L-1`, so neither cap binds; equivalently `db = L-1` is
    reachable only with the `(L-1)`-th differ at step `L` and the
    cap-`(L-1)` / cap-`L` stopping times coincide on every path).
    Corollary `R_pred_eq_R_of_v_pos` in key form, and `R3_eq_R4`
    for the `L = 4` case in use.
(c) `aggregate_gain_supported_on_v_zero`: for any finite key set
    and masses, the aggregate cap-`(L-1)` → cap-`L` gain equals
    its restriction to `v = 0` keys.

Not claimed: census values (cap3→4 gain `0.006662` T16 /
`0.007145` T20, n-708ec0b0ac), the U-ratio formula, Lambda_2
floor, plateau, S cover / StepOnS.
-/

namespace CollatzConjecture.CapTopEquality

open CollatzConjecture.DifferCapMonotonicity

/-- (a) Step-1 child parities agree when the residues agree mod 2
(`v ≥ 1`) and both lift steps are odd. -/
theorem step_one_parities_equal {ra rh da dh c : ℕ}
    (hv : ra % 2 = rh % 2) (hda : da % 2 = 1) (hdh : dh % 2 = 1) :
    (ra + c * da) % 2 = (rh + c * dh) % 2 := by
  have h1 : (ra + c * da) % 2 = (ra % 2 + c % 2) % 2 := by
    rw [Nat.add_mod, Nat.mul_mod, hda, Nat.mul_one]; omega
  have h2 : (rh + c * dh) % 2 = (rh % 2 + c % 2) % 2 := by
    rw [Nat.add_mod, Nat.mul_mod, hdh, Nat.mul_one]; omega
  rw [h1, h2, hv]

/-- (b) If both depth-1 children are non-differ, the cap-`(L-1)`
and cap-`L` stopped sums coincide (both are the full sum). -/
theorem stoppedSum_pred_eq_of_first_not_differ
    (U : List Bool → ℝ) (differ : List Bool → Bool) {L : ℕ}
    (hL : 2 ≤ L)
    (hf : differ [false] = false) (ht : differ [true] = false) :
    stoppedSum U differ L [] (L - 1) = stoppedSum U differ L [] L := by
  obtain ⟨r, rfl⟩ : ∃ r, L = r + 2 := ⟨L - 2, by omega⟩
  have hcap : ∀ k : ℕ, r + 1 ≤ k →
      stoppedSum U differ (r + 2) [] k = fullSum U (r + 2) [] := by
    intro k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hstep : stoppedSum U differ (r + 2) [] (k' + 1)
        = stoppedSum U differ (r + 1) [false] (k' + 1)
          + stoppedSum U differ (r + 1) [true] (k' + 1) := by
      simp [stoppedSum, hf, ht]
    have hfull : fullSum U (r + 2) []
        = fullSum U (r + 1) [false] + fullSum U (r + 1) [true] := by
      simp [fullSum]
    rw [hstep, hfull,
      stoppedSum_eq_fullSum_of_le (r + 1) [false] (k' + 1) (by omega),
      stoppedSum_eq_fullSum_of_le (r + 1) [true] (k' + 1) (by omega)]
  rw [hcap (r + 2 - 1) (by omega), hcap (r + 2) (by omega)]

/-- (b), key form: `R_{L-1} = R_L` for a `v ≥ 1` key, where
`R_K = stoppedSum U differ L [] K` and the differ label at depth 1
is the parity comparison of `step_one_parities_equal`. -/
theorem R_pred_eq_R_of_v_pos
    (U : List Bool → ℝ) (differ : List Bool → Bool) {L ra rh da dh : ℕ}
    (hL : 2 ≤ L) (hv : ra % 2 = rh % 2)
    (hda : da % 2 = 1) (hdh : dh % 2 = 1)
    (hlabel : ∀ c : ℕ, c ≤ 1 →
      differ [decide (c = 1)] =
        decide ((ra + c * da) % 2 ≠ (rh + c * dh) % 2)) :
    stoppedSum U differ L [] (L - 1) = stoppedSum U differ L [] L := by
  have hf : differ [false] = false := by
    have h := hlabel 0 (by norm_num)
    rw [step_one_parities_equal hv hda hdh] at h
    simpa using h
  have ht : differ [true] = false := by
    have h := hlabel 1 (by norm_num)
    rw [step_one_parities_equal hv hda hdh] at h
    simpa using h
  exact stoppedSum_pred_eq_of_first_not_differ U differ hL hf ht

/-- (b), the `L = 4` case in use: `R_3 = R_4` on `v ≥ 1` keys. -/
theorem R3_eq_R4
    (U : List Bool → ℝ) (differ : List Bool → Bool)
    (hf : differ [false] = false) (ht : differ [true] = false) :
    stoppedSum U differ 4 [] 3 = stoppedSum U differ 4 [] 4 :=
  stoppedSum_pred_eq_of_first_not_differ U differ (by norm_num) hf ht

/-- (c) Aggregate cap-`(L-1)` → cap-`L` gain is supported on
`v = 0` keys: if every `v ≥ 1` key has zero gain (part (b)), the
total gain over any finite key set with any masses equals the
gain restricted to `v = 0` keys. -/
theorem aggregate_gain_supported_on_v_zero
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → ℕ)
    (mass gain : ι → ℝ)
    (hzero : ∀ i ∈ s, 1 ≤ v i → gain i = 0) :
    ∑ i ∈ s, mass i * gain i
      = ∑ i ∈ s.filter (fun i => v i = 0), mass i * gain i := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => v i = 0)
    (fun i => mass i * gain i)]
  have hnot : ∑ i ∈ s.filter (fun i => ¬ v i = 0), mass i * gain i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_filter] at hi
    have hv : 1 ≤ v i := by omega
    rw [hzero i hi.1 hv, mul_zero]
  rw [hnot, add_zero]

#print axioms step_one_parities_equal
#print axioms stoppedSum_pred_eq_of_first_not_differ
#print axioms R_pred_eq_R_of_v_pos
#print axioms R3_eq_R4
#print axioms aggregate_gain_supported_on_v_zero
