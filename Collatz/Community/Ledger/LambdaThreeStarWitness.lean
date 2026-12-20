import Mathlib
import Collatz.Community.Ledger.LambdaFloor

/-!
# Lambda_3*: witness-family vanishing + good-share floor and cap
(part lean-8d516c09095d; builds on `LambdaFloor`, lean-dbd91fbda6d0,
notes n-5a9934f2cd §2, n-2b7b3ad93d)

Abstract finite statements. A Sigma-mod law is a finite state set `s`
with weights `w ≥ 0`, total `W = ∑ w > 0`; `l i` is the guaranteed
(L=4 local) loss of state `i`; `Lambda_3*(law) = (∑ w*l)/W`.
The chain semantics (which states are good, and that an all-equal,
exit-free, merger-free block has zero local loss) enter as explicit
hypotheses; they are not defined in the ledger.

(b) `lambda_cap`: `l ≤ c` on `s` gives `Lambda_3* ≤ c`.
    `lambda_floor`: `l ≥ 0` on `s`, `l ≥ 2p-1` on a good subset `t`
    with share `(∑_t w)/W ≥ s0` gives `Lambda_3* ≥ (2p-1)*s0`.
    `lambda_floor_g0`: the same with `l i = (2p-1)(m_i+1-p)/m_i`
    on `t` (the `g=0` loss fraction, `LambdaFloor.loss_frac_zero`).
(a) `witness_L4`: `v ≥ 4`, `mu > 4p` give survival through 4 equal
    steps (`v - j ≥ 1` for `j < 4`, `mu - j p > 0` for `j ≤ 4`).
    `dirac_lambda`: on a Dirac law `Lambda_3*` equals the state's loss.
    `witness_vanish`: if every L=4 component is zero on surviving
    states with `Delta ≠ 0` (explicit hypothesis), then on the witness
    state the components sum to 0 and `Lambda_3*` of its Dirac law is 0.
-/

namespace CollatzConjecture.LambdaThreeStarWitness

open CollatzConjecture.LambdaFloor

/-- Cap: `Lambda_3*(law) ≤ c` when every state's loss is `≤ c`. -/
theorem lambda_cap {ι : Type*} (s : Finset ι) (w l : ι → ℝ) {c : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hl : ∀ i ∈ s, l i ≤ c)
    (hW : 0 < ∑ i ∈ s, w i) :
    (∑ i ∈ s, w i * l i) / (∑ i ∈ s, w i) ≤ c := by
  rw [div_le_iff₀ hW]
  have h : ∑ i ∈ s, w i * l i ≤ (∑ i ∈ s, w i) * c := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hl i hi) (hw i hi)
  linarith [h]

/-- Floor: good share `≥ s0` with good-state loss `≥ 2p-1` gives
`Lambda_3*(law) ≥ (2p-1)*s0`. -/
theorem lambda_floor {ι : Type*} (s t : Finset ι) (hts : t ⊆ s)
    (w l : ι → ℝ) {p s0 : ℝ} (hp : 1 / 2 < p)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hl0 : ∀ i ∈ s, 0 ≤ l i)
    (hlt : ∀ i ∈ t, 2 * p - 1 ≤ l i)
    (hW : 0 < ∑ i ∈ s, w i)
    (hshare : s0 ≤ (∑ i ∈ t, w i) / (∑ i ∈ s, w i)) :
    (2 * p - 1) * s0 ≤ (∑ i ∈ s, w i * l i) / (∑ i ∈ s, w i) := by
  have hc : 0 ≤ 2 * p - 1 := by linarith
  have h1 : ∑ i ∈ t, w i * l i ≤ ∑ i ∈ s, w i * l i :=
    Finset.sum_le_sum_of_subset_of_nonneg hts
      (fun i hi _ => mul_nonneg (hw i hi) (hl0 i hi))
  have h2 : ∑ i ∈ t, w i * (2 * p - 1) ≤ ∑ i ∈ t, w i * l i :=
    Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hlt i hi) (hw i (hts hi))
  have h3 : ∑ i ∈ t, w i * (2 * p - 1) = (2 * p - 1) * ∑ i ∈ t, w i := by
    rw [← Finset.sum_mul]; ring
  calc (2 * p - 1) * s0 ≤ (2 * p - 1) * ((∑ i ∈ t, w i) / (∑ i ∈ s, w i)) :=
        mul_le_mul_of_nonneg_left hshare hc
    _ = ((2 * p - 1) * ∑ i ∈ t, w i) / (∑ i ∈ s, w i) := by ring
    _ ≤ (∑ i ∈ s, w i * l i) / (∑ i ∈ s, w i) :=
        (div_le_div_iff_of_pos_right hW).2 (by linarith)

/-- Floor with the `g = 0` loss fraction `(2p-1)(m+1-p)/m` on good states. -/
theorem lambda_floor_g0 {ι : Type*} (s t : Finset ι) (hts : t ⊆ s)
    (w l m : ι → ℝ) {p s0 : ℝ} (hp1 : 1 / 2 < p) (hp2 : p < 1)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hl0 : ∀ i ∈ s, 0 ≤ l i)
    (hm : ∀ i ∈ t, 0 < m i)
    (hlt : ∀ i ∈ t, l i = (2 * p - 1) * (m i + 1 - p) / m i)
    (hW : 0 < ∑ i ∈ s, w i)
    (hshare : s0 ≤ (∑ i ∈ t, w i) / (∑ i ∈ s, w i)) :
    (2 * p - 1) * s0 ≤ (∑ i ∈ s, w i * l i) / (∑ i ∈ s, w i) :=
  lambda_floor s t hts w l hp1 hw hl0
    (fun i hi => by rw [hlt i hi]; exact (loss_frac_zero hp1 hp2 (hm i hi)).2) hW hshare

/-- Witness arithmetic at `L = 4`. -/
theorem witness_L4 {p mu : ℝ} (hp : 0 ≤ p) {v : ℕ} (hv : 4 ≤ v)
    (hmu : 4 * p < mu) :
    (∀ j : ℕ, j < 4 → 1 ≤ v - j) ∧ (∀ j : ℕ, j ≤ 4 → 0 < mu - (j : ℝ) * p) :=
  witness_arith (L := 4) hp hv (by exact_mod_cast hmu)

/-- On a Dirac law (one state of positive weight) `Lambda_3*` is that
state's loss. -/
theorem dirac_lambda {ι : Type*} (i : ι) (w l : ι → ℝ) (hw : 0 < w i) :
    (∑ j ∈ ({i} : Finset ι), w j * l j) / (∑ j ∈ ({i} : Finset ι), w j) = l i := by
  simp only [Finset.sum_singleton]
  field_simp

/-- Witness-family vanishing: if every L=4 local-loss component `comp k`
is `0` on states that survive 4 equal steps with `Delta ≠ 0` (explicit
hypothesis `hzero`), then on a state with `v ≥ 4`, `mu > 4p`,
`Delta ≠ 0` the components sum to `0`, and with loss `= ∑ comp` the
Dirac-law `Lambda_3*` is `0`. -/
theorem witness_vanish {ι : Type*} (i : ι) (w l : ι → ℝ) (hw : 0 < w i)
    {p mu Delta : ℝ} (hp : 0 ≤ p) {v : ℕ} (hv : 4 ≤ v) (hmu : 4 * p < mu)
    (hD : Delta ≠ 0) (comp : ℕ → ℝ)
    (hzero : (∀ j : ℕ, j < 4 → 1 ≤ v - j) →
      (∀ j : ℕ, j ≤ 4 → 0 < mu - (j : ℝ) * p) → Delta ≠ 0 →
      ∀ k, k < 4 → comp k = 0)
    (hl : l i = ∑ k ∈ Finset.range 4, comp k) :
    (∀ k, k < 4 → comp k = 0) ∧
      (∑ j ∈ ({i} : Finset ι), w j * l j) / (∑ j ∈ ({i} : Finset ι), w j) = 0 := by
  obtain ⟨h1, h2⟩ := witness_L4 hp hv hmu
  have hz := hzero h1 h2 hD
  refine ⟨hz, ?_⟩
  rw [dirac_lambda i w l hw, hl]
  exact Finset.sum_eq_zero fun k hk => hz k (Finset.mem_range.mp hk)

end CollatzConjecture.LambdaThreeStarWitness
