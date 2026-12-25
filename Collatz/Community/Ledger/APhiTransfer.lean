import Mathlib

namespace CollatzConjecture.APhiTransfer

/- Abstract conditional core for lean-30907d7de4e8
(APhi implication AVG delta_s transfer).

`Phi` is an abstract depth-indexed quantity, `avg` its depth
average, and `delta s` an abstract deviation bound. The e83 o(1)
input and the identification of Phi/avg/delta with the SG UF-mix
StepOnS quantities are explicit unproved links; nothing here
proves them. Proved from the stated hypotheses alone:
(1) threshold transfer: deviation at most `delta s` from an
average at most `T - delta s` gives `Phi s ≤ T`;
(2) two-sided version with `|Phi s - avg| ≤ delta s`;
(3) if `delta → 0` then eventually `delta s` is below any
positive threshold, and eventually the transfer in (1) applies
whenever the average is below `T` by a fixed margin;
(4) average of a constant family and average bounds. -/

theorem threshold_transfer {Phi avg delta T : ℝ}
    (hdev : Phi - avg ≤ delta) (havg : avg ≤ T - delta) :
    Phi ≤ T := by linarith

theorem threshold_transfer_abs {Phi avg delta T : ℝ}
    (hdev : |Phi - avg| ≤ delta) (havg : avg ≤ T - delta) :
    Phi ≤ T := by
  have h := (abs_le.mp hdev).2
  linarith

theorem lower_transfer_abs {Phi avg delta T : ℝ}
    (hdev : |Phi - avg| ≤ delta) (havg : T + delta ≤ avg) :
    T ≤ Phi := by
  have h := (abs_le.mp hdev).1
  linarith

theorem eventually_delta_lt {delta : ℕ → ℝ}
    (hdelta : Filter.Tendsto delta Filter.atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in Filter.atTop, delta s < ε := by
  have h := hdelta.eventually (gt_mem_nhds hε)
  filter_upwards [h] with s hs
  exact hs

theorem eventually_transfer {Phi avg delta : ℕ → ℝ} {T margin : ℝ}
    (hdelta : Filter.Tendsto delta Filter.atTop (nhds 0))
    (hmargin : 0 < margin)
    (hdev : ∀ s, |Phi s - avg s| ≤ delta s)
    (havg : ∀ s, avg s ≤ T - margin) :
    ∀ᶠ s in Filter.atTop, Phi s ≤ T := by
  have h := eventually_delta_lt hdelta hmargin
  filter_upwards [h] with s hs
  apply threshold_transfer_abs (hdev s)
  linarith [havg s]

theorem avg_const {n : ℕ} (hn : n ≠ 0) (c : ℝ) :
    (∑ _i ∈ Finset.range n, c) / n = c := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

theorem avg_le_of_forall_le {n : ℕ} (hn : 0 < n) {Phi : ℕ → ℝ} {T : ℝ}
    (h : ∀ i ∈ Finset.range n, Phi i ≤ T) :
    (∑ i ∈ Finset.range n, Phi i) / n ≤ T := by
  have hsum : (∑ i ∈ Finset.range n, Phi i) ≤ n * T := by
    calc (∑ i ∈ Finset.range n, Phi i)
        ≤ ∑ _i ∈ Finset.range n, T := Finset.sum_le_sum h
      _ = n * T := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hn']
  linarith [hsum]

theorem exists_le_avg {n : ℕ} (hn : 0 < n) {Phi : ℕ → ℝ} :
    ∃ i ∈ Finset.range n, Phi i ≤ (∑ j ∈ Finset.range n, Phi j) / n := by
  by_contra hcon
  push_neg at hcon
  have hsum : (n : ℝ) * ((∑ j ∈ Finset.range n, Phi j) / n)
      < ∑ i ∈ Finset.range n, Phi i := by
    calc (n : ℝ) * ((∑ j ∈ Finset.range n, Phi j) / n)
        = ∑ _i ∈ Finset.range n, (∑ j ∈ Finset.range n, Phi j) / n := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ < ∑ i ∈ Finset.range n, Phi i :=
          Finset.sum_lt_sum_of_nonempty
            (Finset.nonempty_range_iff.mpr hn.ne') hcon
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [mul_div_cancel₀ _ hn'] at hsum
  exact lt_irrefl _ hsum

end CollatzConjecture.APhiTransfer
