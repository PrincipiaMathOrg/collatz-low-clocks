import Mathlib
import Collatz.Community.Ledger.MixedTieAssembly
import Collatz.Community.Ledger.MixedTieSignInvariantF

/-!
# The bound 92 on the actual mixed-tie chain without `h7` and `h11`

`MixedTieAssembly.high_interval_le_92` (@jtsonis) uses the two state exclusions `h11`, `h7` only
through `MixedTieEPosFirstGroup.E_pos_first_group`. `MixedTieSignF.E_pos_first_group_of_trace`
(MixedTieSignInvariantF.lean, from n-1d380d083f) gives the same conclusion from the trace alone,
so the same proof, with that one call replaced, gives `high_interval_le_92_of_letters`: the
hypotheses are the minimum-price row, the unit chain, `Summable w`, `Letters`, the mixed-tie cap
and the high-interval condition.
-/

namespace CollatzConjecture.MixedTieAssembly

open Finset Function Erdos1135.Tao CollatzConjecture.HLPhaseBudget
  CollatzConjecture.MixedTieVisitorBridge CollatzConjecture.MixedTieVisitorTest
  CollatzConjecture.MixedTieMenuActual MixedTieNegativeSoundness MixedTieMenuSoundness

variable {a : ℕ} {b : ℤ} {n d : Seq}

/-- **Mixed-tie bound 92 on the actual chain, without `h7` and `h11`.** The statement of
`high_interval_le_92` with the two state exclusions removed; the proof is the same, with `hE0`
from `MixedTieSignF.E_pos_first_group_of_trace`. -/
theorem high_interval_le_92_of_letters (r : Row a b n d) {i₀ : ℕ} {X : Seq}
    (hXu : ∀ k, At a b n (i₀+k) (X k) 0) (hs : Summable (vw n i₀))
    {ks : ℕ → ℕ} (hL : Letters X d i₀ ks) (hcap : ∀ k, 6 ≤ ks k → vF n i₀ k ≤ 7)
    {s₀ e₀ : ℕ} (hh : ∀ k, s₀ ≤ k → k < e₀ → 6 ≤ height d i₀ (X 0) 0 k) :
    ∑ k ∈ Ico s₀ e₀, vx d i₀ k / vF n i₀ k ≤ 92 := by
  have hz : At a b n i₀ (X 0) 0 := by simpa using hXu 0
  have hsub : ∀ {p q p' q' : ℕ}, p ≤ p' → q' ≤ q →
      ∑ k ∈ Ico p' q', vx d i₀ k ≤ ∑ k ∈ Ico p q, vx d i₀ k := by
    intro p q p' q' h1 h2
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      simp only [Finset.mem_Ico] at hk ⊢
      omega
    · intro k _ _; exact vx_nonneg r k
  have hA : ∃ a₀, s₀ ≤ a₀ + zr ks e₀ a₀ ∧ Bdry 0 ks (pair d i₀ X) (a₀ + zr ks e₀ a₀) ∧
      ∀ q', q' ≤ a₀ + zr ks e₀ a₀ → ∑ k ∈ Ico s₀ q', vx d i₀ k ≤ 7 := by
    obtain ⟨p, hps, hb, h⟩ := anchor r hs hXu hL hcap s₀
    rcases h with h | ⟨m, hm, hbm, hw⟩
    · refine ⟨p, by omega, bdry_zeros hb _ (zr_zero ks e₀ p), fun q' hq' => ?_⟩
      rw [← h]
      calc ∑ k ∈ Ico p q', vx d i₀ k ≤ ∑ k ∈ Ico p (p + zr ks e₀ p), vx d i₀ k := hsub le_rfl hq'
        _ ≤ 1 := run_vx hL (zr_zero ks e₀ p)
        _ ≤ 7 := by norm_num
    · refine ⟨p + m, by omega, bdry_zeros hbm _ (zr_zero ks e₀ (p+m)), fun q' hq' => ?_⟩
      exact (word_group (n := n) r hL hw (zr_zero ks e₀ (p+m))).2.2.2.2 s₀ q' hps hq'
  obtain ⟨a₀, hsa, hba, hpre⟩ := hA
  have hF : ∀ k, vx d i₀ k / vF n i₀ k ≤ vx d i₀ k := fun k =>
    div_le_self (vx_nonneg r k) (vF_ge_one r hs k)
  by_cases hcase : e₀ ≤ G ks e₀ a₀ 0
  · calc ∑ k ∈ Ico s₀ e₀, vx d i₀ k / vF n i₀ k ≤ ∑ k ∈ Ico s₀ e₀, vx d i₀ k :=
          Finset.sum_le_sum fun k _ => hF k
      _ ≤ 7 := hpre e₀ hcase
      _ ≤ 92 := by norm_num
  rw [not_le] at hcase
  have hmono := G_strictMono ks e₀ a₀
  have hex : ∃ q, e₀ < G ks e₀ a₀ (q+1) := ⟨e₀, lt_of_lt_of_le (Nat.lt_succ_self e₀) (hmono.id_le (e₀+1))⟩
  set m := Nat.find hex with hmdef
  have hmle : ∀ q < m, G ks e₀ a₀ (q+1) ≤ e₀ := fun q hq => not_lt.mp (Nat.find_min hex hq)
  have hGm : G ks e₀ a₀ m ≤ e₀ := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0]; exact hcase.le
    · have := hmle (m-1) (by omega)
      rwa [show m - 1 + 1 = m by omega] at this
  have W := fun q (hq : G ks e₀ a₀ q < e₀) =>
    word_group (n := n) r hL (nonzero_paid r hs hXu hL hcap (G_start ks e₀ a₀ q hq))
      (zr_zero ks e₀ (G ks e₀ a₀ q + blen ks (G ks e₀ a₀ q)))
  have hlt : ∀ q < m, G ks e₀ a₀ q < e₀ := fun q hq =>
    lt_of_lt_of_le (hmono (Nat.lt_succ_self q)) (hmle q hq)
  refine high_interval_le_92_unit_chain r hz hXu hs
    (c := fun q => (MixedTieGroupCertificate.cOf
      (word ks (G ks e₀ a₀ q) (blen ks (G ks e₀ a₀ q))) : ℝ))
    (g := G ks e₀ a₀) (m := m) hmono.monotone hsa hGm
    (fun k h1 h2 => hh k (le_trans hsa h1) (lt_of_lt_of_le h2 hGm))
    (MixedTieSignF.E_pos_first_group_of_trace r hs hXu hL hcap (g := G ks e₀ a₀) hba
      (hh _ hsa hcase))
    (fun q hq => lt_of_lt_of_le (by norm_num) (W q (hlt q hq)).1)
    (fun q hq => by rw [G_succ]; exact (W q (hlt q hq)).2.1)
    (fun q hq => by rw [G_succ]; exact (W q (hlt q hq)).2.2.1)
    (fun q hq => by rw [G_succ]; exact (W q (hlt q hq)).2.2.2.1)
    (hpre _ le_rfl) ?_
  by_cases hpm : G ks e₀ a₀ m < e₀
  · have hsp := Nat.find_spec hex
    rw [← hmdef, G_succ] at hsp
    exact (W m hpm).2.2.2.2 _ _ le_rfl hsp.le
  · rw [Finset.Ico_eq_empty_of_le (not_lt.mp hpm)]
    simp

end CollatzConjecture.MixedTieAssembly
