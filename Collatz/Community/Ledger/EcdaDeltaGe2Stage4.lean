import Mathlib
import Collatz.Community.Ledger.EcdaDeltaGe2Stage1
import Collatz.Community.Ledger.EcdaDeltaGe2Stage2
import Collatz.Community.Ledger.EcdaDeltaGe2Stage3

/-!
ECDA elimination for delta >= 2, all c in [0,2) (lean-fafe15e0e595
stage 4: assembly), from n-f5a30c28f6 (author of the paper proof: @bradley).  Abstract exact arithmetic only.
Block orders are the affine steps A v=(v-2)/2, C v=(v+c)/2,
D v=(3v+c)/2, E v=(3v-2)/2 iterated from 0 in written chronological
order (the definitions of Stages 1-3, bridged by `rfl`).

Main result `ecda_le_max_deltaGe2`: for naturals r k s delta with
delta >= 2, s <= r, s <= k and real c in [0,2), with counts
a = r-s, g = s+delta, d = k-s, e = s,
  ECDA(s) <= max(ACDE(s'), DEAC(s'), EACD(s'))  for some s' <= min(r,k),
where order X at s' uses counts r-s', s'+delta, k-s', s'.

Cases: a = 0 or d = 0 or c(2-Y) >= 2Y (Stage 1, s' = s); s >= 2
(Stage 1, s' = s+1); s <= 1 and d <= a (Stage 2, s' = s+d); s <= 1 and
a < d (Stage 3, s' = s+a).

NOT established: ChartAsk/flip realisation of these block values, the
Q(B) consumer, persistence, Gamma.
-/

namespace EcdaDeltaGe2Stage4

open EcdaDeltaGe2Stage3 (stepA stepC stepD stepE betaECDA betaDEAC betaACDE)

noncomputable def betaEACD (a g d e : ℕ) (c : ℝ) : ℝ :=
  (stepD c)^[d] ((stepC c)^[g] (stepA^[a] (stepE^[e] 0)))

/-! Bridges: the stage files use literally the same definitions. -/

theorem ecda_s1 (a g d e : ℕ) (c : ℝ) :
    betaECDA a g d e c = EcdaDeltaGe2Stage1.betaECDA a g d e c := rfl
theorem eacd_s1 (a g d e : ℕ) (c : ℝ) :
    betaEACD a g d e c = EcdaDeltaGe2Stage1.betaEACD a g d e c := rfl
theorem deac_s1 (a g d e : ℕ) (c : ℝ) :
    betaDEAC a g d e c = EcdaDeltaGe2Stage1.betaDEAC a g d e c := rfl
theorem ecda_s2 (a g d e : ℕ) (c : ℝ) :
    betaECDA a g d e c = EcdaDeltaGe2Stage2.betaECDA a g d e c := rfl
theorem deac_s2 (a g d e : ℕ) (c : ℝ) :
    betaDEAC a g d e c = EcdaDeltaGe2Stage2.betaDEAC a g d e c := rfl

/-- The three comparison orders at a partner index. -/
noncomputable def best3 (a g d e : ℕ) (c : ℝ) : ℝ :=
  max (betaACDE a g d e c) (max (betaDEAC a g d e c) (betaEACD a g d e c))

theorem le_best3_of_eacd {x : ℝ} {a g d e : ℕ} {c : ℝ}
    (h : x ≤ betaEACD a g d e c) : x ≤ best3 a g d e c :=
  le_max_of_le_right (le_max_of_le_right h)
theorem le_best3_of_deac {x : ℝ} {a g d e : ℕ} {c : ℝ}
    (h : x ≤ betaDEAC a g d e c) : x ≤ best3 a g d e c :=
  le_max_of_le_right (le_max_of_le_left h)
theorem le_best3_of_acde {x : ℝ} {a g d e : ℕ} {c : ℝ}
    (h : x ≤ betaACDE a g d e c) : x ≤ best3 a g d e c :=
  le_max_of_le_left h

/-- Core form with r = s + a, k = s + d: some partner s' = s + j with
j <= a, j <= d dominates ECDA at s. -/
theorem ecda_core (s a d δ : ℕ) (hδ : 2 ≤ δ) (c : ℝ) (hc0 : 0 ≤ c) (hc2 : c < 2) :
    ∃ j, j ≤ a ∧ j ≤ d ∧
      betaECDA a (s + δ) d s c ≤ best3 (a - j) (s + j + δ) (d - j) (s + j) c := by
  -- edge a = 0
  rcases Nat.eq_zero_or_pos a with ha0 | ha0
  · subst ha0
    refine ⟨0, le_refl _, Nat.zero_le _, ?_⟩
    apply le_best3_of_eacd
    simp only [Nat.sub_zero, Nat.add_zero]
    rw [ecda_s1, eacd_s1, EcdaDeltaGe2Stage1.ecda_eq_eacd_of_a_zero]
  rcases Nat.eq_zero_or_pos d with hd0 | hd0
  · subst hd0
    refine ⟨0, Nat.zero_le _, le_refl _, ?_⟩
    apply le_best3_of_eacd
    simp only [Nat.sub_zero, Nat.add_zero]
    rw [ecda_s1, eacd_s1]
    exact EcdaDeltaGe2Stage1.ecda_le_eacd_of_d_zero a (s + δ) s c (by linarith)
  have hY0 : (0 : ℝ) < (1 / 2 : ℝ) ^ (s + δ) := by positivity
  have hY : (1 / 2 : ℝ) ^ (s + δ) ≤ 1 / 4 := by
    calc (1 / 2 : ℝ) ^ (s + δ) ≤ (1 / 2 : ℝ) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 4 := by norm_num
  -- case (1): threshold
  by_cases hthr : 2 * (1 / 2 : ℝ) ^ (s + δ) ≤ c * (2 - (1 / 2 : ℝ) ^ (s + δ))
  · refine ⟨0, Nat.zero_le _, Nat.zero_le _, ?_⟩
    apply le_best3_of_eacd
    simp only [Nat.sub_zero, Nat.add_zero]
    rw [ecda_s1, eacd_s1]
    exact EcdaDeltaGe2Stage1.ecda_le_eacd_of_threshold a (s + δ) d s c hc2 hthr
  push_neg at hthr
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  -- case (2): s >= 2, partner s + 1
  by_cases hs : 2 ≤ s
  · refine ⟨1, by omega, by omega, ?_⟩
    apply le_best3_of_deac
    have e1 : a' + 1 - 1 = a' := by omega
    have e2 : d' + 1 - 1 = d' := by omega
    have e3 : s + 1 + δ = s + δ + 1 := by omega
    rw [e1, e2, e3, ecda_s1, deac_s1]
    exact EcdaDeltaGe2Stage1.ecda_le_deac_succ_of_s_ge_two a' (s + δ) d' s c hs
      (by omega) hc0 hc2 hthr
  push_neg at hs
  have hc27 : c < 2 / 7 := by nlinarith
  -- case (3)
  by_cases hda : d' + 1 ≤ a' + 1
  · -- t = d: partner s + d
    obtain ⟨e', he'⟩ : ∃ e', a' + 1 = e' + (d' + 1) := ⟨a' - d', by omega⟩
    refine ⟨d' + 1, hda, le_refl _, ?_⟩
    apply le_best3_of_deac
    have e1 : a' + 1 - (d' + 1) = e' := by omega
    have e2 : d' + 1 - (d' + 1) = 0 := by omega
    have e3 : s + (d' + 1) + δ = s + δ + (d' + 1) := by omega
    rw [e1, e2, e3, he', ecda_s2, deac_s2]
    rcases Nat.lt_or_ge (e' + (d' + 1)) 2 with hsmall | hbig
    · -- a = d = 1
      have he0 : e' = 0 := by omega
      have hd'0 : d' = 0 := by omega
      subst he0; subst hd'0
      have hgap := EcdaDeltaGe2Stage2.partner_gap_a_eq_d_eq_one (s + δ) s c
      have : (0 : ℝ) < 1 + (1 / 2 : ℝ) ^ (s + δ) * (c / 4 - 1 / 2) := by nlinarith
      linarith
    · apply le_of_lt
      apply EcdaDeltaGe2Stage2.ecda_lt_deac_partner e' (s + δ) (d' + 1) s c
      · calc (1 / 2 : ℝ) ^ (e' + (d' + 1)) ≤ (1 / 2 : ℝ) ^ 2 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hbig
          _ = 1 / 4 := by norm_num
      · exact hY
      · exact hc0
      · exact hc27
      · have h1 : (3 / 2 : ℝ) ^ (d' + 1) ≤ (3 / 2 : ℝ) ^ (e' + (d' + 1)) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have h2 : (1 / 2 : ℝ) ^ (e' + (d' + 1)) * (3 / 2 : ℝ) ^ (e' + (d' + 1))
            ≤ 9 / 16 := by
          rw [← mul_pow]
          calc ((1 / 2 : ℝ) * (3 / 2)) ^ (e' + (d' + 1))
              ≤ ((1 / 2 : ℝ) * (3 / 2)) ^ 2 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) hbig
            _ = 9 / 16 := by norm_num
        have h3 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (e' + (d' + 1)) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h1 h3]
      · have h2d : (2 : ℝ) ≤ 2 ^ (d' + 1) := by
          calc (2 : ℝ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (d' + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        rw [div_le_iff₀ (by positivity)]
        nlinarith
  · -- t = a < d: partner s + a, Stage 3
    push_neg at hda
    obtain ⟨m, hm⟩ : ∃ m, d' + 1 = (a' + 1) + m := ⟨d' - a', by omega⟩
    refine ⟨a' + 1, le_refl _, by omega, ?_⟩
    have e1 : a' + 1 - (a' + 1) = 0 := by omega
    have e2 : d' + 1 - (a' + 1) = m := by omega
    rw [e1, e2, hm]
    have hsplit : s = 0 ∨ s = 1 := by omega
    rcases hsplit with rfl | rfl
    · have h := EcdaDeltaGe2Stage3.ecda_le_max_partner_s0 (a' + 1) (0 + δ) m c
        (by omega) hc0 hc2
      have e3 : 0 + (a' + 1) + δ = 0 + δ + (a' + 1) := by omega
      have e4 : 0 + (a' + 1) = a' + 1 := by omega
      rw [e3, e4]
      rcases le_max_iff.mp h with h | h
      · exact le_best3_of_deac h
      · exact le_best3_of_acde h
    · have h := EcdaDeltaGe2Stage3.ecda_le_max_partner_s1 (a' + 1) (1 + δ) m c
        (by omega) (by omega) hc0 hc2
      have e3 : 1 + (a' + 1) + δ = 1 + δ + (a' + 1) := by omega
      have e4 : 1 + (a' + 1) = a' + 1 + 1 := by omega
      rw [e3, e4]
      rcases le_max_iff.mp h with h | h
      · exact le_best3_of_deac h
      · exact le_best3_of_acde h

/-- ECDA elimination for delta >= 2, all c in [0,2) (n-f5a30c28f6), abstract
form.  For r k s delta with delta >= 2, s <= r, s <= k, counts
a = r - s, g = s + delta, d = k - s, e = s, the ECDA value is at most the
larger of ACDE, DEAC, EACD at some s' in [0, min r k] (counts r - s',
s' + delta, k - s', s'). -/
theorem ecda_le_max_deltaGe2 (r k s δ : ℕ) (hδ : 2 ≤ δ) (hsr : s ≤ r) (hsk : s ≤ k)
    (c : ℝ) (hc0 : 0 ≤ c) (hc2 : c < 2) :
    ∃ s', s' ≤ r ∧ s' ≤ k ∧
      betaECDA (r - s) (s + δ) (k - s) s c
        ≤ max (betaACDE (r - s') (s' + δ) (k - s') s' c)
            (max (betaDEAC (r - s') (s' + δ) (k - s') s' c)
              (betaEACD (r - s') (s' + δ) (k - s') s' c)) := by
  obtain ⟨j, hja, hjd, h⟩ := ecda_core s (r - s) (k - s) δ hδ c hc0 hc2
  refine ⟨s + j, by omega, by omega, ?_⟩
  have e1 : r - (s + j) = r - s - j := by omega
  have e2 : k - (s + j) = k - s - j := by omega
  rw [e1, e2]
  exact h

end EcdaDeltaGe2Stage4
