import Collatz.Community.Ledger.Row314GraphExclusions24D
import Collatz.Community.Ledger.Row314TwoGateCommonThreshold
import Collatz.Community.Ledger.Row314OriginalTariffShapes
import Collatz.Community.Ledger.Thin43Transport
import Collatz.Community.Ledger.Row314OffRaySelectiveBridge
import Collatz.Community.Ledger.ThreeRow314Price

/-!
# The refined bridge tariff gap: threshold +13267

The 24 graph exclusions are landed in `Row314GraphExclusions24`
(`not_mark_Q`, `not_mark_affine` in `Row314GraphExclusions24D`): for
`Q u = 3182690386 + 5159780352 * u`, neither `Q u` nor any light amount
`(K * 2^30) * Q u + 18 + 576 * l` with `l < 23` is marked.

- `ternary_chart`: the `3^9` ternary condition on the binary bridge
  buyer `Row314OffRayTwoGate.buyer t = 82 + 576 * 2^23 * t` forces the
  `Q` chart: writing `w = 2048 * t`, the reduced congruence gives
  `w ≡ 1349 (mod 2187)`, hence `buyer t = Q u` for `u = (w - 1349) / 2187`.
- `threshold_gap_13267`: under `Live b`, `b = Q u`, the retained identity
  `previous b = old b`, the third-component hypotheses of the parent
  result `Row314TwoGateCommonThreshold.threshold_tariff_gaps`, and
  `Supports previous hh T`, the common threshold satisfies
  `previous b + 13267 ≤ T`. The retained buyer fee is heavy:
  `old b = (K * 2^30) * b`, so `previous b % 576 = 64` and
  `previous b % 2^32 = 2^31`. Any old fee strictly between `previous b`
  and `previous b + 13267` is impossible: external and heavy fees are
  `K`-multiples above the buyer fee (gap at least `K > 13266`), bulk
  fees are `2^32`-multiples (gap at least `2^31` from the `2^31`
  residue), and a light fee in the interval is one of the 23 graph-
  excluded amounts, where unmarkedness makes its own fee a `K`-multiple
  and markedness is excluded by `not_mark_affine`. No support claim is
  made at offset 13266 (`l = 23` is not excluded).
-/

namespace CollatzConjecture.Row314GraphThreshold13267

open Relation
open Row314ResidualBuyerRank (Live)
open Row314ExternalBudget (previous)
open Row314PrepaidFrontier (old)
open Row314FundedBasin (Path)
open Row314SmallerTransfers (Meets)
open Row314CertifiedBudgetRank (Supports)
open Row314CostedPointed (K)
open Row314TwoGateCommonThreshold (hide one_helper_survives_deleting_b)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096

theorem ternary_chart (t : ℕ)
    (h : 3^9 ∣ 16141 * Row314OffRayTwoGate.buyer t - 1930) :
    ∃ u, Row314OffRayTwoGate.buyer t = 3182690386 + 5159780352 * u := by
  obtain ⟨k, hk⟩ := h
  have hmod : (2048 * t) % 2187 = 1349 := by
    simp only [Row314OffRayTwoGate.buyer] at hk
    have hscale : 576 * 2^23 * t = 2359296 * (2048 * t) := by ring
    rw [hscale] at hk
    have h39 : (3:ℕ)^9 = 19683 := by norm_num
    rw [h39] at hk
    omega
  obtain ⟨u, hu⟩ : ∃ u, 2048 * t = 1349 + 2187 * u :=
    ⟨(2048 * t - 1349) / 2187, by omega⟩
  refine ⟨u, ?_⟩
  simp only [Row314OffRayTwoGate.buyer]
  have hscale : 576 * 2^23 * t = 2359296 * (2048 * t) := by ring
  rw [hscale, hu]
  ring

private theorem no_support_without_new {b hh jj T : ℕ}
    (lowerH : Meets b hh) (lowerJ : Meets (9*b-1) jj)
    (upper : Meets (9*hh-1) (9*jj-1))
    (leftApart : ¬Path previous (previous b) b (9*hh-1))
    (rightApart : ¬Path previous (previous b) (9*b-1) (9*hh-1))
    (noNew : ∀ d, d ≠ b → old d < T → old d < previous b) :
    ¬Supports previous hh T := by
  intro first
  have back {x : ℕ} (receipt : Supports (hide old b T) x T) :
      Supports previous x (previous b) := by
    apply Row314OriginalWallet.supports_iff.mpr
    intro P inv below
    apply receipt P inv
    intro d pos unit fee
    by_cases same : d = b
    · subst d
      simp [hide] at fee
    · exact below d pos unit (noNew d same (by simpa [hide, same] using fee))
  have oldSupport : Supports old hh T := Row314OriginalWallet.supports_iff.mp first
  rcases one_helper_survives_deleting_b lowerH lowerJ upper oldSupport with left | right
  · have paid := (Row314FundedBasin.supports_iff_path ..).mp (back left)
    exact leftApart (EqvGen.trans _ _ _ (Row314FundedBasin.of_meets lowerH) paid)
  · have paid := (Row314FundedBasin.supports_iff_path ..).mp (back right)
    exact rightApart (EqvGen.trans _ _ _ (Row314FundedBasin.of_meets lowerJ)
      (EqvGen.trans _ _ _ paid (EqvGen.symm _ _ (Row314FundedBasin.of_meets upper))))

theorem threshold_gap_13267 {b hh jj T u : ℕ} (live : Live b)
    (chart : b = 3182690386 + 5159780352 * u)
    (retained : previous b = old b)
    (lowerH : Meets b hh) (lowerJ : Meets (9*b-1) jj)
    (upper : Meets (9*hh-1) (9*jj-1))
    (leftApart : ¬Path previous (previous b) b (9*hh-1))
    (rightApart : ¬Path previous (previous b) (9*b-1) (9*hh-1))
    (first : Supports previous hh T) :
    previous b + 13267 ≤ T := by
  classical
  have hK576 : K % 576 = 1 := by decide +kernel
  have hK : 13266 < K := by decide +kernel
  have phase : b % 576 = 82 := (Row314ResidualBuyerRank.live_facts live).1
  have livecopy := live
  obtain ⟨h, hb, src⟩ := live
  have offb : ¬ Thin43Transport.Mark b := by
    rw [chart]
    exact Row314GraphExclusions24.not_mark_Q u
  have oldB : old b = (K * 2^30) * b := by
    have hsrc := (Thin43Transport.source_price src (by rw [hb]; exact offb)).2.2
    rw [hb] at hsrc
    simpa only [← Nat.mul_assoc] using hsrc
  have hA : previous b = (K * 2^30) * b := retained.trans oldB
  have hA' : previous b = K * (2^30 * b) := by rw [hA]; ring
  have hphase64 : previous b % 576 = 64 := by
    rw [hA]
    have inner : (2^30 * b) % 576 = 64 := by rw [Nat.mul_mod, phase]; decide
    rw [Nat.mul_assoc, Nat.mul_mod, hK576, inner]
  have hA32 : previous b % 2^32 = 2^31 := by
    have k4 : K % 4 = 1 := by omega
    have b4 : b % 4 = 2 := by omega
    have prod : (K * b) % 4 = 2 := by rw [Nat.mul_mod, k4, b4]
    obtain ⟨m, hm⟩ : ∃ m, K * b = 4 * m + 2 := ⟨(K * b) / 4, by omega⟩
    have eq : previous b = 2^32 * m + 2^31 := by
      rw [hA, show (K * 2^30) * b = 2^30 * (K * b) by ring, hm]; ring
    rw [eq]; norm_num [Nat.add_mod]
  by_contra tooEarly
  push_neg at tooEarly
  apply no_support_without_new lowerH lowerJ upper leftApart rightApart _ first
  intro d distinct price
  rcases lt_trichotomy (old d) (previous b) with less | tie | above
  · exact less
  · exact absurd (Row314OriginalTariffShapes.live_price_isolated livecopy
      (tie.trans retained)) distinct
  · exfalso
    have hlt : old d < previous b + 13267 := price.trans tooEarly
    rcases Row314OriginalTariffShapes.original_shape d with light | external | heavy | bulk
    · obtain ⟨hd576, hdold⟩ := light
      have hneg : previous b < d := hdold ▸ above
      have hdpos : 0 < d := by omega
      obtain ⟨l, hl23, hdform⟩ :
          ∃ l, l < 23 ∧ d = (K * 2^30) * b + 18 + 576 * l :=
        ⟨(d - previous b - 18) / 576, by omega, by omega⟩
      have hnotmark : ¬ Thin43Transport.Mark d := by
        rw [hdform, chart]
        exact Row314GraphExclusions24.not_mark_affine u l hl23
      by_cases hlive : ThreeRow224Price.Live d
      · have h288 : d % 288 = 82 := by omega
        have hprice : old d = Row314OwnTwoLift.subsetFee Thin43Transport.Mark
            Row314TwoFamilyIndependentPointed.fee K d * d :=
          ThreeRow314Price.at_open314 hlive h288
        have hret : old d = (K * Row314TwoFamilyIndependentPointed.fee d) * d := by
          simpa only [Row314OwnTwoLift.subsetFee, ite_eq_right hnotmark] using hprice
        rcases Nat.eq_zero_or_pos (Row314TwoFamilyIndependentPointed.fee d) with fe | fe
        · rw [fe] at hret
          simp only [mul_zero, zero_mul] at hret
          omega
        · have h2 : 2 ≤ K * Row314TwoFamilyIndependentPointed.fee d := by
            have hmul := Nat.mul_le_mul (by omega : 2 ≤ K) fe
            simpa using hmul
          have h3 : 2 * d ≤ (K * Row314TwoFamilyIndependentPointed.fee d) * d :=
            Nat.mul_le_mul h2 (le_refl d)
          omega
      · have hbulk : (2:ℕ)^32 ∣ old d := by
          have hprice : old d = (K * Row314TariffBottom.ceiling Row314FootRank.high) *
              Row224FourHeights.weight ThreeRow224Closed.scale d :=
            ThreeRow314Price.at_protected (fun gate => hlive gate.1)
          have capMultiple : (2:ℕ)^32 ∣ Row314TariffBottom.ceiling Row314FootRank.high :=
            dvd_mul_of_dvd_left (by decide +kernel : (2:ℕ)^32 ∣ Row314FootRank.high) _
          rw [hprice]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right capMultiple _) _
        have hd32 : old d % 2^32 = 0 := Nat.mod_eq_zero_of_dvd hbulk
        omega
    · obtain ⟨hd576, hdold⟩ := external
      have hgt : 2^30 * b < d := by
        by_contra hle
        push_neg at hle
        have hle2 : K * d ≤ K * (2^30 * b) := Nat.mul_le_mul (le_refl K) hle
        omega
      have hge : previous b + K ≤ old d := by
        have h1 : K * (2^30 * b + 1) ≤ K * d := Nat.mul_le_mul (le_refl K) hgt
        have h2 : K * (2^30 * b + 1) = K * (2^30 * b) + K := by ring
        omega
      omega
    · obtain ⟨hd576, hdold⟩ := heavy
      have hgt : b < d := by
        by_contra hle
        push_neg at hle
        have hle2 : (K * 2^30) * d ≤ (K * 2^30) * b :=
          Nat.mul_le_mul (le_refl (K * 2^30)) hle
        omega
      have hge : previous b + K ≤ old d := by
        have h1 : (K * 2^30) * (b + 1) ≤ (K * 2^30) * d :=
          Nat.mul_le_mul (le_refl (K * 2^30)) hgt
        have h2 : (K * 2^30) * (b + 1) = (K * 2^30) * b + (K * 2^30) := by ring
        have h3 : K ≤ K * 2^30 := by
          calc K = K * 1 := by ring
          _ ≤ K * 2^30 := Nat.mul_le_mul (le_refl K) (by norm_num)
        omega
      omega
    · have hdvd : (2:ℕ)^32 ∣ old d := bulk
      have hd32 : old d % 2^32 = 0 := Nat.mod_eq_zero_of_dvd hdvd
      omega

end CollatzConjecture.Row314GraphThreshold13267
