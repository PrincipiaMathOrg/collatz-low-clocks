import Collatz.Community.Ledger.TriplingClockThirteenDeepFundedSix
import Collatz.Ledger.TriplingClockThirteenShellThirtyNine
import Collatz.Ledger.TriplingClockThirteenShellThirtyNineShortRun
import Collatz.Ledger.TriplingClockThirteenShellThirtyNineFiveExit
import Collatz.Ledger.TriplingEvenSixGapPowerThree
import Collatz.Ledger.TriplingEvenSixGapNegativeExit
import Collatz.Ledger.TriplingEvenSixGapS2Reset
import Collatz.Ledger.TriplingEvenSixGapS2Contracting
import Collatz.Ledger.TriplingEvenSixGapS2MixedReturns
import Collatz.Ledger.TriplingEvenSixGapS2ComparisonReturn
import Collatz.Ledger.TriplingEvenSixGapS2OddOrdinary
import Collatz.Ledger.TriplingSixGapEvenMinusFour
import Collatz.Ledger.TriplingSixGapEvenMixed

namespace CollatzConjecture

open Function

def TriplingEvenSixGapS2ComparisonExpansionRawCovered (t b : ℕ) : Prop :=
  ∃ r j w l a : ℕ, t = 4 * r + 2 ∧ 729 * r + 364 = 2 ^ (6 + 3 * j + 2) * w ∧
    Odd w ∧ 3 ^ (4 + 2 * j) * w = 1 + 2 ^ l * a ∧ 1 ≤ l ∧ Odd a ∧
    let z := triplingEvenSixGapS2ResetBase (3 ^ l * a)
    let c := (3 * z + 2) / 8
    z % 8 = 2 ∧ 64 ^ 2 ∣ 17 * c + 8 ∧
      ((extendedTriplingWeight c = c ∧ c < b) ∨ 1048576 * c < b)

theorem triplingAgreement_of_evenSixGapS2ComparisonExpansionRawCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b t : ℕ} (h : TriplingEvenSixGapS2ComparisonExpansionRawCovered t b) (hraw : 32 * t - 1 ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (243 * t - 7) ↔ P (243 * t - 1) := by
  obtain ⟨r, j, w, l, a, ht, hv, hw, hx, hl, ha, hz, hdiv, hprice⟩ := h
  let z := triplingEvenSixGapS2ResetBase (3 ^ l * a)
  let c := (3 * z + 2) / 8
  change 64 ^ 2 ∣ 17 * c + 8 at hdiv
  change (extendedTriplingWeight c = c ∧ c < b) ∨ 1048576 * c < b at hprice
  have hcap : W c < b := by
    rcases hprice with ⟨hlight, hlt⟩ | hlt
    · obtain ⟨k, hk⟩ := hdiv
      change 17 * c + 8 = 4096 * k at hk
      have hc4 : c % 4 = 0 := by omega
      have hc18 : c % 262144 ≠ 194543 := by omega
      exact (hW.2.2 c hlight (Or.inl (by omega)) hc18).trans_lt hlt
    · exact (hW.2.1 c).trans_lt hlt
  have hpaid : W c < W b := hcap.trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b))
  exact triplingAgreement_of_evenSixGapS2ComparisonExpansionCoveredWith hp hW
    ⟨r, j, w, l, a, ht, hv, hw, hx, hl, ha, hz, hdiv, hpaid⟩ hraw hbelow

def TriplingEvenSixGapTerminalCovered (t b : ℕ) : Prop :=
  TriplingEvenSixGapNegativeFreeCovered t ∨ TriplingEvenSixGapPowerThreeCovered t ∨ TriplingEvenSixGapS2ResetCovered t ∨
  TriplingEvenSixGapS2ContractingCovered t ∨
  TriplingEvenSixGapS2MixedCovered t b ∨ TriplingEvenSixGapS2OddOrdinaryCovered t ∨
  TriplingEvenSixGapS2ShortContractCovered t ∨ TriplingEvenSixGapS2ComparisonExpansionRawCovered t b ∨
  (∃ u : ℕ, 0 < u ∧ t = 4 * (2 ^ 37 * u) ∧ (2 ^ 31 ∣ 3 ^ 44 * u - 1 ∨
    ∃ l v : ℕ, Odd v ∧ 3 ^ 44 * u = 1 + 2 ^ l * v ∧
      (l = 17 ∨ l = 21 ∨ l = 28 ∨
        (17 ≤ l ∧ l ≤ 30 ∧ 2 ^ (33 - l) ∣ 3 * v + 1) ∨
        (∃ row, l ≤ 16 ∧ triplingShellThirtyNine_shortRow l = some row ∧ 2 ^ (33 - l) ∣ 3 * v + 1)))) ∨
  (∃ j : ℕ, t = 4 * (2 ^ 37 * triplingShellThirtyNine_fiveCofactor j) ∧
    TriplingShellThirtyNineFiveTerminalCovered (triplingShellThirtyNine_fiveTerminal j)) ∨
  (∃ r : ℕ, t = 4 * r ∧ 0 < r ∧ 2 ^ 61 ∣ 2187 * r - 17) ∨
  ∃ r n u s o : ℕ, t = 4 * r ∧ r = 2 ^ (6 * n + 1) * u ∧ 0 < u ∧ r % 9 = 2 ∧
    Odd o ∧ 3 ^ (6 + 4 * n) * u = 1 + 2 ^ (s + 2) * o ∧ (3 ^ s * o) % 4 = 3 ∧
    (64 * r - 1) % 4782969 ≠ 1 ∧ (64 * r - 1) % 4782969 ≠ 4782952 ∧
    (64 * r) % 1099511627776 ≠ 0

/-- The even terminals use the original parent and its strict price. -/
theorem triplingAgreement_of_evenSixGapTerminalCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b t : ℕ} (h : TriplingEvenSixGapTerminalCovered t b) (hraw : 32 * t - 1 ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (243 * t - 7) ↔ P (243 * t - 1) := by
  have hw := (extendedTriplingWeight_ge b).trans (hW.1 b)
  rcases h with hnegative | hpower | hs2 | hcontract | hmixed | hodd | hshort | hexpand | ⟨u, hu, rfl, hshell⟩ |
    ⟨j, rfl, hfive⟩ | ⟨r, rfl, hr, hbits⟩ |
    ⟨r, n, u, s, o, rfl, hr, hu, h9, ho, hz, hphase, h1, h17, hbinary⟩
  · exact triplingAgreement_of_evenSixGapNegativeFreeCovered hp hW hnegative (hraw.trans hw) hbelow
  · exact triplingAgreement_of_evenSixGapPowerThreeCovered hp hW hpower hraw hbelow
  · exact triplingAgreement_of_evenSixGapS2ResetCovered hp hW hs2 hraw hbelow
  · exact triplingAgreement_of_evenSixGapS2ContractingCovered hp hW hcontract hraw hbelow
  · exact triplingAgreement_of_evenSixGapS2MixedCovered hp hW hmixed hraw hbelow
  · exact triplingAgreement_of_evenSixGapS2OddOrdinaryCovered hp hW hodd hraw hbelow
  · exact triplingAgreement_of_evenSixGapS2ShortContractCovered hp hW hshort hraw hbelow
  · exact triplingAgreement_of_evenSixGapS2ComparisonExpansionRawCovered hp hW hexpand hraw hbelow
  · rw [show 32 * (4 * (2 ^ 37 * u)) = 2 ^ 44 * u by ring] at hraw
    have hbudget := hraw.trans hw
    rcases hshell with hhigh | ⟨l, v, hv, hshape, hl | hl | hl | ⟨hl0, hl1, hbits⟩ | ⟨row, hl, hrow, hbits⟩⟩
    · exact triplingShellThirtyNine_of_precision hp hW hu hhigh hbudget hbelow
    · subst l
      exact triplingShellThirtyNine_of_signedFold hp hW TriplingCrossClockSignedFold.clock17 hu hv
        (by decide) (by decide) (by decide) hshape hbudget hbelow
    · subst l
      exact triplingShellThirtyNine_of_signedFold hp hW TriplingCrossClockSignedFold.clock21 hu hv
        (by decide) (by decide) (by decide) hshape hbudget hbelow
    · subst l
      exact triplingShellThirtyNine_of_signedFold hp hW TriplingCrossClockSignedFold.clock28 hu hv
        (by decide) (by decide) (by decide) hshape hbudget hbelow
    · exact triplingShellThirtyNine_of_secondEvenRun hp hW hu hv hl0 hl1 hshape hbits hbudget hbelow
    · exact triplingShellThirtyNine_of_shortSecondEvenRun hp hW hu hv hl hrow hshape hbits hbudget hbelow
  · rw [show 32 * (4 * (2 ^ 37 * triplingShellThirtyNine_fiveCofactor j)) =
      2 ^ 44 * triplingShellThirtyNine_fiveCofactor j by ring] at hraw
    exact triplingShellThirtyNine_of_fiveTerminal hp hW (hraw.trans hw) hfive hbelow
  · exact triplingSixGapEvenMinusFour_of_long hp hW hr (by omega) hbits hbelow
  · have hrpos : 0 < r := hr.symm ▸ Nat.mul_pos (by positivity) hu
    have hbudget : 128 * r - 1 ≤ W b := by omega
    exact triplingSixGapEvenMixed_of_price hp hr hu h9 ho hz hphase
      (triplingSixGapEvenMixed_price hW hrpos hbudget h1 h17 hbinary) hbelow

private theorem evenSixGapLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {i a x : ℕ} (h : shortcutStep^[i] a = x) : P a ↔ P x := by
  subst x
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The raw depth-zero parent has both six-gap endpoints after exactly five shortcuts. -/
theorem triplingClockTwo_iff_sixGap {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t : ℕ} (ht : 0 < t) :
    (P (32 * t - 1) ↔ P (9 * (32 * t - 1) - 1)) ↔
      (P (243 * t - 7) ↔ P (243 * t - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  have hleft : shortcutStep^[5] (32 * (k + 1) - 1) = 243 * (k + 1) - 1 := by
    rw [show 32 * (k + 1) - 1 = 31 + 2 ^ 5 * k by norm_num; omega,
      shortcutIterate_add_pow, show shortcutStep^[5] 31 = 242 by decide,
      show shortcutSlope 5 31 = 243 by decide]
    omega
  have hright : shortcutStep^[5] (9 * (32 * (k + 1) - 1) - 1) = 243 * (k + 1) - 7 := by
    rw [show 9 * (32 * (k + 1) - 1) - 1 = 278 + 2 ^ 5 * (9 * k) by norm_num; omega,
      shortcutIterate_add_pow, show shortcutStep^[5] 278 = 236 by decide,
      show shortcutSlope 5 278 = 27 by decide]
    omega
  exact (iff_congr (evenSixGapLabel hp hleft) (evenSixGapLabel hp hright)).trans iff_comm

private theorem sixGap_rawBudget {u t A C M : ℕ} (hu : 0 < u)
    (hscaled : A * u + C = 8192 * t) (hcap : A + C ≤ 256 * M) : 32 * t - 1 ≤ M * u := by
  have hconstant : C ≤ C * u := by
    exact Nat.le_mul_of_pos_right C hu
  have h := calc
    8192 * t = A * u + C := hscaled.symm
    _ ≤ A * u + C * u := Nat.add_le_add_left hconstant _
    _ = (A + C) * u := (Nat.add_mul _ _ _).symm
    _ ≤ (256 * M) * u := Nat.mul_le_mul_right u hcap
    _ = 256 * (M * u) := Nat.mul_assoc _ _ _
  omega

private def SixGapDeepCoordinates (d v t : ℕ) : Prop :=
  (d = 24 ∧ v = 9 * (243 * t - 7) + 4) ∨ (d = 38 ∧ v = 729 * (243 * t - 7) + 670)

private theorem sixGap_scaledOfRow {u t v A K C F G : ℕ} (ht : 0 < t) (hKpos : 0 < K)
    (hphysical : (K * A) * u = 1 + 8192 * v) (hv : v = F * (243 * t - 7) + G)
    (hK : K = 243 * F) (hC : K * C + 1 + 8192 * G = 8192 * F * 7) :
    A * u + C = 8192 * t := by
  have hY : 243 * t - 7 + 7 = 243 * t := by omega
  have hline : v + 7 * F = K * t + G := by
    calc
      v + 7 * F = F * (243 * t - 7 + 7) + G := by rw [hv, Nat.mul_add]; ring
      _ = K * t + G := by rw [hY, hK]; ring
  have hmul : K * (A * u + C) + 8192 * G = K * (8192 * t) + 8192 * G := by
    calc
      K * (A * u + C) + 8192 * G = (K * A) * u + K * C + 8192 * G := by ring
      _ = 8192 * v + (K * C + 1 + 8192 * G) := by rw [hphysical]; ring
      _ = 8192 * (v + 7 * F) := by rw [hC]; ring
      _ = K * (8192 * t) + 8192 * G := by rw [hline]; ring
  exact Nat.eq_of_mul_eq_mul_left hKpos (Nat.add_right_cancel hmul)

private theorem sixGapDeep_rawBudget {d u v t : ℕ} (ht : 0 < t) (hu : 0 < u)
    (hphysical : 3 ^ (d + 2) * u = 1 + 8192 * v) (hrow : SixGapDeepCoordinates d v t) :
    32 * t - 1 ≤ 2 ^ d * u := by
  rcases hrow with ⟨rfl, hv⟩ | ⟨rfl, hv⟩
  · apply sixGap_rawBudget (A := 3 ^ 19) (C := 221) hu ?_ (by decide)
    exact sixGap_scaledOfRow (K := 2187) ht (by decide)
      ((congrArg (fun n : ℕ => n * u) (by decide : 2187 * 3 ^ 19 = 3 ^ (24 + 2))).trans hphysical)
      hv (by decide) (by decide)
  · apply sixGap_rawBudget (A := 3 ^ 29) (C := 205) hu ?_ (by decide)
    exact sixGap_scaledOfRow (K := 177147) ht (by decide)
      ((congrArg (fun n : ℕ => n * u) (by decide : 177147 * 3 ^ 29 = 3 ^ (38 + 2))).trans hphysical)
      hv (by decide) (by decide)

def TriplingSharedEvenSixGapCovered (b : ℕ) : Prop :=
  ∃ t : ℕ, 0 < t ∧ TriplingEvenSixGapTerminalCovered t b ∧
    (b = 32 * t - 1 ∨ ∃ d u v : ℕ, b = 2 ^ d * u ∧ 0 < u ∧ b % 14348907 = 10 ∧ Odd v ∧
      3 ^ (d + 2) * u = 1 + 8192 * v ∧ SixGapDeepCoordinates d v t)

/-- Both deep clock-thirteen entries and the clock-two entry use the same
terminal proof under the original parent induction hypothesis. -/
theorem triplingAgreement_of_sharedEvenSixGapCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingSharedEvenSixGapCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨t, ht, hterminal, hentry⟩ := h
  rcases hentry with rfl | ⟨d, u, v, rfl, hu, htrit, hodd, hphysical, hrow⟩
  · exact (triplingClockTwo_iff_sixGap hp ht).mpr
      (triplingAgreement_of_evenSixGapTerminalCovered hp hW hterminal le_rfl hbelow)
  · have hdepth : d = 24 ∨ d = 38 := by
      rcases hrow with ⟨hd, _⟩ | ⟨hd, _⟩
      · exact Or.inl hd
      · exact Or.inr hd
    obtain ⟨y, hyrow, _, _, _, _, hjoin⟩ :=
      TriplingClockThirteenDeepFundedSix.triplingClockThirteenDeepSquareFundedShiftSix
        hp hW hdepth htrit hodd hphysical hbelow
    have hy : y = 243 * t - 7 := by
      rcases hrow with ⟨hd, hv⟩ | ⟨hd, hv⟩ <;> rcases hyrow with ⟨hd', hy⟩ | ⟨hd', hy⟩ <;>
        clear * - hd hd' hv hy <;> omega
    have hin := triplingAgreement_of_evenSixGapTerminalCovered hp hW hterminal
      (sixGapDeep_rawBudget ht hu hphysical hrow) hbelow
    apply hjoin.mpr
    rw [hy, show 243 * t - 7 + 6 = 243 * t - 1 by clear * - ht; omega]
    exact hin

#print axioms triplingAgreement_of_evenSixGapS2ComparisonExpansionRawCovered
#print axioms triplingAgreement_of_evenSixGapTerminalCovered
#print axioms triplingClockTwo_iff_sixGap
#print axioms triplingAgreement_of_sharedEvenSixGapCovered

end CollatzConjecture
