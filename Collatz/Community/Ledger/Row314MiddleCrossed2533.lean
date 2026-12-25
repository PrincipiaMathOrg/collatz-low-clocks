import Collatz.Community.Ledger.Row314MiddleFootprints
import Collatz.Community.Ledger.Original54CrossedShield
import Collatz.Community.Ledger.Row314CrossedCallbackReduction

/-! Crossed cells 25 and 33 at the current Middle rank (`Row314MiddleFootprints.weight L`).

For `v ∈ {25,33}` the companion-five caller `B v q` is bought by its crossed own-one helper `D v q`
at `Row314MiddleFootprints.weight L` as soon as
(i) `D v q` lies in the Middle height-one `Shield` (`Row314CarrySixShield.Shield CheapSix`), and
(ii) `B v q ∉ Floor LowDonors`.
Every other branch (`Promoted`, `Middle \ Floor`, `Keep \ (Floor ∪ Middle)`, `¬Keep`) gives caller fee
`≥ 2^65`. Both premises are necessary for this crossing
(`Row314CrossedCallbackReduction.rebooked_off_shield_obstruction`, `rebooked_h2_floor_obstruction`).
Unlike the Rebooked/DeepStable `Shield`, the Middle `Shield` no longer contains every `LegacyH1` seed:
a seed must also be a `DirectImages` point or an `Edge` image of a `CheapSix` source. -/

namespace CollatzConjecture.Row314MiddleCrossed2533
open ThreeLowPairRank (Q)
open Original54Crossed (B D)
open Original54CrossedRank (Swapped)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
set_option exponentiation.threshold 2048
set_option maxRecDepth 10000

abbrev E := Row314MiddleFootprints.Allowed

/-- Helper fee at the Middle rank: an own-one parent in the Middle `Shield` costs `2^30`. -/
theorem helper_fee {d : ℕ} (one : d%576=82) (hit : Shield d) :
    Row314MiddleRaise.price E d = 2^30 := by
  rw [Row314MiddleRaise.non_five (by omega), Row314MiddleRaise.old,
    Row314TwoFamilyPrice.off_six grade (by omega), Row314FlexiblePrice.at_low grade one hit]
  rfl

/-- Caller fee at the Middle rank: a nonraised companion-five parent outside `Floor` costs `≥ 2^65`. -/
theorem caller_fee {b : ℕ} (five : b%2304=2098) (nr : ¬Row314OwnThreeFourFive.Raised b)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors b) :
    2^65 ≤ Row314MiddleRaise.price E b := by
  classical
  by_cases pr : Row314MiddleRaise.Promoted E b
  · rw [Row314MiddleRaise.on pr]; decide
  rw [Row314MiddleRaise.off pr, Row314MiddleRaise.old,
    Row314TwoFamilyPrice.off_six grade (by omega), Row314FlexiblePrice.at_not_one grade (by omega)]
  by_cases keep : Row314StratifiedPrice.Keep LowDonors Donors b
  · simp only [Row314StratifiedPrice.price, if_pos (And.intro five nr), if_neg (not_not_intro keep),
      if_neg nf]
    split_ifs <;> decide
  · rw [Row314StratifiedPrice.at_high grade five nr keep]; decide

theorem not_raised (v : Fin 36) (q : ℕ) (five : B v q % 2304 = 2098) :
    ¬Row314OwnThreeFourFive.Raised (B v q) := by
  have ns := Original54Crossed.nonspecial v q
  unfold Row314OwnThreeFourFive.Raised
  omega

/-- Cells 25 and 33 at the Middle rank: `Swapped` under the two exact premises. -/
theorem swapped (L : ℕ) (v : Fin 36) (hv : v = 25 ∨ v = 33) (q : ℕ)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (B v q)) (shield : Shield (D v q)) :
    Swapped (Row314MiddleFootprints.weight L) (B v q) := by
  obtain ⟨_, one, _, _⟩ := Original54Crossed.rows v q
  have five : B v q % 2304 = 2098 := by
    rcases hv with rfl | rfl
    · exact (Original54CrossedShield.cell25 q).2.2.2.2.2
    · exact (Original54CrossedShield.cell33 q).2.2.2.2.2
  exact Row314CrossedCallbackReduction.swapped_rebooked_h2 L _ _ v q
    (caller_fee five (not_raised v q five) nf) (helper_fee one shield)

/-- The companion-five caller is paid at `Row314MiddleFootprints.weight L`. -/
theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) (v : Fin 36)
    (hv : v = 25 ∨ v = 33) (q : ℕ)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (B v q)) (shield : Shield (D v q))
    (below : TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (B v q)) :
    Q P (B v q) :=
  Original54CrossedRank.buy inv (swapped L v hv q nf shield) below

#print axioms helper_fee
#print axioms caller_fee
#print axioms swapped
#print axioms paid
end CollatzConjecture.Row314MiddleCrossed2533
