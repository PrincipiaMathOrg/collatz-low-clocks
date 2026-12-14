/- Thin ledger bridge for the 69-leaf odd-t h=2 forest assembly.
   Payload/method: kelvinleung n-1c7b7ea2eb; audit n-05c983c199;
   standalone checker assembly in H2ForestData/H2ForestLeaves*/
   H2ForestAssembly.  This file converts the abstract path to
   `Supports old (B z) (old (B z))`, given the one remaining
   catalogue input as an explicit hypothesis: every helper value is
   `Floor LowDonors` (the 82 receipt lemmas: Interior/Called/Direct
   catalogue composition).  Price admissibility is discharged here
   via RayFortyClass1841.floor_stock + the wallet argument
   (old = cost Extra definitionally; buyer stock 2^30*B via
   shield_stock, terminal exclusion at residue 280260370).
   No callback is discharged by this file alone: Supports on this
   chart still has to be composed into
   Row314Ray40ThreeGates.Remaining at Row314ResidualBuyerRank.rank
   via Row314OriginalWallet.pay_if_original, and the receipt
   hypothesis has to be proved. -/
import Collatz.Community.Ledger.H2ForestAssembly
import Collatz.Community.Ledger.RayFortyClass1841
import Collatz.Community.Ledger.Row314FundedBasin
import Collatz.Community.Ledger.Row314LocalizedFootprints
import Collatz.Community.Ledger.Row314PrepaidFrontier
import Collatz.Community.Ledger.Row314StratifiedPrice

namespace CollatzConjecture.H2ForestBridge

open H2Forest
open Row314CertifiedBudgetRank (Supports)
open Row314LocalizedFootprints (LowDonors)
open Row314PrepaidFrontier (old)
open Row314StratifiedPrice (Floor)
open RayFortyClass1841 (Mark cost floor_stock stock)
open private shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

theorem B_mod576 (z : Nat) : B z % 576 = 82 := by
  unfold B eval Bform
  omega

theorem B_mod_chart (z : Nat) : B z % 18345885696 = 280260370 := by
  unfold B eval Bform
  omega

theorem B_ray40 (z : Nat) :
    B z = 27023769890578 + 21134460321792 * (11721 + 32768 * z) := by
  unfold B eval Bform
  ring

/-- Buyer stock on this chart, mirroring RayFortyClass1841.buyer. -/
theorem buyer_old (z : Nat) :
    old (B z) = Row314CostedPointed.K * (2 ^ 30 * B z) := by
  classical
  have clear : ¬ Mark Extra (B z) := by
    rintro ⟨_, _, _, _, _, ⟨_, _, used, _⟩, _⟩
    exact RayFortyOneChart.terminals RayFortyOneChart.safe used
      (m := 18345885696) (r := 280260370) (by decide +kernel)
      (B_mod_chart z)
  have sh : Row314TwoFamilyIndependentFootprints.Shield (B z) := by
    rw [B_ray40]
    exact Row314CarrySixShield.direct
      (Row314RepriceLower.DirectImages.ray40 (11721 + 32768 * z))
  have sc : stock (B z) = 2 ^ 30 * B z := shield_stock (B_mod576 z) sh
  show cost Extra (B z) = Row314CostedPointed.K * (2 ^ 30 * B z)
  rw [show cost Extra (B z) = Row314CostedPointed.K * stock (B z) from
    Row314CostlyTerminalLift.at_retained clear, sc]

/-- Floor helpers cost at most K times their value at the old rank. -/
theorem old_le_of_floor {c : Nat} (five : c % 2304 = 2098)
    (nr : ¬ Row314OwnThreeFourFive.Raised c)
    (floor : Floor LowDonors c) :
    old c ≤ Row314CostedPointed.K * c := by
  classical
  have k : 0 < Row314CostedPointed.K := Nat.succ_pos _
  show cost Extra c ≤ Row314CostedPointed.K * c
  by_cases hit : Mark Extra c
  · rw [show cost Extra c = c from Row314CostlyTerminalLift.at_discount hit]
    exact Nat.le_mul_of_pos_left c k
  · rw [show cost Extra c = Row314CostedPointed.K * stock c from
      Row314CostlyTerminalLift.at_retained hit, floor_stock five nr floor]

theorem notRaised_of_certs {f : Form} (ok : HelperOK f) (z : Nat) :
    ¬ Row314OwnThreeFourFive.Raised (eval f z) := by
  have h1 := eval_res2304 ok z
  have h2 := eval_notRaisedRes ok z
  unfold Row314OwnThreeFourFive.Raised
  omega

/-- Helper price admissibility at the old rank, given Floor receipts. -/
theorem admissible_of_floor
    (hfloor : ∀ f ∈ helpers, ∀ z, Floor LowDonors (eval f z)) :
    ∀ f ∈ helpers, ∀ z, old (eval f z) < old (B z) := by
  intro f hf z
  have ok := helperOK_of_mem hf
  have k : 0 < Row314CostedPointed.K := Nat.succ_pos _
  calc old (eval f z)
      ≤ Row314CostedPointed.K * eval f z :=
        old_le_of_floor (eval_res2304 ok z) (notRaised_of_certs ok z)
          (hfloor f hf z)
    _ < Row314CostedPointed.K * (2 ^ 30 * B z) :=
        Nat.mul_lt_mul_of_pos_left (eval_price ok z) k
    _ = old (B z) := (buyer_old z).symm

/-- Label lemma for the abstract path, mirroring
    Row314FundedBasin.label. -/
theorem label_abs {P : Nat -> Prop} {budget x y : Nat}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : ∀ c, 0 < c -> c % 9 = 1 -> old c < budget ->
      ThreeLowPairRank.Q P c)
    (path : PathAbs old budget x y) : P x ↔ P y := by
  induction path with
  | rel h =>
      rcases h with rfl | ⟨pos, one, fit, rfl⟩
      · have hT : ∀ n, T n = shortcutStep n := by
          intro n
          unfold T shortcutStep
          by_cases hn : n % 2 = 0
          · rw [if_pos hn, if_pos (Nat.even_iff.mpr hn)]
          · rw [if_neg hn, if_neg (by
              rw [Nat.even_iff]; exact hn)]
        rw [hT]
        exact inv _
      · exact below _ pos one fit
  | refl x => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Main bridge theorem: Supports on the whole odd-t h=2 chart,
    conditional only on the 82 receipt lemmas packaged as `hfloor`. -/
theorem supports_of_floor
    (hfloor : ∀ f ∈ helpers, ∀ z, Floor LowDonors (eval f z)) (z : Nat) :
    Supports old (B z) (old (B z)) := by
  intro P inv below
  exact label_abs inv below
    (path_all_chart (admissible_of_floor hfloor) z)

#print axioms buyer_old
#print axioms old_le_of_floor
#print axioms supports_of_floor

end CollatzConjecture.H2ForestBridge
