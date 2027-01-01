/- Thin ledger bridge for the R=329 mod512 forest assembly.
   Payload/method: kelvinleung 2590-pool / component method
   (n-9cc7af5aae), R=329 whole-family arithmetic cover
   n-a00d1bf322 (14405 leaves depth<=28, 1885 used helpers:
   1290 Interior / 571 Called / 18 Floor127 / 6 Direct, 345
   distinct receipt references).  Standalone assembly:
   R329ForestData (img-endpoint checker + soundness) +
   R329ForestRefs + R329Helpers01..10 (receipt arithmetic) +
   R329HelperIndex + 306 leaf chunks (50 leaves each, local
   endpoint tables) + R329Cover00..31 (dyadic cover per
   z%32 class) + R329ForestAssembly (abstract PathAbs);
   receipt discharge: R329ForestReceiptLemmas +
   R329ForestReceipts1/2/3 (345 generated reference cases).
   This file: hfloor for all 1885 helpers; price admissibility
   via RayFortyClass1841.floor_stock + wallet (buyer at
   R=329+512z, terminal residue 280260370 mod 18345885696);
   Supports old (B z) (old (B z)) for all z; pay composition
   via Row314OriginalWallet.pay_if_original at
   Row314ResidualBuyerRank.rank.  With R=73 this would cover
   R=73 mod256 once both bridges are Lean-landed.
   Attribution: mechanism/pool kelvinleung; verification/
   formalization by Terry, not a new mechanism.  Coordinate
   with deusalter lean-55665fb21bb7 (all-R generic checker)
   and kelvinleung lean-5e87057a20e0 (single-rank landing):
   this per-class forest is a fallback/test case, not a
   duplicate all-R statement.  No callback is discharged
   until Lean-landed, and even then only the R=329 mod512
   slice of ray 40 is paid; Remaining stays open. -/
import Collatz.Community.Ledger.R329ForestReceipts1
import Collatz.Community.Ledger.R329ForestReceipts2
import Collatz.Community.Ledger.R329ForestReceipts3
import Collatz.Community.Ledger.RayFortyClass1841
import Collatz.Community.Ledger.Row314FundedBasin
import Collatz.Community.Ledger.Row314LocalizedFootprints
import Collatz.Community.Ledger.Row314OriginalWallet
import Collatz.Community.Ledger.Row314PrepaidFrontier
import Collatz.Community.Ledger.Row314StratifiedPrice

namespace CollatzConjecture.R329ForestBridge

open R329Forest
open Row314CertifiedBudgetRank (Supports)
open Row314LocalizedFootprints (LowDonors)
open Row314PrepaidFrontier (old)
open Row314StratifiedPrice (Floor)
open RayFortyClass1841 (Mark cost floor_stock stock)
open private shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

theorem ref_floor {idx : Nat} (hidx : idx < 345) {f : Form} {z : Nat}
    (h : receiptOk f (refsData.getD idx defaultRef) = true) :
    Floor LowDonors (eval f z) := by
  by_cases h115 : idx < 115
  · exact ref_floor_part1 (Nat.zero_le idx) h115 h
  · by_cases h230 : idx < 230
    · exact ref_floor_part2 (by omega) h230 h
    · exact ref_floor_part3 (by omega) hidx h

/-- hfloor discharged: every one of the 1885 helper values is
    Floor LowDonors on the whole family. -/
theorem hfloor_all : ∀ f ∈ helpers, ∀ z, Floor LowDonors (eval f z) := by
  intro f hf z
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hf
  exact ref_floor (row_cert_of_mem hrow).2.2.2.2.2
    (receiptOk_of_mem hrow)

theorem B_mod576 (z : Nat) : B z % 576 = 82 := by
  unfold B eval Bform
  omega

theorem B_mod_chart (z : Nat) : B z % 18345885696 = 280260370 := by
  unfold B eval Bform
  omega

/-- Buyer stock on this chart, mirroring RayFortyClass1841.buyer
    (B z is the ray-40 buyer at R = 329 + 512z). -/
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
      (Row314RepriceLower.DirectImages.ray40 (329 + 512 * z))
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

/-- Helper price admissibility at the old rank (hpay price half). -/
theorem admissible_all :
    ∀ f ∈ helpers, ∀ z, old (eval f z) < old (B z) := by
  intro f hf z
  have ok := helperOK_of_mem hf
  have k : 0 < Row314CostedPointed.K := Nat.succ_pos _
  calc old (eval f z)
      ≤ Row314CostedPointed.K * eval f z :=
        old_le_of_floor (eval_res2304 ok z) (notRaised_of_certs ok z)
          (hfloor_all f hf z)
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

/-- Main bridge theorem: Supports on the whole R=329 mod512 family,
    unconditional (receipts + admissibility discharged above). -/
theorem supports_all (z : Nat) : Supports old (B z) (old (B z)) := by
  intro P inv below
  exact label_abs inv below (path_all admissible_all z)

/-- Pay composition at the residual buyer rank: this family is
    paid whenever Below rank holds, via pay_if_original.  This is
    the R=329 mod512 slice only; it does not discharge Remaining. -/
theorem pay_all {P : Nat -> Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : Nat) :
    Row314CommonRank.Below Row314ResidualBuyerRank.rank P (B z) ->
      ThreeLowPairRank.Q P (B z) := by
  apply Row314OriginalWallet.pay_if_original inv
  intro hprev below
  have hsupp : Supports Row314ExternalBudget.previous (B z)
      (Row314ExternalBudget.previous (B z)) := by
    rw [hprev]
    exact Row314OriginalWallet.supports_iff.mpr (supports_all z)
  have hbelow : Row314CommonRank.Below Row314ExternalBudget.previous
        P (B z) -> ThreeLowPairRank.Q P (B z) := by
    intro hb
    exact hsupp P inv hb
  exact (Row314CertifiedBudgetRank.step_iff inv (B z)).mp hbelow below

#print axioms hfloor_all
#print axioms supports_all
#print axioms pay_all

end CollatzConjecture.R329ForestBridge
