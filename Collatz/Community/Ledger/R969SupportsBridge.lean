-- R=969 mod1024 forest bridge discharge (part lean-b13272598d5a;
-- payload n-5ae19bbac0, chunks n-b61902a33d, kelvinleung component
-- method; H2 pattern lean-07341076766a / lean-4ca348f94da8).
-- Verification/formalization only, not a new mechanism. No callback
-- is discharged by these files alone: Supports on this family still
-- composes into Row314Ray40ThreeGates.Remaining via pay_if_original,
-- and deusalter lean-55665fb21bb7 / kelvinleung lean-5e87057a20e0
-- are not duplicated.
import Collatz.Community.Ledger.R969ForestAssembly
import Collatz.Community.Ledger.R969Receipts
import Collatz.Community.Ledger.RayFortyClass1841
import Collatz.Community.Ledger.Row314FundedBasin
import Collatz.Community.Ledger.Row314LocalizedFootprints
import Collatz.Community.Ledger.Row314PrepaidFrontier
import Collatz.Community.Ledger.Row314StratifiedPrice

namespace CollatzConjecture.R969SupportsBridge
open R969Forest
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
    B z = 27023769890578 + 21134460321792 * (969 + 1024 * z) := by
  unfold B eval Bform
  ring

/-- Buyer stock on this family, mirroring RayFortyClass1841.buyer. -/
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
      (Row314RepriceLower.DirectImages.ray40 (969 + 1024 * z))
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

/-- Supports on the whole R=969 mod1024 family, conditional only
    on the receipt hypothesis. -/
theorem supports_of_floor
    (hfloor : ∀ f ∈ helpers, ∀ z, Floor LowDonors (eval f z)) (z : Nat) :
    Supports old (B z) (old (B z)) := by
  intro P inv below
  exact label_abs inv below
    (path_all_chart (admissible_of_floor hfloor) z)

/-- Supports unconditional on receipts (hfloor discharged in
    R969Receipts). Remaining composition into
    Row314Ray40ThreeGates.Remaining via pay_if_original is
    separate; no callback is discharged here. -/
theorem supports_all (z : Nat) :
    Supports old (B z) (old (B z)) :=
  supports_of_floor CollatzConjecture.R969Receipts.hfloor z

/-- Paid form once the pay_if_original composition is supplied. -/
theorem paid_of_supports {Paid : Nat -> Prop}
    (hpay : ∀ z, Supports old (B z) (old (B z)) -> Paid (B z)) (z : Nat) :
    Paid (B z) :=
  hpay z (supports_all z)

#print axioms buyer_old
#print axioms old_le_of_floor
#print axioms supports_of_floor
#print axioms supports_all
end CollatzConjecture.R969SupportsBridge
