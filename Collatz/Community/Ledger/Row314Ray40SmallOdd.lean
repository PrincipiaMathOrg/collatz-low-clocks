-- Community port of Collatz/Ledger/Row314Ray40SmallOdd.lean (core file by anton): only `Collatz.Ledger` imports switched to their Community copies.
import Collatz.Community.Ledger.Row314Ray40ThreeGates
import Collatz.Community.Ledger.Row314OriginalWallet

namespace CollatzConjecture.Row314Ray40SmallOdd
open Row314Ray40Expanded (caller)
open ThreeHeightSixGateCertificates (Form value)
open Row314ResidualBuyerRank (rank Live)
open Row314CertifiedBudgetRank (Supports)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open private endpoints_labels from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

def helper : Form := ⟨17833634335, 13947137604⟩

theorem size (t : ℕ) : 0 < value helper t ∧ value helper t % 9 = 1 ∧
    value helper t % 4 = 3 ∧ 1515 * value helper t < value caller t := by
  dsimp only [value, helper, caller]
  omega

/-- Both arms of the same physical helper coincide with the original arms.
    Either comparison can therefore replace the other for any invariant. -/
theorem comparison {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (t : ℕ) :
    Q P (value caller t) ↔ Q P (value helper t) := by
  obtain ⟨bl,bu⟩ := endpoints_labels inv (f:=caller) (k:=t) (j:=30) (by decide) (by decide)
  obtain ⟨cl,cu⟩ := endpoints_labels inv (f:=helper) (k:=t) (j:=2) (by decide) (by decide)
  have lo : ThreeHeightSixGateCertificates.endpoint caller 30 =
      ThreeHeightSixGateCertificates.endpoint helper 2 := by decide +kernel
  have hi : ThreeHeightSixGateCertificates.endpoint (ThreeHeightSixGateCertificates.upper caller) 30 =
      ThreeHeightSixGateCertificates.endpoint (ThreeHeightSixGateCertificates.upper helper) 2 := by decide +kernel
  rw [lo] at bl
  rw [hi] at bu
  exact iff_congr (bl.trans cl.symm) (bu.trans cu.symm)

theorem support_iff (W : ℕ → ℕ) (k t : ℕ) :
    Supports W (value caller t) k ↔ Supports W (value helper t) k := by
  exact ⟨fun h P inv below => (comparison inv t).mp (h P inv below),
         fun h P inv below => (comparison inv t).mpr (h P inv below)⟩

theorem pay {P : ℕ → Prop} {W : ℕ → ℕ} (inv : ∀ n,P n ↔ P (shortcutStep n)) (t : ℕ)
    (price : W (value helper t) < W (value caller t)) (below : Below W P (value caller t)) :
    Q P (value caller t) :=
  (comparison inv t).mpr (below _ (size t).1 (size t).2.1 price)

theorem physical {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : Below id P (value caller t)) : Q P (value caller t) := by
  apply pay inv t _ below
  have h := (size t).2.2.2
  change value helper t < value caller t
  omega

/-- On the current rank the single strict price is equivalent to an arbitrary
    certificate for the caller inside the actual predecessor wallet. -/
theorem price_iff (t : ℕ) (live : Live (value caller t)) :
    rank (value helper t) < rank (value caller t) ↔
    Supports Row314PrepaidFrontier.old (value caller t) (Row314ExternalBudget.previous (value caller t)) := by
  have outside : ¬Live (value helper t) := by
    intro enters
    have h := (Row314ResidualBuyerRank.live_facts enters).1
    have m := (size t).2.2.1
    omega
  rw [Row314OriginalWallet.purchase_iff live outside (size t).1 (size t).2.1,
      ←Row314FundedBasin.supports_iff_path, support_iff]

#print axioms size
#print axioms comparison
#print axioms support_iff
#print axioms pay
#print axioms physical
#print axioms price_iff
end CollatzConjecture.Row314Ray40SmallOdd
