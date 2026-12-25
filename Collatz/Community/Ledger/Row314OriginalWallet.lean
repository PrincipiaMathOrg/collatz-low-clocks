-- Community port of Collatz/Ledger/Row314OriginalWallet.lean (core file by anton): only `Collatz.Ledger` imports switched to their Community copies.
import Collatz.Community.Ledger.Row314ResidualBuyerRank

namespace CollatzConjecture.Row314OriginalWallet
open Row314ResidualBuyerRank (rank Live)
open Row314ExternalBudget (previous)
open Row314PrepaidFrontier (old)
open Row314CertifiedBudgetRank (Supports)
open Row314FundedBasin (Path)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)

/-- Target and absolute budget may be unrelated. Every physically repriced
    helper can be expanded within that same absolute budget, in either graph. -/
theorem supports_iff {W : ℕ → ℕ} {c B : ℕ} :
    Supports (Row314PrepaidRank.weight W) c B ↔ Supports W c B := by
  classical
  constructor
  · intro after P inv avail
    apply after P inv
    intro y yp yu cost
    by_cases prepaid : y≤W y ∧ Row314PrepaidRank.Certificate W y
    · rw [Row314PrepaidRank.at_prepaid prepaid.1 prepaid.2] at cost
      exact prepaid.2 P inv (fun d dp du charge => avail d dp du (charge.trans cost))
    · exact avail y yp yu (by simpa [Row314PrepaidRank.weight,prepaid] using cost)
  · intro before P inv avail
    exact before P inv (fun y yp yu fee => avail y yp yu ((Row314PrepaidRank.le_old W y).trans_lt fee))

/-- On a real buyer, the exact present-rank test for any positive
    admissible helper outside the residual is connectivity in the old Batch
    graph with one absolute wallet, including the formerly cheap case. -/
theorem purchase_iff {b c : ℕ} (buyer : Live b) (settled : ¬Live c) (cp : 0<c) (cu : c%9=1) :
    rank c<rank b ↔ Path old (previous b) c (9*c-1) := by
  rw [←Row314FundedBasin.supports_iff_path,←supports_iff]
  constructor
  · intro fee
    rcases (Row314BudgetRankFusion.edge (not_not_intro buyer)).mp fee with cheaper|⟨_,support⟩
    · exact fun _ _ available => available c cp cu cheaper
    · exact support
  · exact Row314ResidualBuyerRank.off_source buyer settled

/-- A true inductive failure at the latest rank retains the original
    Batch wallet, irrespective of the helper's physical phase. -/
theorem failed_retains {b : ℕ} {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : Below rank P b) (failure : ¬Q P b) : previous b=old b := by
  classical
  by_cases changed : b≤old b ∧ Row314PrepaidRank.Certificate old b
  · exfalso
    apply failure
    apply (Row314CertifiedBudgetRank.step_iff inv b).mp ?_ below
    intro prev
    apply changed.2 P inv
    intro c cp cu fit
    exact prev c cp cu ((Row314PrepaidRank.le_old old c).trans_lt
      (fit.trans_eq (Row314PrepaidRank.at_prepaid changed.1 changed.2).symm))
  · change Row314PrepaidRank.weight old b=old b
    simp [Row314PrepaidRank.weight,changed]

/-- A proof of original-budget support suffices even when the actual
    buyer was physically repriced. In that case its certificate pays it directly. -/
theorem pay_if_original {b : ℕ} {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (action : previous b=old b → Below rank P b → Q P b) : Below rank P b → Q P b := by
  intro below
  by_contra failure
  exact failure (action (failed_retains inv below failure) below)

#print axioms supports_iff
#print axioms purchase_iff
#print axioms failed_retains
#print axioms pay_if_original
end CollatzConjecture.Row314OriginalWallet
