import Collatz.Community.Ledger.Row314BoardM331ExactPrice
import Collatz.Community.Ledger.Row314M331MiddleDonor
import Collatz.Community.Ledger.Row314Shared54Floor001

namespace CollatzConjecture.Row314T31PureWallet24

open Row314M331MiddleDonor (owner issuer stock owner_budget parent_issuer)
open Row314BoardPrefixRepresentatives (buyer markedIndex)
open Row314DirectAffineCoupons (Form val upper)
open private val_upper from Collatz.Community.Ledger.Row314DirectAffineCoupons

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

abbrev parameter (k : ℕ) : ℕ := 961726633 + 3^20*k
abbrev walletIndex (k : ℕ) : ℕ := 621092561331707 + 2251799813685248*k
private abbrev B : Form := (35287453782820744498,127936296134683656192)
private abbrev D : Form := (187563673034195597512498,680020773533228910772224)
abbrev donor (k : ℕ) : ℕ := 187563673034195597512498+680020773533228910772224*k

private theorem origin (k : ℕ) : owner (parameter k) = val B k := by
  change 23186861362+36691771392*(961726633+3486784401*k) =
    35287453782820744498+127936296134683656192*k
  ring

/-- The natural index on the original b41472_37042[0] fee-one declaration. -/
theorem registration (k : ℕ) : donor k = 269733682+301989888*walletIndex k := by
  unfold donor walletIndex
  ring

theorem stock_at (k : ℕ) : stock (donor k) = donor k := by
  rw [registration]
  exact Row314Shared54Coupons.wallet24 _

/-- Both donor ports terminate literally at the native source after 52 ordinary steps. -/
theorem contacts (k : ℕ) :
    shortcutStep^[52] (donor k) = owner (parameter k) ∧
    shortcutStep^[52] (9*donor k-1) = 9*owner (parameter k)-1 := by
  rw [origin]
  have lower : shortcutStep^[52] (val D k) = val B k :=
    Row314AffineWordReplay.sound 52 D.1 D.2 B.1 B.2 (by decide +kernel) k
  have higher : shortcutStep^[52] (val (upper D) k) = val (upper B) k :=
    Row314AffineWordReplay.sound 52 (upper D).1 (upper D).2 (upper B).1 (upper B).2
      (by decide +kernel) k
  rw [val_upper D (by decide +kernel), val_upper B (by decide +kernel)] at higher
  exact ⟨lower,higher⟩

theorem price (k : ℕ) : stock (donor k) < stock (owner (parameter k)) := by
  rw [stock_at]
  apply Nat.lt_of_lt_of_le _ (owner_budget (parameter k))
  rw [origin]
  change 187563673034195597512498+680020773533228910772224*k <
    36893488147419103232*(35287453782820744498+127936296134683656192*k)
  omega

theorem paid (k : ℕ) : Row314CommonRank.Paid stock (issuer (parameter k)) := by
  apply Or.inr
  apply Or.inr
  apply Or.inl
  rw [parent_issuer]
  have unit : donor k % 9 = 1 := by unfold donor; omega
  have pos : 0 < donor k := by unfold donor; omega
  obtain ⟨lo,hi⟩ := contacts k
  exact ⟨donor k,pos,unit,price k,⟨0,52,lo.symm⟩,⟨0,52,hi.symm⟩⟩

/-- The original marked buyer under its own Below threshold for every natural lift. -/
theorem original (k : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Row314CommonRank.Below Row314CrossedFloorBatchCriterion.weight P
      (buyer (markedIndex (parameter k)))) : ThreeLowPairRank.Q P (buyer (markedIndex (parameter k))) :=
  Row314BoardM331ExactPrice.physical inv (parameter k) (Or.inl (paid k)) below

#print axioms registration
#print axioms stock_at
#print axioms contacts
#print axioms price
#print axioms paid
#print axioms original
end CollatzConjecture.Row314T31PureWallet24
