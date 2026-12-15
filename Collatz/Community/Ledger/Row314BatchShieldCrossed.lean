import Collatz.Community.Ledger.Row314BatchShieldGeometry
import Collatz.Community.Ledger.Row314BatchSiblingCriterion
import Collatz.Community.Ledger.Row314BatchBinaryCrossedPurchases
import Collatz.Community.Ledger.Row314ShieldOutsideAtMiddle

namespace CollatzConjecture.Row314BatchShieldCrossed

open Row314CommonRank (parent Below Guard Paid)
open Row314BatchPointed (Callback weight)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314CrossedBinaryBook (buyer helper p)
open Row314BatchRetainedShield (stock)
open ThreeRow224Closed (scale)
open ThreeLowPairRank (Q)
open private positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
open private shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield
open private empty_promotion from Collatz.Community.Ledger.Row314BatchPointed
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option exponentiation.threshold 2048
set_option maxRecDepth 20000

/-- A bare-terminal exclusion is independent of which residual owners qualify for a discount. -/
theorem unmarked {s m r c : ℕ} {rate : ℕ → ℕ} {F keep extra : ℕ → Prop}
    (reg : (m,r) ∈ Row314BatchShieldGeometry.charts) (addr : c % m = r) :
    ¬Row314CostedPointed.Discounted s rate F keep extra c := by
  rintro ⟨_,h,_,_,_,⟨z,_,used,_⟩,_⟩
  exact Row314BatchShieldGeometry.terminals Row314BatchShieldGeometry.safe used reg addr

noncomputable abbrev cost (extra : ℕ → Prop) :=
  Row314CostedPointed.weight Row314FootRank.high fee Shield Keep extra

theorem stock_below {extra P : ℕ → Prop} {c m r : ℕ}
    (reg : (m,r) ∈ Row314BatchShieldGeometry.charts) (addr : c % m = r)
    (below : Below (cost extra) P c) : Below stock P c := by
  classical
  exact Row314OwnTwoLift.subset_old_below Row314CostlyTerminalLift.admissible
    (Nat.succ_pos _) (fun _ _ => positive _) (unmarked reg addr) below

/-- The full physical direct Shield ray 29 misses every primitive graph terminal. -/
theorem ray29 {extra : ℕ → Prop} (u : ℕ) :
    ¬Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep extra
      (5004055690642+2972033482752*u) :=
  unmarked (m:=2038431744) (r:=1744190866) (by decide) (by omega)

abbrev binaryParam (u : ℕ) := 1318+2187*u

/-- The registered direct Shield helper has smaller stock price on the entire phase. -/
theorem binary_stock (u : ℕ) (hit : Row314CrossedBinaryBook.Covered (binaryParam u)) :
    Original54CrossedRank.Swapped stock (buyer (binaryParam u)) := by
  obtain ⟨b,c⟩ := Row314BatchBinaryCrossedPurchases.images (.row29 u)
  have bw : stock (buyer (binaryParam u)) = 2^30 * buyer (binaryParam u) :=
    shield_stock (by simp only [buyer,p,binaryParam]; omega) (Row314CarrySixShield.direct b)
  have cw : stock (helper (binaryParam u)) = 2^30 * helper (binaryParam u) :=
    shield_stock (by simp only [helper,p,binaryParam]; omega) (Row314CarrySixShield.direct c)
  have cheap : stock (helper (binaryParam u)) < stock (buyer (binaryParam u)) := by
    rw [cw,bw]
    simp only [buyer,helper,p,binaryParam]
    omega
  exact Row314CrossedBinaryBook.swap hit cheap

/-- Every cell of the checked varying-clock book on the third ternary phase buys
the physical direct Shield helper at any costed rank with this stock tariff. -/
theorem binary {extra P : ℕ → Prop} (inv : ∀ b, P b ↔ P (shortcutStep b)) (u : ℕ)
    (hit : Row314CrossedBinaryBook.Covered (binaryParam u))
    (below : Below (cost extra) P (buyer (binaryParam u))) : Q P (buyer (binaryParam u)) := by
  apply Original54CrossedRank.buy inv (binary_stock u hit)
  apply stock_below (m:=2038431744) (r:=1744190866) (by decide) _ below
  simp only [buyer,p,binaryParam]
  omega

/-- A whole explicit subprogression of the binary payment, with no book hypothesis. -/
theorem fixed {extra P : ℕ → Prop} (inv : ∀ b, P b ↔ P (shortcutStep b)) (u : ℕ)
    (below : Below (cost extra) P (buyer (binaryParam (1+8*u)))) :
    Q P (buyer (binaryParam (1+8*u))) := by
  apply binary inv _ _ below
  refine ⟨⟨1,3⟩,List.mem_cons_self ..,?_⟩
  change (1318+2187*(1+8*u))%8=1
  omega

/-- Transfer the externally proved crossed stock purchase on the 729/591 Shield. -/
theorem shield729 {extra P : ℕ → Prop} (inv : ∀ b, P b ↔ P (shortcutStep b)) (z : ℕ)
    (below : Below (cost extra) P (parent (Row314ShieldCatalogueCoverage.index (2+2^119*z)))) :
    Q P (parent (Row314ShieldCatalogueCoverage.index (2+2^119*z))) := by
  have addr : parent (Row314ShieldCatalogueCoverage.index (2+2^119*z)) % 8153726976 = 2117954962 := by
    simp only [parent,Row314ShieldCatalogueCoverage.index]
    omega
  have old := stock_below (m:=8153726976) (r:=2117954962) (by decide) addr below
  apply Row314ShieldOutsideAtMiddle.crossed_buys inv (fun _ => False) scale z
  simpa only [empty_promotion] using old

def Cut (h : ℕ) : Prop :=
  (∃ u, parent h=buyer (binaryParam u) ∧ Row314CrossedBinaryBook.Covered (binaryParam u)) ∨
    Row314ShieldOutsideAtMiddle.CrossedCut h

theorem cut_pay {extra P : ℕ → Prop} {h : ℕ} (inv : ∀ b, P b ↔ P (shortcutStep b))
    (hit : Cut h) (below : Below (cost extra) P (parent h)) : Q P (parent h) := by
  rcases hit with ⟨u,eq,book⟩ | ⟨z,rfl⟩
  · rw [eq] at below ⊢
    exact binary inv u book below
  · exact shield729 inv z below

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Guard h → Callback h → ¬Paid weight h → ¬Row314BatchSeedCriterion.Covered h →
    ¬Row314Cell28ThreeGates.Whole h → ¬Row314MiddleThreeFloorCuts.Selected h →
    ¬Row314BatchSiblingCircuits.Cut (parent h) → ¬Cut h → Below weight P (parent h) → Q P (parent h)

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ b, P b ↔ P (shortcutStep b)) :
    Row314BatchSiblingCriterion.Remaining P ↔ Remaining P := by
  constructor
  · intro all h g cb np nc nw ns nsib _ below
    exact all h g cb np nc nw ns nsib below
  · intro rest h g cb np nc nw ns nsib below
    by_cases hit : Cut h
    · exact cut_pay (extra:=Row314BatchPointed.Extra) inv hit below
    exact rest h g cb np nc nw ns nsib hit below

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314BatchSiblingCriterion.open_steps_iff.trans (remaining_iff invariant)

#print axioms unmarked
#print axioms stock_below
#print axioms ray29
#print axioms binary_stock
#print axioms binary
#print axioms fixed
#print axioms shield729
#print axioms cut_pay
#print axioms open_steps_iff
end CollatzConjecture.Row314BatchShieldCrossed
