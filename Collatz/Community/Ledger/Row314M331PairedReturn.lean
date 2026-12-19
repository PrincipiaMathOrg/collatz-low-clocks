import Collatz.Ledger.MixedResiduesMore
import Collatz.Community.Ledger.Row314M331MiddleDonor
import Collatz.Community.Ledger.Row314M331ReturnLicence

namespace CollatzConjecture.Row314M331PairedReturn
open Row314M331MiddleDonor (owner issuer stock owner_budget parent_issuer)
open Row314CommonRank (Paid)
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000
abbrev phase (n : ℕ) := 402367854764929320+450283905890997363*n
abbrev helper (n : ℕ) := 3875210833135512287893409054866+4336691038887272466836417937408*n

private theorem segment (k a s d b e n : ℕ) (hs : s=2^k*d)
    (ha : shortcutStep^[k] a=b) (hd : shortcutSlope k a*d=e) :
    shortcutStep^[k] (a+s*n) = b+e*n := by
  rw [hs,Nat.mul_assoc,shortcutIterate_add_pow,ha,←Nat.mul_assoc,hd]

theorem lower (n : ℕ) : shortcutStep^[54] (helper n) = (owner (phase n)) := by
  have origin : (helper n) = 3875210833135512287893409054866+4336691038887272466836417937408*n := by rfl
  rw [origin]
  rw [show 54=36+18 by decide, Function.iterate_add_apply,
    segment 18 3875210833135512287893409054866 4336691038887272466836417937408 16543163447903718821855232 872906969016337833739539761662 976857258435266692711729594368 n (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rw [show 36=18+18 by decide, Function.iterate_add_apply,
    segment 18 872906969016337833739539761662 976857258435266692711729594368 3726414712658945818755072 1769632539829298380662440301814 1980369561310182824865014218752 n (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rw [segment 18 1769632539829298380662440301814 1980369561310182824865014218752 7554510350456935214481408 14763589342524244531664874802 16521714136449317314070839296 n (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  dsimp [owner,phase]; omega

theorem upper (n : ℕ) : shortcutStep^[54] (9*(helper n)-1) = (9*(owner (phase n))-1) := by
  have origin : (9*(helper n)-1) = 34876897498219610591040681493793+39030219349985452201527761436672*n := by dsimp [helper]; omega
  rw [origin]
  rw [show 54=36+18 by decide, Function.iterate_add_apply,
    segment 18 34876897498219610591040681493793 39030219349985452201527761436672 148888471031133469396697088 872906969016337833739539761663 976857258435266692711729594368 n (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rw [show 36=18+18 by decide, Function.iterate_add_apply,
    segment 18 872906969016337833739539761663 976857258435266692711729594368 3726414712658945818755072 15926692858463685425961962716318 17823326051791645423785127968768 n (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rw [segment 18 15926692858463685425961962716318 17823326051791645423785127968768 67990593154112416930332672 132872304082718200784983873217 148695427228043855826637553664 n (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  dsimp [owner,phase]; omega

theorem actual_stock (k : ℕ) : stock (Row314M331ReturnLicence.donor k) =
    2^30 * Row314M331ReturnLicence.donor k := by
  exact TwoHelperCatalogCarry.at_one (R:=Row314TwoFamilyIndependentFootprints.CheapSix)
    (A:=Row314LocalizedFootprints.LowDonors) (X:=Row314TwoFamilyIndependentFootprints.Donors)
    Row314OwnOneFullGradeTable.grade ThreeRow224Closed.scale _ (by dsimp [Row314M331ReturnLicence.donor]; omega)
    (Row314M331ReturnLicence.shield k)

/-- Any finite paired itinerary with this same last Carry licence pays at the owner. -/
theorem pay_itinerary (s k h : ℕ)
    (lo : shortcutStep^[h] (Row314M331ReturnLicence.donor k) = owner s)
    (hi : shortcutStep^[h] (9*Row314M331ReturnLicence.donor k-1) = 9*owner s-1)
    (bound : 2^30*Row314M331ReturnLicence.donor k < 2^65*owner s) :
    Paid stock (issuer s) := by
  apply Or.inr; apply Or.inr; apply Or.inl
  rw [parent_issuer]
  refine ⟨Row314M331ReturnLicence.donor k, by dsimp [Row314M331ReturnLicence.donor]; omega,
    by dsimp [Row314M331ReturnLicence.donor]; omega,
    (actual_stock k).trans_lt (bound.trans_le (owner_budget _)), ⟨0,h,?_⟩, ⟨0,h,?_⟩⟩
  · exact lo.symm
  · exact hi.symm

/-- A chain records the two physical contacts and the size inequality at each return. -/
def ReturnChain : ℕ → ℕ → ℕ → Prop
  | 0, d, c => d = c
  | k+1, d, c => ∃ z, shortcutStep^[30] d = z ∧
      shortcutStep^[30] (9*d-1) = 9*z-1 ∧ d ≤ z ∧ ReturnChain k z c

theorem chain_contacts {k d c : ℕ} (chain : ReturnChain k d c) :
    shortcutStep^[30*k] d = c ∧ shortcutStep^[30*k] (9*d-1) = 9*c-1 ∧ d ≤ c := by
  induction k generalizing d with
  | zero =>
    change d = c at chain
    subst d
    exact ⟨rfl,rfl,le_rfl⟩
  | succ k ih =>
    obtain ⟨z,lo,hi,smaller,rest⟩ := chain
    obtain ⟨left,right,bound⟩ := ih rest
    rw [Nat.mul_succ, Function.iterate_add_apply, Function.iterate_add_apply, lo, hi]
    exact ⟨left,right,smaller.trans bound⟩

/-- Only the final donor needs the Carry licence. The first connector supplies the budget. -/
theorem paid_chain (s c b k : ℕ) (lo : shortcutStep^[24] c = owner s)
    (hi : shortcutStep^[24] (9*c-1) = 9*owner s-1)
    (budget : 2^30*c < 2^65*owner s)
    (chain : ReturnChain b (Row314M331ReturnLicence.donor k) c) :
    Paid stock (issuer s) := by
  obtain ⟨left,right,smaller⟩ := chain_contacts chain
  apply pay_itinerary s k (24+30*b)
  · rw [Function.iterate_add_apply,left,lo]
  · rw [Function.iterate_add_apply,right,hi]
  · exact (Nat.mul_le_mul_left _ smaller).trans_lt budget

theorem paid (n : ℕ) : Paid stock (issuer (phase n)) := by
  let k := 251522386359710+281474976710656*n
  have e : Row314M331ReturnLicence.donor k = helper n := by dsimp [Row314M331ReturnLicence.donor,helper,k]; omega
  apply pay_itinerary (phase n) k 54
  · rw [e]; exact lower n
  · rw [e]; exact upper n
  · rw [e]; dsimp [phase,helper,owner]; omega

theorem not_residual (F Keep Extra : ℕ → Prop) (n : ℕ) :
    ¬Row314CostedPointed.Residual Row314FootRank.high Row314TwoFamilyIndependentPointed.fee
      F Keep Extra (issuer (phase n)) :=
  fun residual => residual.2.2.2.1 (paid n)

end CollatzConjecture.Row314M331PairedReturn
