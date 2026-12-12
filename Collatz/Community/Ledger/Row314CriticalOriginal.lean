import Collatz.Community.Ledger.Row314CriticalTransfer
import Collatz.Community.Ledger.Row314LocalPayment
import Collatz.Community.Ledger.Row314Ray40Price
import Collatz.Community.Ledger.Row314Ray40Requests

namespace CollatzConjecture.Row314CriticalOriginal

open Row314CommonRank (Guard parent Below)
open Row314CriticalTransfer (Active Distinct)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix Donors)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314OwnOneFullGradeTable (grade)
open Row314Ray40Price (buyer)
open Row314CostedPointed (K)
open ThreeRow224Closed (scale)
open ThreeRow224Price (Live)
open private tariff positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
open private stock Callback Discounted Extra purchases cover from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 4096

noncomputable abbrev old := Row314CrossedFloorBatchCriterion.weight
abbrev L := K*2^30
theorem lp : 0<L := Nat.mul_pos (Nat.succ_pos _) (by decide)

def Two (V : ℕ → ℕ) (b : ℕ) : Prop := b%576=82 ∧ (V b=b ∨ V b=L*b)

theorem cannot_mix {x y : ℕ} (one : x%576=82) (eq : x=L*y) : False := by
  have form : x=4*(K*2^28*y) := by rw [eq]; unfold L; ring
  omega

theorem distinct {V : ℕ → ℕ} (two : ∀ ⦃x⦄, Active V x → Two V x) : Distinct V := by
  intro x y ax ay eq
  obtain ⟨ox,sx⟩ := two ax
  obtain ⟨oy,sy⟩ := two ay
  rcases sx with sx|sx <;> rcases sy with sy|sy <;> rw [sx,sy] at eq
  · exact eq
  · exact (cannot_mix ox eq).elim
  · exact (cannot_mix oy eq.symm).elim
  exact Nat.eq_of_mul_eq_mul_left lp eq

theorem critical {b} (a : Active old b) :
    ∃ h, b=parent h ∧ Guard h ∧ Callback h ∧ ¬Row314PaidCrossed.PaidCrossed old h ∧
      ¬Row314BatchSeedCriterion.Covered h := by
  obtain ⟨⟨pb,ab⟩,P,inv,below,bad⟩ := a
  obtain ⟨h,rfl,guard,cb⟩ :=
    Row314LocalPayment.callback_step inv tariff positive (purchases inv) pb ab below bad
  exact ⟨h,rfl,guard,cb,fun p => bad (Row314PaidCrossed.pay inv p below),
    fun hit => bad (cover hit inv below)⟩

theorem at_shield {b} (one : b%576=82) (held : Shield b) (nd : ¬Discounted b) :
    old b=L*b := by
  classical
  have live : Live b := by
    obtain ⟨h,eq,ev⟩ : ∃ h, b=parent h ∧ h%2=0 := ⟨b/288,by unfold parent; omega,by omega⟩
    rw [eq]
    exact Row314OwnOneTwinVariableClock.own1_live ev
  have ret : old b=K*stock b := Row314CostlyTerminalLift.at_retained nd
  have eq : stock b=fee b*b := ThreeRow314Price.at_open314 live (by omega)
  rw [ret,eq,fee,Row314TwoFamilyPrice.off_six grade (by omega),
    Row314FlexiblePrice.at_low grade one held,L,Nat.mul_assoc]
  rfl

theorem cap_shield {b} (one : b%576=82) (held : Shield b) : old b ≤ L*b := by
  classical
  by_cases hit : Discounted b
  · have eq : old b=b := Row314CostlyTerminalLift.at_discount hit
    rw [eq]
    exact Nat.le_mul_of_pos_left _ lp
  exact (at_shield one held hit).le

theorem two_original {b} (a : Active old b) : Two old b := by
  classical
  obtain ⟨h,rfl,_,cb,_⟩ := critical a
  have one := (Row314CostedPointed.only_height_one cb).1
  refine ⟨one,?_⟩
  by_cases hit : Discounted (parent h)
  · exact Or.inl (Row314CostlyTerminalLift.at_discount hit)
  have held : Shield (parent h) := by
    rcases (cb.resolve_right hit).1.1 with ⟨_,held⟩|⟨five,_⟩
    · exact held
    change (82+288*h)%576=82 at one
    omega
  exact Or.inr (at_shield one held hit)

theorem original_distinct : Distinct old := distinct (fun _ h => two_original h)

theorem original_buyer (t : ℕ) : old (buyer t)=L*buyer t := by
  apply at_shield (by omega) (Row314CarrySixShield.direct (.ray40 t))
  rintro ⟨_,h,_,_,_,term,_⟩
  exact Row314Ray40Requests.no_terminal h t term

#print axioms critical
#print axioms original_distinct
#print axioms original_buyer
end CollatzConjecture.Row314CriticalOriginal
