import Collatz.Community.Ledger.Row314CriticalOriginal
import Collatz.Community.Ledger.Row314RequestedPromotion
import Collatz.Community.Ledger.Row314SharperInterval

namespace CollatzConjecture.Row314RequestedExchange
open Row314CriticalOriginal (old L lp)
open Row314CommonRank (parent Guard Below)
open Row314CriticalTransfer (Valid Inv Active Distinct Reached Link)
open Row314RequestedPromotion (fee Shield Buyer Demand tariff positive Callback weight Discounted prices stock)
open Row314CostedPointed (K)
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open ThreeRow224Closed (scale)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 40000
set_option maxHeartbeats 25000000
set_option exponentiation.threshold 4096

def Source (h : ℕ) : Prop :=
  Guard h ∧ Callback h ∧ ¬Row314PaidCrossed.PaidCrossed weight h ∧ ¬Row314BatchSeedCriterion.Covered h

theorem capped : Row314SharperInterval.Capped weight :=
  Row314SharperInterval.capped tariff positive

theorem critical {b : ℕ} (a : Active weight b) : ∃ h, b=parent h ∧ Source h := by
  obtain ⟨⟨pb,ab⟩,P,inv,below,bad⟩ := a
  have basic := Row314RequestedPromotion.purchases (L:=scale) inv
  obtain ⟨h,rfl,guard,cb⟩ := Row314LocalPayment.callback_step inv tariff positive
    (Row314BatchReplay.purchases prices inv basic) pb ab below bad
  exact ⟨h,rfl,guard,cb,fun p => bad (Row314PaidCrossed.pay inv p below),
    fun hit => bad (Row314BatchReplay.cover prices hit inv below)⟩

theorem ordinary {b : ℕ} (one : b%576=82) (shield : Shield b) (nd : ¬Discounted b) :
    weight b=L*b := by
  classical
  have live : Live b := by
    obtain ⟨h,rfl,ev⟩ : ∃ h,b=parent h ∧ h%2=0 := ⟨b/288,by unfold parent; omega,by omega⟩
    exact Row314OwnOneTwinVariableClock.own1_live ev
  have eq : weight b=K*stock scale b := Row314CostlyTerminalLift.at_retained nd
  rw [eq,Row314RequestedPromotion.active live (by omega),Row314RequestedPromotion.shield_fee one shield,
    L,Nat.mul_assoc]
  rfl

theorem actual {b : ℕ} (a : Active weight b) : b%576=82 ∧
    ((Discounted b ∧ weight b=b) ∨ (¬Discounted b ∧ Shield b ∧ weight b=L*b)) := by
  classical
  obtain ⟨h,rfl,_,cb,_⟩ := critical a
  have one := (Row314RequestedPromotion.only_one cb).1
  refine ⟨one,?_⟩
  by_cases hit : Discounted (parent h)
  · exact Or.inl ⟨hit,Row314CostlyTerminalLift.at_discount hit⟩
  have shield := (Row314RequestedPromotion.ordinary_or_discounted cb).resolve_right hit
  exact Or.inr ⟨hit,shield,ordinary one shield hit⟩

theorem separated : Distinct weight := by
  apply Row314CriticalOriginal.distinct
  intro b a
  obtain ⟨one,split⟩ := actual a
  exact ⟨one,split.imp (fun h => h.2) (fun h => h.2.2)⟩

abbrev Match (b y : ℕ) := Link old b weight y

theorem unique_partner {b} (a : Active old b) : ∃! y, Match b y :=
  Row314CriticalTransfer.exists_link a separated

theorem unique_original {y} (a : Active weight y) : ∃! b, Match b y := by
  obtain ⟨b,e,u⟩ := Row314CriticalTransfer.exists_link a Row314CriticalOriginal.original_distinct
  exact ⟨b,e.flip,fun c h => u c h.flip⟩

theorem unchanged {b y : ℕ} (m : Match b y) (ret : weight b≤old b) :
    b=y ∨ (Discounted y ∧ y<old b ∧ old b≤old y) := by
  by_cases eq : b=y
  · exact Or.inl eq
  have cost := m.first_cost
  have up := m.flip.first_cost.trans ret
  obtain ⟨ob,raw|full⟩ := Row314CriticalOriginal.two_original m.active <;>
    obtain ⟨oy,⟨disc,h⟩|⟨_,held,h⟩⟩ := actual m.flip.active
  · rw [h] at up
    exact Or.inr ⟨disc,lt_of_le_of_ne up (fun e => eq (raw.symm.trans e.symm)),cost⟩
  · have cap := Row314CriticalOriginal.cap_shield oy held.1.1
    have x : b=L*y := raw.symm.trans ((le_antisymm (cost.trans cap) (h.symm.le.trans up)))
    exact (Row314CriticalOriginal.cannot_mix ob x).elim
  · rw [h] at up
    exact Or.inr ⟨disc,lt_of_le_of_ne up (fun e => Row314CriticalOriginal.cannot_mix oy (e.trans full)),cost⟩
  · have cap := Row314CriticalOriginal.cap_shield oy held.1.1
    have x : L*b=L*y := full.symm.trans ((le_antisymm (cost.trans cap) (h.symm.le.trans up)))
    exact (eq (Nat.eq_of_mul_eq_mul_left lp x)).elim

/-- A change away from a buyer whose price did not rise can go only
to a newly discounted terminal, strictly across the old threshold. -/
theorem crossing {b y : ℕ} (m : Match b y) (ret : weight b≤old b) (moved : b≠y) :
    Discounted y ∧ weight y=y ∧ y<old b ∧ old b≤old y ∧ weight y<old y := by
  classical
  obtain ⟨hit,lt,le⟩ := (unchanged m ret).resolve_left moved
  have raw : weight y=y := Row314CostlyTerminalLift.at_discount hit
  exact ⟨hit,raw,lt,le,raw.trans_lt (lt.trans_le le)⟩

/-- Retained, still demanded ordinary buyers can only fall in price. -/
theorem retained {b : ℕ} (a : Active old b) (ordinaryB : old b=L*b) (nb : ¬Buyer b) (ask : Demand b) :
    weight b≤old b := by
  classical
  obtain ⟨h,rfl,_,cb,_⟩ := Row314CriticalOriginal.critical a
  have one := (Row314CostedPointed.only_height_one cb).1
  have held : Row314TwoFamilyIndependentFootprints.Shield (parent h) := by
    rcases cb with ⟨rem,_⟩|disc
    · rcases rem.1 with ⟨_,on⟩|⟨five,_⟩
      · exact on
      change (82+288*h)%576=82 at one
      omega
    have eq : old (parent h)=parent h := Row314CostlyTerminalLift.at_discount disc
    exact (Row314CriticalOriginal.cannot_mix one (eq.symm.trans ordinaryB)).elim
  rw [ordinaryB]
  by_cases hit : Discounted (parent h)
  · have eq : weight (parent h)=parent h := Row314CostlyTerminalLift.at_discount hit
    rw [eq]
    exact Nat.le_mul_of_pos_left _ lp
  exact (ordinary one ⟨⟨held,ask⟩,nb⟩ hit).le

theorem displaced {b y : ℕ} (m : Match b y) (different : b≠y) :
    Buyer b ∨ ¬Demand b ∨ old b=b ∨ (Discounted y ∧ weight y=y ∧ y<old b ∧ old b≤old y) := by
  by_cases bb : Buyer b
  · exact .inl bb
  right
  by_cases ask : ¬Demand b
  · exact .inl ask
  have req : Demand b := Classical.byContradiction ask
  rcases (Row314CriticalOriginal.two_original m.active).2 with raw|full
  · exact .inr (.inl raw)
  obtain ⟨x,i,j,k,_⟩ := crossing m (retained m.active full bb req) different
  exact .inr (.inr ⟨x,i,j,k⟩)

/-- When an unmarked old shield buyer is actually promoted, any
ordinary replacement lies in a strict physical interval. -/
theorem window {b y : ℕ} (m : Match b y) (u : old b=L*b)
    (v : weight b=K*(2^128*b)) (different : b≠y) :
    L*b≤old y ∧ ((Discounted y ∧ weight y=y ∧ y<K*(2^128*b)) ∨
      (Shield y ∧ b<y ∧ y<2^98*b)) := by
  have lower := m.first_cost
  rw [u] at lower
  have upper := m.flip.first_cost
  rw [v] at upper
  obtain ⟨one,⟨disc,cost⟩|⟨_,held,cost⟩⟩ := actual m.flip.active
  · rw [cost] at upper
    refine ⟨lower,.inl ⟨disc,cost,lt_of_le_of_ne upper ?_⟩⟩
    intro e
    have four : y=4*(K*(2^126*b)) := by rw [e]; ring
    omega
  have cap := Row314CriticalOriginal.cap_shield one held.1.1
  have le := Nat.le_of_mul_le_mul_left (lower.trans cap) lp
  have high : L*y≤L*(2^98*b) := by
    rw [← cost,show L*(2^98*b)=K*(2^128*b) by unfold L; ring]
    exact upper
  have le' := Nat.le_of_mul_le_mul_left high lp
  refine ⟨lower,.inr ⟨held,lt_of_le_of_ne le different,lt_of_le_of_ne le' ?_⟩⟩
  intro e
  omega

/-- Without any upper bound on the revised price, a displaced
undiscounted original can only move to a terminal or strictly up. -/
theorem upward {b y} (m : Match b y) (full : old b=L*b) (diff : b≠y) :
    (Discounted y ∧ weight y=y) ∨ (Shield y ∧ Demand y ∧ b<y ∧ weight y=L*y) := by
  obtain ⟨oy,discount|⟨_,held,cost⟩⟩ := actual m.flip.active
  · exact .inl discount
  have bound := m.first_cost.trans (Row314CriticalOriginal.cap_shield oy held.1.1)
  rw [full] at bound
  exact .inr ⟨held,held.1.2,lt_of_le_of_ne (Nat.le_of_mul_le_mul_left bound lp) diff,cost⟩

/-- All the secondary comparisons can be discharged at their respective
actual callers. This suffices for the old purchase, even when its two
immediate helper prices are above the old budget. -/
theorem old_pay {P : ℕ → Prop} (inv : Inv P) {b : ℕ} (vb : Valid b)
    (solve : ∀ h, Source h → Match b (parent h) → ∀ F : ℕ → Prop, Inv F →
      Below old F b → Below weight F (parent h) → Q F (parent h))
    (below : Below old P b) : Q P b := by
  apply Row314CriticalTransfer.pay inv vb separated _ below
  intro c m
  obtain ⟨h,rfl,source⟩ := critical m.flip.active
  exact solve h source m

#print axioms capped
#print axioms critical
#print axioms separated
#print axioms unique_partner
#print axioms unique_original
#print axioms crossing
#print axioms retained
#print axioms displaced
#print axioms window
#print axioms upward
#print axioms old_pay
end CollatzConjecture.Row314RequestedExchange
