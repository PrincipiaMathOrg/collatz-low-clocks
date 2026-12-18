import Collatz.Community.Ledger.Row314CriticalOriginal
import Collatz.Community.Ledger.Row314Ray40Batch

namespace CollatzConjecture.Row314Ray40Exchange
open Row314CriticalOriginal (old L lp)
open Row314CommonRank (parent Guard Below)
open Row314CriticalTransfer (Valid Inv Active Distinct Reached Link)
open Row314Ray40Price (fee Shield buyer Buyer left right tariff positive)
open Row314Ray40Batch (weight Source Discounted prices orders price_left price_right price_B)
open Row314CostedPointed (K)
open ThreeLowPairRank (Q)
open ThreeRow224Closed (scale)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 4096

/-- At a strict cut an unsupported comparison of the new rank is
itself an unmarked surviving source or a selected costly terminal. -/
theorem critical {b : ℕ} (a : Active weight b) : ∃ h, b=parent h ∧ Source h := by
  obtain ⟨⟨pb,ab⟩,P,inv,below,bad⟩ := a
  have basic := Row314Ray40Bridge.purchases (L:=scale) inv
  obtain ⟨h,rfl,guard,cb⟩ := Row314LocalPayment.callback_step inv tariff positive
    (Row314BatchReplay.purchases prices inv basic) pb ab below bad
  exact ⟨h,rfl,guard,cb,fun p => bad (Row314PaidCrossed.pay inv p below),
    fun hit => bad (Row314BatchReplay.cover prices hit inv below),Row314Ray40Batch.outside cb⟩

theorem actual {b : ℕ} (a : Active weight b) : b%576=82 ∧ ¬Buyer b ∧
    ((Discounted b ∧ weight b=b) ∨ (¬Discounted b ∧ Shield b ∧ weight b=L*b)) := by
  obtain ⟨h,rfl,_,cb,_,_,nb⟩ := critical a
  refine ⟨(Row314Ray40Batch.one cb).1,nb,?_⟩
  rcases Row314Ray40Batch.split_price cb with disc|⟨fresh,held,eq⟩
  · exact Or.inl disc
  exact Or.inr ⟨fresh,held,eq.trans (Nat.mul_assoc ..).symm⟩

theorem separated : Distinct weight := by
  apply Row314CriticalOriginal.distinct
  intro b a
  obtain ⟨one,_,split⟩ := actual a
  exact ⟨one,split.imp (fun h => h.2) (fun h => h.2.2)⟩

abbrev Match (b y : ℕ) := Link old b weight y

theorem unique_partner {b} (a : Active old b) : ∃! y, Match b y :=
  Row314CriticalTransfer.exists_link a separated

theorem unique_original {y} (a : Active weight y) : ∃! b, Match b y := by
  obtain ⟨b,e,u⟩ := Row314CriticalTransfer.exists_link a Row314CriticalOriginal.original_distinct
  exact ⟨b,e.flip,fun c h => u c h.flip⟩

theorem two_hops (t : ℕ) : Reached old (buyer t) weight (weight (left t)) := by
  intro P inv _ available
  exact Row314Ray40Price.bridge inv t
    (available (left t) (by unfold left; omega) (by unfold left; omega) le_rfl)
    (available (right t) (by unfold right; omega) (by unfold right; omega) (orders t).1.le)

/-- A critical comparison can occupy neither of the two helper levels,
which are divisible by 2^94 and cannot equal either possible source price. -/
theorem not_six {y c} (a : Active weight y) (eq : weight c=K*(2^94*c)) :
    weight y≠weight c := by
  obtain ⟨one,_,cheap|⟨_,_,full⟩⟩ := actual a
  · rw [cheap.2,eq]
    intro h
    have form : y=4*(K*(2^92*c)) := by rw [h]; ring
    omega
  rw [full,eq,L,Nat.mul_assoc]
  intro h
  have m := Nat.eq_of_mul_eq_mul_left (show 0<K from Nat.succ_pos _) h
  omega

theorem before_left {t y : ℕ} (m : Match (buyer t) y) : weight y<weight (left t) :=
  lt_of_le_of_ne (m.minimal (two_hops t)) (not_six m.flip.active (price_left t))

/-- Every ordinary replacement lies strictly above B in physical size.
A discounted replacement is below the same absolute threshold, but
must still cost at least the original price of B in the original rank. -/
theorem window {t y : ℕ} (m : Match (buyer t) y) :
    ¬Buyer y ∧ L*buyer t≤old y ∧
    ((Discounted y ∧ y<K*(2^94*left t)) ∨
      (Shield y ∧ buyer t<y ∧ y<2^64*left t)) := by
  have lo := m.first_cost
  rw [Row314CriticalOriginal.original_buyer] at lo
  have hi := before_left m
  rw [price_left] at hi
  obtain ⟨one,nb,split⟩ := actual m.flip.active
  refine ⟨nb,lo,?_⟩
  rcases split with ⟨disc,p⟩|⟨_,held,p⟩
  · rw [p] at hi
    exact Or.inl ⟨disc,hi⟩
  have cap := Row314CriticalOriginal.cap_shield one held.1
  have le : buyer t ≤ y := Nat.le_of_mul_le_mul_left (lo.trans cap) lp
  have ne : buyer t ≠ y := fun e => nb ⟨t,e.symm⟩
  rw [p,L,Nat.mul_assoc] at hi
  have small := Nat.lt_of_mul_lt_mul_left hi
  exact Or.inr ⟨held,lt_of_le_of_ne le ne,by omega⟩

theorem unchanged {b y : ℕ} (m : Match b y) (ret : weight b≤old b) :
    b=y ∨ (Discounted y ∧ y<old b ∧ old b≤old y) := by
  by_cases eq : b=y
  · exact Or.inl eq
  have cost := m.first_cost
  have up := m.flip.first_cost.trans ret
  obtain ⟨ob,raw|full⟩ := Row314CriticalOriginal.two_original m.active <;>
    obtain ⟨oy,_,⟨disc,h⟩|⟨_,held,h⟩⟩ := actual m.flip.active
  · rw [h] at up
    exact Or.inr ⟨disc,lt_of_le_of_ne up (fun e => eq (raw.symm.trans e.symm)),cost⟩
  · have cap := Row314CriticalOriginal.cap_shield oy held.1
    have x : b=L*y := raw.symm.trans ((le_antisymm (cost.trans cap) (h.symm.le.trans up)))
    exact (Row314CriticalOriginal.cannot_mix ob x).elim
  · rw [h] at up
    exact Or.inr ⟨disc,lt_of_le_of_ne up (fun e => Row314CriticalOriginal.cannot_mix oy (e.trans full)),cost⟩
  · have cap := Row314CriticalOriginal.cap_shield oy held.1
    have x : L*b=L*y := full.symm.trans ((le_antisymm (cost.trans cap) (h.symm.le.trans up)))
    exact (eq (Nat.eq_of_mul_eq_mul_left lp x)).elim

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

#print axioms critical
#print axioms separated
#print axioms unique_partner
#print axioms unique_original
#print axioms before_left
#print axioms window
#print axioms unchanged
#print axioms old_pay
end CollatzConjecture.Row314Ray40Exchange
