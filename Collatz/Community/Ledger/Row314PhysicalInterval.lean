import Collatz.Community.Ledger.TriplingNineStackedThreeRankChange
import Collatz.Community.Ledger.Row314PhysicalBottom
import Collatz.Community.Ledger.Row314Physical224
import Collatz.Community.Ledger.Row314TowerZero
import Collatz.Community.Ledger.Row314OrbitRank

namespace CollatzConjecture.Row314PhysicalInterval
open TriplingNineStackedThree (Bottom rank weight nonbottom_step)
open Row314PhysicalChain (Inv)
open Row314PhysicalSteps (Stock)
open Row314Physical224 (Supply)
open Row314CriticalOriginal (old L)
open Row314CostedPointed (K)
open Row314OrbitRank (Origin)
open Row314PositiveFloor (Pool)
open ThreeLowPairRank (Q)
open private rank_cap bottom_data from Collatz.Community.Ledger.TriplingNineStackedThree
open private tariff from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
set_option maxHeartbeats 45000000
set_option maxRecDepth 86000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {N b H R n : ℕ}

/-- The cost is measured in physical row-314 inputs, before their price is applied. -/
abbrev span := 2^292*weight 5*196609
abbrev fee := K*2^807*span

theorem cost : 2^370 < span ∧ span ≤ 2^371 ∧ 2^1506 < fee ∧ fee ≤ 2^1507 ∧
    fee ≤ L*2^1148 ∧ fee*2^624 ≤ Row314SharperInterval.A*196609 := by decide +kernel

theorem base (inv : Inv P) (stock : Supply P H) (row : Bottom b)
    (room : 2^292*b < H) : Q P b := by
  have s : Stock P (2^128*b+1) := by
    intro c act lt
    apply Row314Physical224.live inv stock act
    omega
  exact Row314PhysicalBottom.bottom inv s row (Nat.lt_succ_self _)

theorem ranked (inv : Inv P) (stock : Supply P H) (pos : 0 < b) (u : b%9=1)
    (room : 2^292*rank b < H) : Q P b := by
  suffices go : ∀ m x, rank x=m → 0 < x → x%9=1 → 2^292*m < H → Q P x from
    go _ b rfl pos u room
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x eq xp xu fit
    subst m
    by_cases bot : Bottom x
    · obtain ⟨free,_,tier⟩ := bottom_data x bot
      rw [rank,ite_eq_left free,tier,show weight 0=1 by rfl,one_mul] at fit
      exact base inv stock bot fit
    apply nonbottom_step inv xp xu bot
    intro c cp cu lt
    exact ih _ lt c rfl cp cu ((Nat.mul_le_mul_left _ lt.le).trans_lt fit)

theorem low (inv : Inv P) (stock : Supply P H) (room : span*N ≤ H)
    (t : ℕ) (lt : 10+288*t < 196609*N) : Q P (10+288*t) := by
  apply ranked inv stock (by omega) (by omega)
  rw [rank,ite_eq_left (Row314SharperInterval.low_free t)]
  have lim : 2^292*(weight 5*(196609*N)) ≤ H := by
    simpa only [span,Nat.mul_assoc] using room
  refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ?_ (Nat.two_pow_pos _)) lim
  exact (Nat.mul_le_mul_right _ (rank_cap _)).trans_lt
    (Nat.mul_lt_mul_of_pos_left lt (by decide +kernel))

theorem physical (inv : Inv P) (stock : Supply P H) (room : span*N ≤ H) :
    ∀ x, 0 < x → x ≤ N → (P x ↔ P 1) :=
  EvenCoverCert.invariant_below_of_low0 inv N (low inv stock room)

theorem supply (pool : Pool P R) (cash : K*2^807*H ≤ R) : Supply P H := by
  intro c live row lt
  apply pool c (by omega) (by omega)
  have bound := Row314TowerZero.cap_live live row ((tariff.bounded c).trans
    (by decide +kernel : Row314TariffBottom.ceiling Row314FootRank.high ≤ 2^807)) (Nat.two_pow_pos _)
  rw [←Nat.mul_assoc K] at bound
  exact bound.trans_lt ((Nat.mul_lt_mul_of_pos_left lt (by decide +kernel)).trans_le cash)

theorem interval (inv : Inv P) (pool : Pool P R) (room : fee*N ≤ R) :
    ∀ x, 0 < x → x ≤ N → (P x ↔ P 1) := by
  unfold fee at room
  rw [Nat.mul_assoc (K*2^807)] at room
  exact physical inv (supply pool room) le_rfl

theorem simple (inv : Inv P) (pool : Pool P R) (room : 2^1507*N ≤ R) :
    ∀ x, 0 < x → x ≤ N → (P x ↔ P 1) :=
  interval inv pool ((Nat.mul_le_mul_right _ cost.2.2.2.1).trans room)

theorem necessary (q : Origin old b n) : old b < fee*n := by
  obtain ⟨P,inv,low,_,f⟩ := q.obstruction
  exact lt_of_not_ge (fun le => f.differs
    (interval inv (R:=old b) low le n (by have := f.large;omega) le_rfl))

theorem unmarked (q : Origin old b n) (price : old b=L*b) : b < 2^1148*n := by
  have small := necessary q
  rw [price] at small
  have bound := small.trans_le (Nat.mul_le_mul_right n cost.2.2.2.2.1)
  rw [Nat.mul_assoc L] at bound
  exact Nat.lt_of_mul_lt_mul_left bound

#print axioms cost
#print axioms base
#print axioms ranked
#print axioms low
#print axioms physical
#print axioms supply
#print axioms interval
#print axioms simple
#print axioms necessary
#print axioms unmarked
end CollatzConjecture.Row314PhysicalInterval
