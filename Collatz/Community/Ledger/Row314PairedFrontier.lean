import Collatz.Community.Ledger.Row314Ray40ThreeGates
import Collatz.Community.Ledger.Row314CriticalOriginal
import Collatz.Community.Ledger.Row314OriginalThreads
import Collatz.Community.Ledger.Row314RequestMatch
import Collatz.Community.Ledger.Row314Ray40Contacts
import Collatz.Community.Ledger.RayFortyClass1841

namespace CollatzConjecture.Row314CriticalHead
open Row314CommonRank (parent Guard Below)
open Row314PrepaidFrontier (old)
open Row314ExternalBudget (previous)
open Row314ResidualBuyerRank (Source Purchased rank)
open Row314CriticalTransfer (Active Inv)
open ThreeHeightSixGateCertificates (value)
open ThreeLowPairRank (Q)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 8192

def Head (h : ℕ) : Prop :=
  Source h ∧ ¬Purchased (parent h) ∧
    ∀ t, parent h=value Row314Ray40Expanded.caller t → ¬Row314Ray40ThreeGates.Funded t

theorem step {P : ℕ → Prop} (inv : Inv P) (b : ℕ) :
    (Below old P b → Q P b) ↔ (Below rank P b → Q P b) :=
  (Row314PrepaidRank.step_iff inv b).trans (Row314CertifiedBudgetRank.step_iff inv b)

theorem active_iff (b : ℕ) : Active old b ↔ Active rank b := by
  constructor
  · rintro ⟨v,P,inv,low,bad⟩
    have p : Below rank P b := by
      by_contra no
      exact bad ((step inv b).mpr (fun l => (no l).elim) low)
    exact ⟨v,P,inv,p,bad⟩
  rintro ⟨v,P,inv,low,bad⟩
  have p : Below old P b := by
    by_contra no
    exact bad ((step inv b).mp (fun l => (no l).elim) low)
  exact ⟨v,P,inv,p,bad⟩

/-- Every exclusion in the current head is rechecked at its actual
caller. In particular no change of budget is inferred by monotonicity. -/
theorem guards {b : ℕ} (a : Active old b) : ∃ h, b=parent h ∧ Head h := by
  obtain ⟨h,rfl,gd,cb,paid,seed⟩ := Row314CriticalOriginal.critical a
  obtain ⟨_,P,inv,low,bad⟩ := a
  have fail : ¬ (Below old P (parent h) → Q P (parent h)) := fun step => bad (step low)
  have pre : ¬ (Below previous P (parent h) → Q P (parent h)) :=
    fun act => fail ((Row314PrepaidRank.step_iff inv _).mpr act)
  have ext : ¬ (Below Row314ExternalBudget.rank P (parent h) → Q P (parent h)) :=
    fun act => pre ((Row314CertifiedBudgetRank.step_iff inv _).mpr act)
  have current : ¬ (Below rank P (parent h) → Q P (parent h)) :=
    fun act => fail ((step inv _).mpr act)
  refine ⟨h,rfl,⟨gd,cb,paid,seed,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · exact fun hit => bad (Row314BatchFloorRay16.successor_pay inv hit low)
  · rintro ⟨one,hit,m,r,reg,addr⟩
    exact bad (Row314BatchFloorAllScales.pay (extra:=Extra) inv reg addr one hit low)
  · rintro ⟨one,hit⟩
    exact bad (Row314BatchMixedPrice.pay (extra:=Extra) inv one hit low)
  · exact fun hit => bad (Row314BatchJointFrontier.quarter_pay inv hit low)
  · exact fun hit => bad (Row314NestedPhysicalPayments.successor inv hit low)
  · by_contra no
    exact bad (Row314FloorSourceJointFrontier.pay (extra:=Extra) (fun _ p => Or.inl p) inv
      (Row314CostedPointed.only_height_one cb) no low)
  · rintro ⟨t,eq⟩
    apply bad
    rw [eq] at low ⊢
    exact Row314FloorTerminalPayment.physical_pay inv t low
  · exact fun hit => bad (Row314BatchRationalSquare.pay inv hit low)
  · exact fun hit => pre (Row314PrepaidFrontier.pay inv hit)
  · exact fun hit => ext (Row314ExternalBudget.pay inv hit)
  · exact Row314ExternalFrontier.gap_iff.mpr (fun hit => ext (Row314ExternalFrontier.basin_pays inv hit))
  · exact fun hit => current (Row314ResidualBuyerRank.pay inv hit)
  intro t eq hit
  apply current
  rw [eq]
  exact Row314Ray40ThreeGates.pay inv hit

theorem head_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    (∀ h, Head h → ¬Active old (parent h)) := by
  constructor
  · intro done h _ a
    obtain ⟨_,P,inv,_,bad⟩ := a
    have all := collatz_of_open_steps done.1 done.2
    have label (n : ℕ) (pos : 0<n) : P n ↔ P 1 := by
      obtain ⟨j,e⟩ := (reachesOne_iff_shortcut n).mp (all n pos)
      suffices P n ↔ P (shortcutStep^[j] n) by rwa [e] at this
      clear e
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply']; exact ih.trans (inv _)
    exact bad ((label (parent h) (by unfold parent; omega)).trans
      (label (9*parent h-1) (by unfold parent; omega)).symm)
  intro none
  apply Row314Ray40ThreeGates.open_steps_iff.mpr
  intro h source unpaid veto
  apply (step invariant _).mp
  intro below
  by_contra bad
  exact none h ⟨source,unpaid,veto⟩
    ⟨⟨by unfold parent; omega,by unfold parent; omega⟩,ReachesOne,invariant,below,bad⟩

#print axioms active_iff
#print axioms guards
#print axioms head_iff
end CollatzConjecture.Row314CriticalHead

namespace CollatzConjecture.Row314ThreadHead
open Row314CriticalOriginal (old L)
open Row314CriticalTransfer (Active Inv)
open Row314CriticalHead (Head)
open Row314CommonRank (parent Below)
open Row314ResidualBuyerRank (rank)
open Row314OriginalThreads (Walk seven)
open ThreeLowPairRank (Q)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 8192

/-- No real buyer can be entry 7 at any even parameter. The general
walk exclusion permits gates across different physical books. -/
def Reduced (h : ℕ) : Prop :=
  Head h ∧ (∀ t, parent h≠seven t) ∧
  (old (parent h)=L*parent h → ¬Walk (parent h) (parent h) (9*parent h-1))

theorem keep {h} (hd : Head h) (active : Active old (parent h)) : Reduced h := by
  refine ⟨hd,?_,fun eq path => path.paid eq active⟩
  intro t addr
  rw [addr] at active
  exact Row314OriginalThreads.even_seven t active

theorem seven_payment {P : ℕ → Prop} (inv : Inv P) (t : ℕ) :
    Below rank P (seven t) → Q P (seven t) := by
  intro below
  by_contra bad
  apply Row314OriginalThreads.even_seven t
  apply (Row314CriticalHead.active_iff _).mpr
  exact ⟨⟨by unfold seven; omega,by unfold seven; omega⟩,P,inv,below,bad⟩

theorem walk_payment {P : ℕ → Prop} (inv : Inv P) {b : ℕ}
    (price : old b=L*b) (path : Walk b b (9*b-1)) :
    Below rank P b → Q P b :=
  (Row314CriticalHead.step inv b).mp (fun below => path.labels inv price below)

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Reduced h → Below rank P (parent h) → Q P (parent h)

/-- This uses exactly the rank and clauses of Ray40ThreeGates. -/
theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne := by
  refine Row314Ray40ThreeGates.open_steps_iff.trans ⟨?_,?_⟩
  · intro all h rd
    exact all h rd.1.1 rd.1.2.1 rd.1.2.2
  intro rest h src unpaid veto below
  by_contra bad
  have act : Active old (parent h) := (Row314CriticalHead.active_iff _).mpr
    ⟨⟨by unfold parent; omega,by unfold parent; omega⟩,ReachesOne,invariant,below,bad⟩
  exact bad (rest h (keep ⟨src,unpaid,veto⟩ act) below)

theorem active_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    (∀ h, Reduced h → ¬Active old (parent h)) := by
  refine Row314CriticalHead.head_iff.trans ⟨fun all h rd => all h rd.1,?_⟩
  exact fun none h hd act => none h (keep hd act) act

#print axioms seven_payment
#print axioms walk_payment
#print axioms open_steps_iff
#print axioms active_iff
end CollatzConjecture.Row314ThreadHead

namespace CollatzConjecture.Row314RequestedHead

open Row314ThreadHead (Reduced)
open Row314CommonRank (parent Below)
open Row314CriticalOriginal (old)
open Row314ResidualBuyerRank (rank)
open Row314CriticalTransfer (Active Inv)
open Row314RequestedPromotion (weight)
open Row314SixthAudit (Source)
open Row314RequestMatch (Candidate Label)
open Row314SparseIntersection (Block)
open Row314SparseForward (Pivot Four)
open Row314Ray40Price (buyer)
open ThreeLowPairRank (Q)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 50000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 8192

def Contact (b c m : ℕ) : Prop :=
  ∀ t, b=buyer t → 673*m<b ∧ c<292*b

structure Pair (h j c m : ℕ) : Prop where
  original : Reduced h
  revised : Source j
  necessary : Candidate (parent h) (parent j) c m
  contacts : Contact (parent h) c m

abbrev Here (h j c m : ℕ) := Block old (parent h) weight (parent j) c m
abbrev Colour (h j c m : ℕ) := Label (parent h) (parent j) c m

variable {h j c m : ℕ}

theorem paired (x : Here h j c m) : Pair h j c m := by
  obtain ⟨i,ei,head⟩ := Row314CriticalHead.guards x.old.active
  obtain ⟨k,ek,source⟩ := Row314RequestMatch.partner x.old.flip.active
  have ih : i=h := by unfold parent at ei; omega
  have kj : k=j := by unfold parent at ek; omega
  subst i
  subst k
  refine ⟨Row314ThreadHead.keep head x.old.active,source,Row314RequestMatch.candidate x,?_⟩
  intro t eq
  have z : Block old (buyer t) weight (parent j) c m := eq ▸ x
  have hit := Row314Ray40Contacts.bound z
  rw [eq]
  exact ⟨hit.1,hit.2.1⟩

theorem from_old (a : Active old (parent h)) :
    ∃ j c m, Pair h j c m ∧ Here h j c m := by
  obtain ⟨j,c,m,u,_,_,x,_⟩ := Row314RequestMatch.obstruction a
  exact ⟨j,c,m,paired x,x⟩

theorem from_new (a : Active weight (parent j)) :
    ∃ h c m, Pair h j c m ∧ Here h j c m := by
  obtain ⟨b,pair,_⟩ := Row314RequestedExchange.unique_original a
  obtain ⟨h,rfl,_⟩ := Row314CriticalHead.guards pair.active
  obtain ⟨c,m,x⟩ := Row314SparseIntersection.exists_block pair
  exact ⟨h,c,m,paired x,x⟩

def Original (P : ℕ → Prop) : Prop :=
  ∀ h, (∃ j c m, Pair h j c m) → Below rank P (parent h) → Q P (parent h)

def Revised (P : ℕ → Prop) : Prop :=
  ∀ j, (∃ h c m, Pair h j c m) → Below weight P (parent j) → Q P (parent j)

theorem original_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Original ReachesOne := by
  refine Row314ThreadHead.open_steps_iff.trans ⟨?_,?_⟩
  · rintro all h ⟨j,c,m,p⟩
    exact all h p.original
  intro solve h _ low
  by_contra no
  have a : Active old (parent h) := (Row314CriticalHead.active_iff _).mpr
    ⟨⟨by unfold parent; omega,by unfold parent; omega⟩,ReachesOne,invariant,low,no⟩
  obtain ⟨j,c,m,p,_⟩ := from_old a
  exact no (solve h ⟨j,c,m,p⟩ low)

/-- All the older exclusions are retained at the paired original
caller. Induction in this statement uses only the requested rank. -/
theorem revised_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Revised ReachesOne := by
  refine Row314SixthAudit.open_steps_iff.trans ⟨?_,?_⟩
  · rintro all j ⟨h,c,m,p⟩
    exact all j p.revised
  intro solve j _ low
  by_contra no
  have a : Active weight (parent j) :=
    ⟨⟨by unfold parent; omega,by unfold parent; omega⟩,ReachesOne,invariant,low,no⟩
  obtain ⟨h,c,m,p,_⟩ := from_new a
  exact no (solve j ⟨h,c,m,p⟩ low)

def Escape : Prop :=
  ∀ h j c m, Pair h j c m → Here h j c m →
    ∃ z, 0<z ∧ z < m ∧ Colour h j c m z

theorem escape_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Escape := by
  refine Row314ThreadHead.active_iff.trans ⟨?_,?_⟩
  · exact fun all h _ _ _ p x => (all h p.original x.old.active).elim
  intro solve h _ act
  obtain ⟨j,c,m,p,x⟩ := from_old act
  obtain ⟨z,zp,lt,hit⟩ := solve h j c m p x
  exact (not_le_of_gt lt) (x.cut.least z zp hit)

theorem localized {P : ℕ → Prop} (inv : Inv P)
    (solve : ∀ j c m u, Pair h j c m → Here h j c m →
      Pivot (Colour h j c m) u → Four (Colour h j c m) u)
    (low : Below rank P (parent h)) : Q P (parent h) := by
  by_contra no
  have a : Active old (parent h) := (Row314CriticalHead.active_iff _).mpr
    ⟨⟨by unfold parent; omega,by unfold parent; omega⟩,P,inv,low,no⟩
  obtain ⟨j,c,m,u,_,_,x,p⟩ := Row314RequestMatch.obstruction a
  exact p.apart (solve j c m u (paired x) x p)

#print axioms paired
#print axioms original_iff
#print axioms revised_iff
#print axioms escape_iff
#print axioms localized
end CollatzConjecture.Row314RequestedHead

namespace CollatzConjecture.Row314PairedFrontier
open Row314CommonRank (parent Below)
open Row314CriticalOriginal (old)
open Row314CriticalTransfer (Inv Active)
open Row314ResidualBuyerRank (rank)
open Row314RequestedPromotion (weight)
open Row314RequestedHead (Pair Here Colour)
open Row314Ray40Price (buyer)
open ThreeLowPairRank (Q)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option maxRecDepth 50000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 8192

def Kept (h j c m : ℕ) : Prop :=
  Pair h j c m ∧ ∀ t, parent h=buyer t → t%16384≠1841

variable {h j c m : ℕ}

theorem keep (p : Pair h j c m) (x : Here h j c m) : Kept h j c m := by
  refine ⟨p,?_⟩
  intro t eq cls
  have addr : parent h=RayFortyLabelGraph.B (t/16384) := by
    rw [eq,RayFortyClass1841.on_ray]
    unfold buyer RayFortyClass1841.t
    omega
  have act := x.old.active
  rw [addr] at act
  obtain ⟨_,P,inv,low,bad⟩ := act
  exact bad (RayFortyClass1841.original_rank inv _ low)

def Original (P : ℕ → Prop) : Prop :=
  ∀ h, (∃ j c m, Kept h j c m) → Below rank P (parent h) → Q P (parent h)

def Revised (P : ℕ → Prop) : Prop :=
  ∀ j, (∃ h c m, Kept h j c m) → Below weight P (parent j) → Q P (parent j)

/-- The original caller keeps all Ray40ThreeGates guards, the walk
exclusion, the 1841 payment, and the necessary partner and sparse data. -/
theorem original_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Original ReachesOne := by
  refine Row314RequestedHead.original_iff.trans ⟨?_,?_⟩
  · rintro all h ⟨j,c,m,p⟩
    exact all h ⟨j,c,m,p.1⟩
  intro solve h _ low
  by_contra no
  have a : Active old (parent h) := (Row314CriticalHead.active_iff _).mpr
    ⟨⟨by unfold parent; omega,by unfold parent; omega⟩,ReachesOne,invariant,low,no⟩
  obtain ⟨j,c,m,p,x⟩ := Row314RequestedHead.from_old a
  exact no (solve h ⟨j,c,m,keep p x⟩ low)

/-- On the revised rank, an original caller satisfying all the original
guards is still necessary, even if that caller is no longer a source. -/
theorem revised_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Revised ReachesOne := by
  refine Row314RequestedHead.revised_iff.trans ⟨?_,?_⟩
  · rintro all j ⟨h,c,m,p⟩
    exact all j ⟨h,c,m,p.1⟩
  intro solve j _ low
  by_contra no
  have a : Active weight (parent j) :=
    ⟨⟨by unfold parent; omega,by unfold parent; omega⟩,ReachesOne,invariant,low,no⟩
  obtain ⟨h,c,m,p,x⟩ := Row314RequestedHead.from_new a
  exact no (solve j ⟨h,c,m,keep p x⟩ low)

theorem escape_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    (∀ h j c m, Kept h j c m → Here h j c m →
      ∃ z, 0<z ∧ z < m ∧ Colour h j c m z) := by
  refine Row314RequestedHead.escape_iff.trans ⟨?_,?_⟩
  · exact fun all h j c m p => all h j c m p.1
  exact fun all h j c m p x => all h j c m (keep p x) x

#print axioms keep
#print axioms original_iff
#print axioms revised_iff
#print axioms escape_iff
end CollatzConjecture.Row314PairedFrontier
