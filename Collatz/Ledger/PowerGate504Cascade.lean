import Collatz.Ledger.PowerGate504Sparse
import Collatz.Ledger.PowerGate504Paths
import Collatz.Ledger.PowerGate504Four

/-!
# Reduction of failed, bounded stock comparisons to physical Shield inputs

At any starting point choose a comparison of least stock price with
the same two forward orbits. If it is an exceptional H5, follow one
of the four checked calls. The price drops by a factor greater than
729/2 each time this second operation occurs.
-/
namespace CollatzConjecture.PowerGate504Cascade
open PowerGate504Price (Inv Same Pair aligned literal_pair)
open PowerGate504Sparse (Ordinary UnitFloor classify cheaper residual)
open PowerGate504Four (F four Calls)
open Row314BatchRetainedShield (stock K)
open Row314PrepaidFrontier (old)
open Row314CommonRank (Below parent)
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates (value)
open PowerThreadPair (Marked)
open Row314PaidCrossed (PaidCrossed)
open private H from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxRecDepth 64000
set_option maxHeartbeats 64000000
set_option exponentiation.threshold 4096

variable {P : ℕ → Prop} {b x y z u h k : ℕ}

structure Pick (x u : ℕ) : Prop where
  pos : 0<u
  row : u%9=1
  pair : Pair x u
  least : ∀ y, 0<y → y%9=1 → Pair x y → stock u ≤ stock y
  le : stock u ≤ stock x

theorem minimum (inv : Inv P) (px : 0<x) (ox : x%9=1) (bad : ¬Q P x) :
    ∃ u, Pick x u ∧ ¬Q P u := by
  classical
  have witnesses : ∃ a, ∃ u, 0<u ∧ u%9=1 ∧ Same x u ∧ stock u=a :=
    ⟨_,x,px,ox,fun _ _ => Iff.rfl,rfl⟩
  obtain ⟨u,p,r,eq,price⟩:=Nat.find_spec witnesses
  have least (y) (yp : 0<y) (yr : y%9=1) (same : Same x y) : stock u ≤ stock y :=
    price.trans_le (Nat.find_min' witnesses ⟨y,yp,yr,same,rfl⟩)
  exact ⟨u,⟨p,r,literal_pair inv bad eq,fun y a c w => least y a c (aligned w),
    least x px ox (fun _ _ => Iff.rfl)⟩,fun t => bad ((eq _ inv).mpr t)⟩

theorem cannot (inv : Inv P) (m : Pick x (parent h)) (bad : ¬Q P (parent h))
    (five : h%8=7) (price : stock (parent h)=parent h) : ¬PaidCrossed stock h := by
  intro hit
  obtain ⟨u,p,r,lt,eq⟩:=cheaper inv five price bad hit
  have same:=aligned m.pair
  have fail : ¬Q P x := fun g => bad ((same _ inv).mp g)
  exact lt.not_ge (m.least u p r (literal_pair inv fail
    (fun F i => (same _ i).trans (eq _ i))))

theorem exceptional (inv : Inv P) (low : Below old P b)
    (m : Pick x u) (bad : ¬Q P u) (five : UnitFloor u)
    (budget : K*stock x≤2^178*old b) : ∃ h, u=parent h ∧ H h := by
  obtain ⟨h,rfl,gd,h5,nr,floor,price⟩:=five
  refine ⟨h,rfl,?_⟩
  by_contra ordinary
  have clear : ¬PowerGate504Sparse.exceptional h :=
    fun t => t.elim (PowerGate504Exclusions.no_batch floor) ordinary
  have res:=residual h5 nr floor clear (cannot inv m bad h5 price)
  apply bad
  apply PowerGate504Paths.factor inv low gd res h5 floor
  exact (Nat.mul_le_mul_left K (price.symm.trans_le m.le)).trans budget

/-- The jumps are between actual comparisons. Each consists of two
literal orbit meetings followed, only at H, by a listed side call. -/
inductive Run : ℕ → ℕ → ℕ → Prop where
  | stop {x u : ℕ} (pick : Pick x u) : Run x u 0
  | next {x h j c u k : ℕ} (pick : Pick x (parent h)) (anchor : H h)
      (eq : parent h=value F (937+4096*j)) (call : Calls four (937+4096*j) c)
      (rest : Run c u k) : Run x u (k+1)

theorem floor_price (z : ℕ) : z ≤ stock z := by
  rcases classify z with high|one|five
  · omega
  · have := one.2.2
    omega
  obtain ⟨_,_,_,_,_,_,pay⟩:=five
  exact pay.ge

theorem drops (path : Run x u k) : 364^k*stock u ≤ stock x := by
  induction path with
  | stop pick => simpa using pick.le
  | @next x h j c u k pick _ eq call _ ih =>
    obtain ⟨_,_,_,_,fee,_,lt⟩:=PowerGate504Four.details PowerGate504Four.checked call
    rw [←eq] at lt
    rw [pow_succ',Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ ih).trans ((show 364*stock c ≤ parent h by omega).trans
      ((floor_price _).trans pick.le))


structure End (b u : ℕ) : Prop where
  positive : 0<u
  address : u%9=1
  clear : ¬Marked u
  unchanged : old u=K*stock u
  high : old b ≤ K*stock u
  shape : 2^65*u ≤ stock u ∨ Ordinary u

theorem endpoint (_inv : Inv P) (low : Below old P b) (m : Pick x u)
    (bad : ¬Q P u) (budget : K*stock x≤2^178*old b)
    (notFive : ¬UnitFloor u) : End b u := by
  classical
  have ge : old b≤old u := le_of_not_gt fun lt => bad (low _ m.pos m.row lt)
  have plain : ¬Marked u := by
    intro hit
    have discount : old u=u := Row314CostlyTerminalLift.at_discount hit
    have lim:=((floor_price u).trans m.le)
    have small:= (Nat.mul_le_mul_left K lim).trans budget
    have less : 2^178<K := by decide +kernel
    have lt:=Nat.mul_lt_mul_of_pos_right less m.pos
    rw [discount] at ge
    exact lt.not_ge (small.trans (Nat.mul_le_mul_left _ ge))
  have price : old u=K*stock u:=Row314CostlyTerminalLift.at_retained plain
  refine ⟨m.pos,m.row,plain,price,ge.trans_eq price,?_⟩
  exact (classify u).imp_right (fun w => w.resolve_right notFive)

theorem seek (inv : Inv P) (low : Below old P b)
    (px : 0<x) (ox : x%9=1) (bad : ¬Q P x)
    (budget : K*stock x≤2^178*old b) : ∃ u k, Run x u k ∧ End b u ∧ ¬Q P u := by
  generalize size : stock x = s at *
  induction s using Nat.strong_induction_on generalizing x with
  | _ s ih =>
    rw [←size] at budget
    obtain ⟨v,m,miss⟩:=minimum inv px ox bad
    by_cases unit : UnitFloor v
    · obtain ⟨h,rfl,anchor⟩:=exceptional inv low m miss unit budget
      obtain ⟨j,t,eq,call,fail⟩:=PowerGate504Four.anchor_fail inv anchor miss
      obtain ⟨p,r,_,_,fee,_,lt⟩:=PowerGate504Four.details PowerGate504Four.checked call
      rw [←eq] at lt
      have drop : stock t < stock x :=
        (show stock t < parent h by omega).trans_le ((floor_price _).trans m.le)
      obtain ⟨u,k,path,last,no⟩:=ih _ (drop.trans_eq size) p r fail rfl
        ((Nat.mul_le_mul_left K drop.le).trans budget)
      exact ⟨u,k+1,.next m anchor eq call path,last,no⟩
    exact ⟨v,0,.stop m,endpoint inv low m miss budget unit,miss⟩

theorem length_bound {r : ℕ} (path : Run x u k) (last : End b u)
    (cash : K*stock x≤r*old b) : 364^k ≤ r := by
  apply Nat.le_of_mul_le_mul_right _ (show 0<K*stock u from Nat.mul_pos (Nat.succ_pos _)
    (last.positive.trans_le (floor_price _)))
  rw [Nat.mul_left_comm]
  exact (Nat.mul_le_mul_left K (drops path)).trans
    (cash.trans (Nat.mul_le_mul_left _ last.high))

theorem original (inv : Inv P) (low : Below old P b)
    (px : 0<x) (ox : x%9=1) (bad : ¬Q P x)
    (budget : K*stock x≤2^178*old b) :
    ∃ u k, Run x u k ∧ End b u ∧ k ≤ 20 ∧ ¬Q P u := by
  obtain ⟨u,k,p,m,miss⟩:=seek inv low px ox bad budget
  refine ⟨u,k,p,m,?_,miss⟩
  by_contra! more
  have large:=Nat.pow_le_pow_right (by decide : 0 < (364 : ℕ)) (show 21 ≤ k by omega)
  exact (by decide +kernel : ¬(364:ℕ)^21 ≤ 2^178) (large.trans (length_bound p m budget))


open Row314CommonSparse (cost protected_at earlier interval)
open Row314CriticalOriginal (L)

theorem small (inv : Inv P) (prot : b%144≠10) (lo : Below cost P b)
    (pos : 0<z) (size : K*(2^30*(1917*z)) ≤ old b) : P z ↔ P 1 := by
  apply interval inv lo pos
  rw [protected_at prot]
  calc
    _ = 1729*(K*(2^30*(1917*z))) := by unfold L;ring
    _ ≤ _ := Nat.mul_le_mul_left _ size

theorem tiny (inv : Inv P) (prot : b%144≠10) (lo : Below cost P b)
    (last : End b u) (limit : K*stock u ≤ 2^20*old b)
    (high : 2^65*u ≤ stock u) : Q P u := by
  have cap : K*(2^45*u)≤old b := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < (2:ℕ)^20)
    rw [Nat.mul_left_comm,←Nat.mul_assoc (2^20) (2^45) u,←pow_add]
    exact (Nat.mul_le_mul_left _ high).trans limit
  have pos:=last.positive
  exact (small inv prot lo pos
    ((Nat.mul_le_mul_left K (show 2^30*(1917*u) ≤ 2^45*u by omega)).trans cap)).trans
    (small (z:=9*u-1) inv prot lo (by omega)
      ((Nat.mul_le_mul_left K (by omega)).trans cap)).symm

theorem run_bound (path : Run x u k) : stock u ≤ stock x :=
  (Nat.le_mul_of_pos_left _ (by positivity : 0<(364:ℕ)^k)).trans (drops path)

theorem sparse (inv : Inv P) (prot : b%144≠10) (low : Below cost P b)
    (px : 0<x) (ox : x%9=1) (bad : ¬Q P x)
    (budget : K*stock x≤2^20*old b) :
    ∃ u k, Run x u k ∧ End b u ∧ Ordinary u ∧ k≤2 ∧ ¬Q P u := by
  have reach : K*stock x≤2^178*old b :=
    budget.trans (Nat.mul_le_mul_right _ (by decide : (2:ℕ)^20 ≤ 2^178))
  obtain ⟨u,k,p,m,miss⟩:=seek inv (earlier (protected_at prot) low) px ox bad reach
  have lowU:=(Nat.mul_le_mul_left K (run_bound p)).trans budget
  refine ⟨u,k,p,m,m.shape.resolve_left (fun hit => miss (tiny inv prot low m lowU hit)),?_,miss⟩
  by_contra! more
  have large:=Nat.pow_le_pow_right (by decide : 0 < (364:ℕ)) (show 3 ≤ k by omega)
  exact (by decide : ¬(364:ℕ)^3 ≤ 2^20) (large.trans (length_bound p m budget))

theorem direct (inv : Inv P) (prot : b%144≠10) (low : Below cost P b)
    (px : 0<x) (ox : x%9=1) (bad : ¬Q P x)
    (budget : 2*(K*stock x) ≤ 729*old b) :
    ∃ u, Pick x u ∧ End b u ∧ Ordinary u ∧ ¬Q P u := by
  have short : K*stock x≤2^20*old b := by omega
  obtain ⟨u,m,miss⟩:=minimum inv px ox bad
  have shape : ¬UnitFloor u := by
    intro five
    have reach : K*stock x≤2^178*old b := by omega
    obtain ⟨h,rfl,anchor⟩:=exceptional inv (earlier (protected_at prot) low) m miss five reach
    apply miss
    apply PowerGate504Four.anchor inv (earlier (protected_at prot) low) anchor
    exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left K ((floor_price _).trans m.le))).trans budget
  have last:=endpoint inv (earlier (protected_at prot) low) m miss (by omega) shape
  have lowU:=(Nat.mul_le_mul_left K m.le).trans short
  exact ⟨u,m,last,last.shape.resolve_left (fun hi => miss (tiny inv prot low last lowU hi)),miss⟩


/-- These hypotheses involve only the comparisons and their physical prices.
They do not include either label or a failure assumption. -/
def Proxy (b x u : ℕ) := Pick x u ∧ End b u ∧ Ordinary u

theorem replace_iff (inv : Inv P) (prot : b%144≠10) (low : Below cost P b)
    (px : 0<x) (ox : x%9=1) (budget : 2*(K*stock x) ≤ 729*old b) :
    Q P x ↔ ∀ u, Proxy b x u → Q P u := by
  constructor
  · exact fun a u m => (aligned m.1.pair P inv).mp a
  intro solve
  by_contra bad
  obtain ⟨u,m,d,o,miss⟩:=direct inv prot low px ox bad budget
  exact miss (solve u ⟨m,d,o⟩)

theorem window (price : old b=L*b) (m : Proxy b x u) :
    b ≤ u ∧ 2^30*u ≤ stock x := by
  obtain ⟨pick,last,_,_,exactFee⟩:=m
  have bound:=last.high
  rw [price,exactFee,L,Nat.mul_assoc] at bound
  have shift:=Nat.le_of_mul_le_mul_left bound (show 0<K from Nat.succ_pos _)
  exact ⟨Nat.le_of_mul_le_mul_left shift (by decide),exactFee.symm.trans_le pick.le⟩

theorem settle (inv : Inv P) (prot : b%144≠10) (lo : Below cost P b)
    (px : 0<x) (ox : x%9=1) (budget : K*stock x≤2^20*old b)
    (solve : ∀ u k, Run x u k → End b u → Ordinary u → k≤2 → Q P u) : Q P x := by
  by_contra bad
  obtain ⟨u,k,h,m,o,short,miss⟩:=sparse inv prot lo px ox bad budget
  exact miss (solve u k h m o short)

#print axioms minimum
#print axioms cannot
#print axioms exceptional
#print axioms floor_price
#print axioms drops
#print axioms endpoint
#print axioms seek
#print axioms length_bound
#print axioms original
#print axioms small
#print axioms tiny
#print axioms run_bound
#print axioms sparse
#print axioms direct
#print axioms replace_iff
#print axioms window
#print axioms settle
end CollatzConjecture.PowerGate504Cascade
