import Collatz.Community.Ledger.RayFortyReturns
import Collatz.Community.Ledger.Ray40OddAbsoluteBudget
import Collatz.Community.Ledger.DirectInteriorWalletPrice
import Collatz.Community.Ledger.Original54HeightOneRank
import Collatz.Community.Ledger.Row314PaidCrossed

/- On the actual ray of @kelvinleung (n-14cd352cf5). Move a comparison
off the original F/G trace by a pair of simultaneous ordinary contacts.
The common buyer is never replaced by a discounted intermediate one. -/
namespace CollatzConjecture.Ray40BridgeCore
open Function
open RayFortyReturns (B E Trace ix clock input width travel residue)
open Ray40IntervalCorePrice (old)
open Row314CostedPointed (K)
open Row314PaidCrossed (PaidCrossed)
open Row314OwnOneFullGradeTable (grade)
open Row314FootRank (factor idx)
open Row314TwoFamilyIndependentPointed (fee)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314LocalizedFootprints (LowDonors)
open FifthBatchPhysical (stock)
open private old_buyer from Collatz.Community.Ledger.Ray40OddAbsoluteBudget
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 8192

theorem graded {c g : ℕ} (one : c%576=82) (le : grade (idx c) ≤ g) :
    old c ≤ K*(factor g*c) := by
  classical
  have live : ThreeRow224Price.Live c := by
    rw [show c=82+576*(c/576) by omega]
    exact Original54HeightOneRank.live _
  have cap : fee c ≤ factor g := by
    change Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade c ≤ _
    rw [Row314TwoFamilyPrice.off_six grade (by omega)]
    exact (Row314FlexiblePrice.own_cap grade one).trans
      (Row314FootRank.factor_mono le)
  have ceiling : stock c≤factor g*c := by
    change ThreeRow314Price.weight ThreeRow224Closed.scale fee _ c≤_
    rw [ThreeRow314Price.at_open314 live (by omega)]
    exact Nat.mul_le_mul_right _ cap
  by_cases hit : DirectInteriorWalletPrice.Mark Extra c
  · rw [show old c=c from Row314CostlyTerminalLift.at_discount hit]
    exact (Nat.le_mul_of_pos_left c (by unfold factor; positivity : 0<factor g)).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  · rw [show old c=K*stock c from Row314CostlyTerminalLift.at_retained hit]
    exact Nat.mul_le_mul_left _ ceiling

theorem h1 {c : ℕ} (one : c%576=82) : old c≤K*(2^352*c) :=
  graded (g:=8) one (Row314TwoFamilyPrice.grade_bound (idx c))

theorem first_grade {c : ℕ} (one : c%576=82) (level : grade (idx c)=1) :
    old c≤K*(2^128*c) := graded (g:=1) one level.le

theorem split_word {u w : List Bool} {x d : ℕ} (tr : Trace (u++w) x d) :
    ∃ y, Trace u x y ∧ Trace w y d := by
  induction u generalizing x with
  | nil => exact ⟨x,rfl,tr⟩
  | cons b u ih =>
    obtain ⟨z,eq,tail⟩ := tr
    obtain ⟨y,first,last⟩ := ih tail
    exact ⟨y,⟨z,eq,first⟩,last⟩

def bias : List Bool → ℕ
  | [] => 0
  | b::w => 9^w.length*(if b then 10 else 5)+2^width b*bias w

theorem identity {w : List Bool} {x d : ℕ} (tr : Trace w x d) :
    2^clock w*d = 9^w.length*x+bias w := by
  induction w generalizing x with
  | nil =>
    change x=d at tr
    subst x
    simp [clock,bias]
  | cons b w ih =>
    obtain ⟨u,rfl,tail⟩ := tr
    have step : 2^width b*(1+9*u)=9*input b u+(if b then 10 else 5) := by
      cases b <;> norm_num [width,input,residue] <;> omega
    rw [clock,pow_add,Nat.mul_assoc,ih tail,bias,List.length_cons,pow_succ]
    calc
      _ = 9^w.length*(2^width b*(1+9*u))+2^width b*bias w := by ring
      _ = _ := by rw [step]; ring

private theorem share {Q W a b i j : ℕ} (cop : Nat.Coprime Q W) (_o : b≤a)
    (eq : W*a+Q*j=W*b+Q*i) : Q∣a-b := by
  apply cop.dvd_of_dvd_mul_left
  refine ⟨i-j,?_⟩
  rw [Nat.mul_sub,Nat.mul_sub]
  omega

/-- A certificate for a terminal residue needs only one small integer equality.
Q can be a proper divisor of the full ternary period. -/
theorem chart {w : List Bool} {x d Q r z : ℕ} (tr : Trace w x d) (unit : x%9=1)
    (cop : Nat.Coprime Q (2^clock w)) (div : Q∣9^(w.length+1)) (sm : r<Q)
    (cert : 2^clock w*r = 9^w.length+bias w+Q*z) : ∃ t, d=r+Q*t := by
  obtain ⟨l,hl⟩ := div
  have e : 2^clock w*d+Q*z=2^clock w*r+Q*(l*(x/9)) := by
    rw [cert,identity tr,←Nat.mul_assoc Q l,←hl,pow_succ]
    conv_lhs =>
      arg 1
      arg 1
      arg 2
      rw [show x=1+9*(x/9) by omega]
    ring
  by_cases ord : r≤d
  · obtain ⟨t,h⟩ := share cop ord e
    exact ⟨t,by omega⟩
  · have le := Nat.le_of_dvd (by omega : 0<r-d) (share cop (by omega : d≤r) e.symm)
    omega

def Match (j c d : ℕ) : Prop :=
    (shortcutStep^[j] c=d ∧ shortcutStep^[j] (9*c-1)=9*d-1) ∨
    (shortcutStep^[j] c=9*d-1 ∧ shortcutStep^[j] (9*c-1)=d)

def Bridge (R : ℕ) (w : List Bool) : Prop :=
  ∀ {x d : ℕ}, Trace w x d → x%9=1 →
    ∃ c j : ℕ, c%9=1 ∧ old c≤K*(R*x) ∧ Match j c d

theorem buy {v x d R : ℕ} {u w : List Bool} (pre : Trace u (E v) x)
    (block : Trace w x d) (hit : Bridge R w)
    (room : R*x < 2^30*B v) : PaidCrossed old (ix v) := by
  obtain ⟨unit,_,form⟩ := RayFortyReturns.physical v
  obtain ⟨a,b,_,next⟩ := travel pre unit
  obtain ⟨l,r,_,_⟩ := travel block next
  let n := clock w+(clock u+33)
  have low : shortcutStep^[n] (B v)=d := by
    unfold n
    rw [iterate_add_apply,iterate_add_apply,(RayFortyReturns.initial v).1,a,l]
  have high : shortcutStep^[n] (9*B v-1)=9*d-1 := by
    unfold n
    rw [iterate_add_apply,iterate_add_apply,(RayFortyReturns.initial v).2,b,r]
  obtain ⟨c,j,un,price,arms⟩ := hit block next
  have lt : old c<old (B v) := by
    rw [show old (B v)=K*(2^30*B v) from old_buyer v]
    exact price.trans_lt (Nat.mul_lt_mul_of_pos_left room (Nat.succ_pos _))
  rcases arms with ⟨p,q⟩ | ⟨p,q⟩
  · left; right; right; left
    rw [form]
    exact ⟨c,by omega,un,lt,⟨n,j,low.trans p.symm⟩,⟨n,j,high.trans q.symm⟩⟩
  · right
    unfold Row314PaidCrossed.Crossed
    rw [form]
    exact ⟨c,by omega,un,lt,⟨n,j,low.trans q.symm⟩,⟨n,j,high.trans p.symm⟩⟩

#print axioms graded
#print axioms first_grade
#print axioms h1
#print axioms split_word
#print axioms identity
#print axioms chart
#print axioms buy
end CollatzConjecture.Ray40BridgeCore
