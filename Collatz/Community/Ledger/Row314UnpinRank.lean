import Collatz.Community.Ledger.Row314UnpinPart0
import Collatz.Community.Ledger.Row314UnpinPart1
import Collatz.Community.Ledger.Row314SparseTransport

namespace CollatzConjecture.Row314UnpinRank
open Row314PhysicalCore (at_row combine_bounds position Smaller Pays)
open Row314UnpinPart0
open Row314UnpinPart1
open Row314UnpinPart2
open TriplingOneFamilySparseRequests (RequestRay RayBounds SourceRule sparse parent source
  sparse_profile rank_at_sparse outside drops drops_sound sparse_of_request Q)
open Row314CriticalTransfer (Inv Active Distinct)
open Row314CommonRank (Below)
open Row314CriticalTransfer (Valid)
open OneFamilyRetainedSource (live ForwardPaid)
open TriplingSparseObstruction (oorWitness)
open private affineDrop affine_sound from Collatz.Community.Ledger.OneFamilyTowerSupportCore
open OneFamilyChainEndToEnd (label_iterate reachesOne_shortcut_invariant)

set_option maxRecDepth 100000
set_option maxHeartbeats 120000000

def requests : List RequestRay :=
  requests3 ++ (requests7 ++ (requests15 ++ (requests19 ++ requests27)))

theorem count : requests.length=4559 := by decide +kernel

theorem bounds : RayBounds requests 4096 :=
  combine_bounds bounds3 (combine_bounds bounds7
    (combine_bounds bounds15 (combine_bounds bounds19 bounds27)))

theorem raw : SourceRule requests := by
  intro P inv n gt pay
  change Smaller P n
  by_contra no
  have q : Pays P n (requests3 ++ (requests7 ++ (requests15 ++ (requests19 ++ requests27)))) := pay
  obtain ⟨p3,r⟩ := q.split
  obtain ⟨p7,s⟩ := r.split
  obtain ⟨p15,v⟩ := s.split
  obtain ⟨p19,p27⟩ := v.split
  rcases position inv gt no with e|e|e|e|e
  · exact no (at_row inv valid3 e p3)
  · exact no (at_row inv valid7 e p7)
  · exact no (at_row inv valid15 e p15)
  · exact no (at_row inv valid19 e p19)
  exact no (at_row inv valid27 e p27)

def S (c : ℕ) : Prop := sparse Nat.size requests c=true
def W := TriplingOneFamilySparseRequests.rank Nat.size requests 4096

/-- Both arms have an ordinary iterate in the new paid interval. -/
def Fast (c : ℕ) : Prop :=
  ∃ i j : ℕ, 0 < shortcutStep^[i] c ∧ 4096*shortcutStep^[i] c ≤ c ∧
    0 < shortcutStep^[j] (9*c-1) ∧ 4096*shortcutStep^[j] (9*c-1) ≤ c

variable {P : ℕ → Prop} {c n : ℕ}

theorem inside (hit : S c) : W c=c := rank_at_sparse hit

theorem profile (hit : S c) : c%144=10 := sparse_profile hit

theorem interval (inv : Row314CriticalTransfer.Inv P) (low : Below W P c) (pos : 0 < n)
    (cash : 4096*n ≤ W c) : P n ↔ P 1 :=
  TriplingOneFamilySparseRequests.interval raw bounds inv low pos cash

theorem fast (inv : Row314CriticalTransfer.Inv P) (hit : S c) (low : Below W P c) (paid : Fast c) : Q P c := by
  obtain ⟨i,j,l,kl,r,kr⟩ := paid
  have a := interval inv low l (kl.trans_eq (inside hit).symm)
  have b := interval inv low r (kr.trans_eq (inside hit).symm)
  exact ((label_iterate inv i c).trans a).trans
    ((label_iterate inv j (9*c-1)).trans b).symm

theorem active (x : Active W c) : S c ∧ W c=c ∧ ¬Fast c := by
  obtain ⟨⟨cp,_⟩,P,inv,low,no⟩ := x
  cases hit : sparse Nat.size requests c with
  | true => exact ⟨hit,inside hit,fun f => no (fast inv hit low f)⟩
  | false => exact (no (outside raw bounds inv cp hit low)).elim

theorem distinct : Distinct W := by
  intro c d a b eq
  exact (active a).2.1.symm.trans (eq.trans (active b).2.1)

theorem constant (inv : Row314CriticalTransfer.Inv P) (gates : ∀ c, S c → Q P c) (n : ℕ) (pn : 0 < n) :
    P n ↔ P 1 :=
  TriplingOneFamilySparseRequests.constant_of_sparse (fuel:=Nat.size) raw bounds inv
    (fun d _ hit => gates d hit) n pn

theorem request (inv : Row314CriticalTransfer.Inv P) (gt : 1 < n) (mem : P n)
    (least : ∀ z, 0 < z → P z → n ≤ z) :
    ∃ r∈requests, ∃ t, source r t=n ∧ S (parent r t) ∧
      parent r t < 4096*n ∧ ¬Q P (parent r t) := by
  classical
  have no (s : Smaller P n) : False := by
    obtain ⟨z,zp,lt,lab⟩ := s
    exact (not_le_of_gt lt) (least z zp (lab.mp mem))
  have keep : drops n (Nat.size n) n=false := by
    cases test : drops n (Nat.size n) n with
    | false => rfl
    | true => exact (no (drops_sound inv n _ _ test)).elim
  by_contra fail
  apply no
  apply raw P inv n gt
  intro r rm t eq
  obtain ⟨stride,terms⟩ := bounds r rm
  obtain ⟨_,row,fee⟩ := terms t
  have sp : S (parent r t) := sparse_of_request rm stride row (by rw [eq]; exact keep)
  rw [eq] at fee
  by_contra bad
  exact fail ⟨r,rm,t,eq,sp,fee,bad⟩

/-- All the new high sources have a bounded ordinary descent.
No assumption on the source from which the request originated is needed. -/
theorem auditHigh : requests.all Row314UnpinPart0.falls=true := by
  have w : requests15.all Row314UnpinPart0.falls=true := falls15
  have x : requests19.all Row314UnpinPart0.falls=true := falls19
  have y : requests27.all Row314UnpinPart0.falls=true := falls27
  simp only [requests,List.all_append,falls3,falls7,w,x,y] <;> rfl

theorem high {r : RequestRay} (mem : r∈requests) (t : ℕ) :
    drops (4*parent r t-1) (Nat.size (4*parent r t-1)) (4*parent r t-1)=true := by
  have f := List.all_eq_true.mp auditHigh r mem
  let n:=4*r.parentBase-1
  let s:=4*r.parentStride
  change (decide (0 < r.parentBase) && affineDrop n s n s (Nat.size n))=true at f
  obtain ⟨p,test⟩ := Bool.and_eq_true_iff.mp f
  have a : 0 < r.parentBase := of_decide_eq_true p
  have form : 4*parent r t-1=n+s*t := by
    unfold parent n s
    rw [mul_add,mul_assoc]
    omega
  rw [form]
  exact TriplingOneFamilySparseRequests.drops_mono _ _ _ _
    (Nat.size_le_size (show n ≤ n+s*t by omega)) (affine_sound n s t _ n s test)

theorem no_high (s : S c) : ¬live (4*c-1) := by
  obtain ⟨r,m,t,_,rfl,_⟩ := TriplingOneFamilySparseRequests.sparse_iff.mp s
  unfold live
  rw [high m] <;> decide

theorem witness_live (w : oorWitness c) : live (4*c-1) := by
  obtain ⟨j,rfl,_,h⟩ := w
  rw [show 4*(154+144*j)-1=615+576*j by omega]
  apply (Row314SparseTransport.safe _ _ _).mpr
  exact fun i hi _ => h i hi

def Paid (b : ℕ) := ∀ P, Row314CriticalTransfer.Inv P → Below W P b → Q P b

theorem off (v : Valid c) (no : ¬S c) : Paid c := by
  intro P inv low
  by_contra miss
  exact no (active ⟨v,P,inv,low,miss⟩).1

theorem unpin (v : Valid c) (a : live (4*c-1)) : Paid c :=
  off v (fun h => no_high h a)

theorem guarded (v : Valid c) (h : oorWitness c) : Paid c :=
  unpin v (witness_live h)

theorem basic (v : Valid c)
    (h : Row314ReverseTernary.PairSmall 196609 c ∨ SparseReverseClock.Mixed c ∨
      ForwardPaid c) : Paid c := by
  intro P inv low
  by_cases s : S c
  · have prior (x : ℕ) (p : 0 < x) (k : 196609*x ≤ c) : P x ↔ P 1 :=
      interval inv low p (by rw [inside s]; omega)
    rcases h with pair|mix|⟨i,j,l,kl,r,kr⟩
    · exact SparseReversePaid.compare inv pair prior
    · exact SparseReverseClock.transfer inv mix prior
    exact ((label_iterate inv i c).trans (prior _ l kl)).trans
      ((label_iterate inv j (9*c-1)).trans (prior _ r kr)).symm
  exact off v s P inv low

def Earlier (c : ℕ) :=
  Row314ReverseTernary.PairSmall 196609 c ∨ SparseReverseClock.Mixed c ∨
    SparseGate881Blocks.Lane c ∨ SparseMixedPurchase.Lane c ∨
    SparseBalancedPurchase.Lane c ∨ SparseLinearPurchase.Lane c ∨ ForwardPaid c

theorem replay (v : Valid c) (e : Earlier c) : Paid c := by
  rcases e with a|b|⟨i,rfl,w,_⟩|⟨l,q,w,k,rfl,_,o,_⟩|⟨l,p,q,w,k,rfl,_,o,_⟩|
      ⟨l,i,q,z,w,k,rfl,_,o,_⟩|f
  · exact basic v (.inl a)
  · exact basic v (.inr (.inl b))
  · exact guarded v w
  · exact guarded v o
  · exact guarded v o
  · exact guarded v o
  exact basic v (.inr (.inr f))

theorem changed {b : ℕ} {U : ℕ → ℕ} (a : Active U b) :
    ∃ d, Row314CriticalTransfer.Link U b W d ∧ S d ∧ ¬live (4*d-1) ∧ ¬Earlier d ∧ ¬Fast d := by
  obtain ⟨d,l,_⟩ := Row314CriticalTransfer.exists_link a distinct
  have s := l.flip.active
  obtain ⟨supp,_,slow⟩ := active s
  obtain ⟨v,P,inv,low,no⟩ := s
  exact ⟨d,l,supp,no_high supp,fun e => no (replay v e P inv low),slow⟩

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ c, S c → ¬live (4*c-1) → ¬Earlier c → ¬Fast c → Below W P c → Q P c

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne := by
  constructor
  · intro done c hit _ _ _ _
    have pr := profile hit
    have all := collatz_of_open_steps done.1 done.2
    exact iff_of_true (all c (by omega)) (all (9*c-1) (by omega))
  intro rem
  apply open_steps_of_collatz
  have inv := reachesOne_shortcut_invariant
  have gates : ∀ c, S c → Q ReachesOne c := by
    intro c hit
    have pr := profile hit
    apply TriplingOneFamilySparseRequests.agreement (fuel:=Nat.size) raw bounds inv ?_
      (by omega : 0 < c) (by omega)
    intro b _ hb low
    have prb := sparse_profile hb
    by_cases f : Fast b
    · exact fast inv hb low f
    by_cases e : Earlier b
    · exact replay ⟨by omega,by omega⟩ e _ inv low
    exact rem b hb (no_high hb) e f low
  intro n pos
  exact (constant inv gates n pos).mpr ⟨0,rfl⟩

#print axioms count
#print axioms bounds
#print axioms raw
#print axioms active
#print axioms request
#print axioms auditHigh
#print axioms high
#print axioms no_high
#print axioms unpin
#print axioms replay
#print axioms changed
#print axioms open_steps_iff
end CollatzConjecture.Row314UnpinRank
