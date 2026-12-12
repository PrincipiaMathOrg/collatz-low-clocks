import Collatz.Community.Ledger.Row314PhysicalPart0
import Collatz.Community.Ledger.Row314PhysicalPart1
import Collatz.Community.Ledger.Row314SparseIntersection

namespace CollatzConjecture.Row314PhysicalRank
open Row314PhysicalCore (at_row combine_bounds position Smaller Pays)
open Row314PhysicalPart0
open Row314PhysicalPart1
open TriplingOneFamilySparseRequests (RequestRay RayBounds SourceRule sparse parent source
  sparse_profile rank_at_sparse outside drops drops_sound sparse_of_request Q)
open Row314CriticalTransfer (Inv Active Distinct)
open Row314CommonRank (Below)
open OneFamilyChainEndToEnd (label_iterate reachesOne_shortcut_invariant)

set_option maxRecDepth 100000
set_option maxHeartbeats 120000000

def requests : List RequestRay :=
  requests3 ++ (requests7 ++ (requests15 ++ (requests19 ++ requests27)))

theorem count : requests.length=3863 := by decide +kernel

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
  ∃ i j : ℕ, 0<shortcutStep^[i] c ∧ 4096*shortcutStep^[i] c≤c ∧
    0<shortcutStep^[j] (9*c-1) ∧ 4096*shortcutStep^[j] (9*c-1)≤c

variable {P : ℕ → Prop} {c n : ℕ}

theorem inside (hit : S c) : W c=c := rank_at_sparse hit

theorem profile (hit : S c) : c%144=10 := sparse_profile hit

theorem interval (inv : Inv P) (low : Below W P c) (pos : 0<n)
    (cash : 4096*n≤W c) : P n ↔ P 1 :=
  TriplingOneFamilySparseRequests.interval raw bounds inv low pos cash

theorem fast (inv : Inv P) (hit : S c) (low : Below W P c) (paid : Fast c) : Q P c := by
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

theorem constant (inv : Inv P) (gates : ∀ c, S c → Q P c) (n : ℕ) (pn : 0<n) :
    P n ↔ P 1 :=
  TriplingOneFamilySparseRequests.constant_of_sparse (fuel:=Nat.size) raw bounds inv
    (fun d _ hit => gates d hit) n pn

theorem request (inv : Inv P) (gt : 1<n) (mem : P n)
    (least : ∀ z, 0<z → P z → n≤z) :
    ∃ r∈requests, ∃ t, source r t=n ∧ S (parent r t) ∧
      parent r t<4096*n ∧ ¬Q P (parent r t) := by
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

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ c, S c → ¬Fast c → Below W P c → Q P c

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne := by
  constructor
  · intro done c hit _ _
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
      (by omega : 0<c) (by omega)
    intro b _ hb low
    by_cases f : Fast b
    · exact fast inv hb low f
    exact rem b hb f low
  intro n pos
  exact (constant inv gates n pos).mpr ⟨0,rfl⟩

#print axioms count
#print axioms bounds
#print axioms raw
#print axioms active
#print axioms request
#print axioms open_steps_iff
end CollatzConjecture.Row314PhysicalRank
