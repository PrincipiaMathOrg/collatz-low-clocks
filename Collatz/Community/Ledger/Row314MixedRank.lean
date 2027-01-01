import Collatz.Community.Ledger.Row314MixedPart0
import Collatz.Community.Ledger.Row314MixedPart1
import Collatz.Community.Ledger.Row314MixedPart2
import Collatz.Community.Ledger.Row314MixedPart3
import Collatz.Community.Ledger.Row314MixedPart4
import Collatz.Community.Ledger.Row314SparseIntersection
import Collatz.Community.Ledger.Row314Ray40Prior

namespace CollatzConjecture.Row314MixedRank
open Row314PhysicalCore (at_row combine_bounds position Smaller Pays)
open Row314MixedPart0
open Row314MixedPart1
open Row314MixedPart2
open Row314MixedPart3
open Row314MixedPart4
open TriplingOneFamilySparseRequests (RequestRay RayBounds SourceRule sparse parent source
  sparse_profile rank_at_sparse outside drops drops_sound sparse_of_request Q)
open Row314CriticalTransfer (Inv Active Distinct)
open Row314CommonRank (Below)
open OneFamilyChainEndToEnd (label_iterate reachesOne_shortcut_invariant)

set_option maxRecDepth 100000
set_option maxHeartbeats 190000000

def requests : List RequestRay :=
  requests3 ++ (requests7 ++ (requests15 ++ (requests19 ++ requests27)))

theorem count : requests.length=8193 := by decide +kernel

theorem bounds : RayBounds requests 1729 :=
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
def W := TriplingOneFamilySparseRequests.rank Nat.size requests 1729

/-- Both arms have an ordinary iterate in the new paid interval. -/
def Fast (c : ℕ) : Prop :=
  ∃ i j : ℕ, 0<shortcutStep^[i] c ∧ 1729*shortcutStep^[i] c≤c ∧
    0<shortcutStep^[j] (9*c-1) ∧ 1729*shortcutStep^[j] (9*c-1)≤c

variable {P : ℕ → Prop} {c n : ℕ}

theorem inside (hit : S c) : W c=c := rank_at_sparse hit

theorem profile (hit : S c) : c%144=10 := sparse_profile hit

theorem interval (inv : Inv P) (low : Below W P c) (pos : 0<n)
    (cash : 1729*n≤W c) : P n ↔ P 1 :=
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
      parent r t<1729*n ∧ ¬Q P (parent r t) := by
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
end CollatzConjecture.Row314MixedRank

namespace CollatzConjecture.Row314Ray40Mixed
open Row314Ray40Prior (A D gaps equivalent)
open Row314Ray40Contacts (X)
open Row314Ray40Price (buyer)
open Row314MixedRank (W S Fast requests interval profile)
open Row314CommonRank (Below)
open Row314CriticalOriginal (old)
open Row314CriticalTransfer (Inv Link Valid)
open Row314SparseIntersection (Block Member unionCost)
open TriplingOneFamilySparseRequests (parent source)
open OneFamilyChainEndToEnd (V label_iterate)
open ThreeLowPairRank (Q)

set_option maxHeartbeats 30000000
set_option maxRecDepth 70000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {T : ℕ → ℕ} {t y c m d : ℕ}

theorem limit (link : Link old (buyer t) W d) :
    S d ∧ W d=d ∧ ¬Fast d ∧ old (buyer t)≤old d ∧ d<1729*A t ∧
    100*d<91*buyer t := by
  obtain ⟨s,w,f⟩ := Row314MixedRank.active link.flip.active
  obtain ⟨F,inv,l,r,no⟩ := link.separated
  obtain ⟨p,q,u,_⟩ := gaps t
  have lt : d<1729*A t := by
    by_contra! le
    apply no
    apply (equivalent inv l).mpr
    exact (interval inv r (p.trans q) (by omega)).trans (interval inv r p (by omega)).symm
  exact ⟨s,w,f,link.first_cost,lt,by omega⟩

theorem smaller (link : Link old (buyer t) W d) (inv : Inv P) (r : Below W P d)
    (right : ¬(P (D t) ↔ P 1)) : 50*d<buyer t := by
  obtain ⟨p,_,_,u,_⟩ := gaps t
  have w := (limit link).2.1
  have neg : ¬1729*D t≤W d := fun le => right (interval inv r p le)
  omega

theorem pay (inv : Inv P) (l : Below old P (buyer t))
    (solve : ∀ d, Link old (buyer t) W d → S d → ¬Fast d →
      old (buyer t)≤old d → 100*d<91*buyer t →
      ∀ F : ℕ → Prop, Inv F → Below old F (buyer t) → Below W F d → Q F d) :
    Q P (buyer t) := by
  refine Row314CriticalTransfer.pay inv ⟨by unfold buyer; omega,by unfold buyer; omega⟩
    Row314MixedRank.distinct ?_ l
  intro e link
  obtain ⟨s,_,f,k,_,lt⟩ := limit link
  exact solve e link s f k lt

/-- Here d is a request of the actual least point of the old cut. It need
not be the critical comparison under W, which can have a different cut. -/
theorem common (z : Block old (buyer t) T y c m) :
    ∃ r∈requests, ∃ j, source r j=m ∧
      let d := parent r j
      S d ∧ ¬Fast d ∧ ¬Q (Member old (buyer t) T y c m) d ∧
      old (buyer t)≤old d ∧ T y≤T d ∧ c≤V d ∧
      (TriplingMersenneSupport.S d → c≤d) ∧
      d<1729*m ∧ 100*d<91*buyer t ∧
      (¬Member old (buyer t) T y c m (X t) → 50*d<buyer t) := by
  let F := Member old (buyer t) T y c m
  have inv : Inv F := z.budgets.1
  have self : F m := Row314JointCut.reflexive (unionCost old (buyer t) T y) (buyer t) V c m
  obtain ⟨r,rm,j,eq,s,lt,diff⟩ :=
    Row314MixedRank.request inv z.cut.large self z.cut.least
  let e := parent r j
  have pr : e%144=10 := profile s
  have vp : Valid e := ⟨by omega,by omega⟩
  obtain ⟨a,b,k⟩ := z.prices vp diff
  have fee : e<1729*m := lt
  have slow : ¬Fast e := by
    rintro ⟨u,v,l,kl,h,kh⟩
    have no (x : ℕ) (p : 0<x) (w : 1729*x≤e) : ¬F x :=
      fun mem => (not_lt_of_ge (z.cut.least x p mem)) (by omega)
    apply diff
    exact ⟨fun low => (no _ l kl ((label_iterate inv u e).mp low)).elim,
      fun high => (no _ h kh ((label_iterate inv v (9*e-1)).mp high)).elim⟩
  obtain ⟨u,_,lift⟩ := Row314Ray40Prior.limit z
  have price (sp : TriplingMersenneSupport.S e) : c≤e :=
    k.trans_eq (TriplingOneFamilySparseRequests.rank_at_sparse sp)
  have lt1 : 100*e<91*buyer t := by omega
  have lt2 (no : ¬F (X t)) : 50*e<buyer t := by
    have bound := (lift no).1
    omega
  exact ⟨r,rm,j,eq,s,slow,diff,a,b,k,price,lt,lt1,lt2⟩

#print axioms limit
#print axioms smaller
#print axioms pay
#print axioms common
end CollatzConjecture.Row314Ray40Mixed
