import Collatz.Community.Ledger.Row314SourceContact
import Collatz.Community.Ledger.OneFamilyThirdRowSourceBypass

namespace CollatzConjecture.Row314SourcePrice
open Row314SourceContact (Minimum Contact data)
open Row314CriticalTransfer (Active Distinct Inv Valid)
open Row314CommonRank (Below)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)
open OneFamilyRetainedSource (Keep ForwardPaid)
open ThreeLowPairRank (Q)

set_option maxHeartbeats 12000000
set_option maxRecDepth 40000

/-- Every separated component with a least retained source forces an
actual comparison under the cap at that source. -/
structure Cover (H : ℕ → Prop) (K : ℕ) : Prop where
  profile : ∀ ⦃c⦄, H c → c%144=10
  hit : ∀ ⦃P : ℕ → Prop⦄, Inv P → ∀ ⦃n⦄, Minimum P n →
    ∃ c, H c ∧ c < K*n ∧ ¬Q P c

noncomputable def price (H : ℕ → Prop) (K c : ℕ) : ℕ := by
  classical
  exact if H c then c else 9*K*c

/-- The same paper request must avoid both the 166 window and the
79 third-row phases in addition to all exclusions of Contact. -/
def Avoid (n : ℕ) : Prop :=
  (¬ ∃ r : ℕ, n = SparseOwnerReturns.source (195830983421+247669456896*r)) ∧
  ¬ ∃ a s r : ℕ, (a,s)∈OneFamilyVisitorThirdRowPayments.phases ∧
    n = SparseOwnerReturns.source (331967564+387420489*(a+s*r))

def Ticket (n c : ℕ) : Prop := Contact n c ∧ Avoid n

def Tracked (c : ℕ) : Prop := ∃ n, Ticket n c

variable {H : ℕ → Prop} {P : ℕ → Prop} {K c n : ℕ}

theorem avoid (inv : Inv P) (m : Minimum P n) : Avoid n := by
  constructor
  · rintro ⟨r,rfl⟩
    apply m.differs
    exact OneFamilyRow166WindowReturn.source_label inv r
      (fun y py lt unit => m.prior y lt py (.inr (.inl unit)))
  rintro ⟨a,s,r,phase,rfl⟩
  apply m.differs
  exact OneFamilyVisitorThirdRowPayments.source_label inv phase r
    (fun y py lt ky => m.prior y lt py ky)

theorem obligation (inv : Inv P) (m : Minimum P n) :
    ∃ d, Ticket n d ∧ ¬Q P d := by
  obtain ⟨d,h,bad⟩ := m.request inv
  exact ⟨d,⟨h,avoid inv m⟩,bad⟩

theorem third (h : Ticket n c) : OneFamilyThirdRowSourceBypass.SStarAvoidThirdRow c := by
  obtain ⟨⟨hn,_,q,hq,t,rfl,rfl⟩,w,v⟩ := h
  obtain ⟨_,_,a,b,d,e,f,g,i,_⟩ := hn
  obtain ⟨s,k⟩ := OneFamilyPaperRequestBounds.paper_ray_bounds q hq
  exact ⟨q,hq,t,s,rfl,(k t).2.1,a,b,d,e,f,g,i,w,v⟩

theorem tracked : Cover Tracked 196609 where
  profile := by
    rintro c ⟨n,h,_⟩
    exact (data h).2.1
  hit := by
    intro P inv n m
    obtain ⟨d,h,bad⟩ := m.request inv
    exact ⟨d,⟨n,h,avoid inv m⟩,(data h).2.2.1,bad⟩

theorem retains (s : Tracked c) :
    OneFamilySourceDescentBypass.Support c ∧ ¬ForwardPaid c ∧ TriplingMersenneSupport.S c := by
  obtain ⟨n,h,_⟩ := s
  obtain ⟨_,_,_,x,y⟩ := data h
  refine ⟨x,y,?_⟩
  obtain ⟨q,m,t,hs,eq,row,live,_⟩ := x
  exact TriplingOneFamilySparseRequests.sparse_iff.mpr ⟨q,m,t,hs,eq,row,live⟩

theorem inside (s : H c) : price H K c=c := by simp [price,s]

theorem Cover.valid (v : Cover H K) (s : H c) : Valid c := by
  have h := v.profile s
  exact ⟨by omega,by omega⟩

theorem Cover.interval (v : Cover H K) (inv : Inv P)
    (low : Below (price H K) P c) (pn : 0<n) (kn : Keep n)
    (cash : K*n≤price H K c) : P n ↔ P 1 := by
  by_contra bad
  obtain ⟨m,le,h⟩ := Row314SourceContact.minimum bad pn kn
  obtain ⟨d,s,bound,fail⟩ := v.hit inv h
  obtain ⟨dp,adm⟩ := v.valid s
  refine fail (low d dp adm ?_)
  rw [inside s]
  exact bound.trans_le ((Nat.mul_le_mul_left K le).trans cash)

theorem Cover.outside (v : Cover H K) (inv : Inv P) (valid : Valid c)
    (off : ¬H c) (low : Below (price H K) P c) : Q P c := by
  by_contra bad
  obtain ⟨m,le,h⟩ := Row314SourceContact.two_arms bad valid.1 valid.2
  apply h.differs
  apply v.interval inv low h.positive h.kept
  rw [price,if_neg off]
  calc K*m ≤ K*(9*c) := Nat.mul_le_mul_left K (by omega)
       _ = 9*K*c := by ring

theorem Cover.active (v : Cover H K) (a : Active (price H K) c) :
    H c ∧ price H K c=c := by
  obtain ⟨valid,P,inv,low,no⟩ := a
  have yes : H c := by
    by_contra off
    exact no (v.outside inv valid off low)
  exact ⟨yes,inside yes⟩

theorem Cover.distinct (v : Cover H K) : Distinct (price H K) := by
  intro c d x y eq
  exact (v.active x).2.symm.trans (eq.trans (v.active y).2)

def Remaining (H : ℕ → Prop) (K : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ c, H c → Below (price H K) P c → Q P c

theorem Cover.all (v : Cover H K) (inv : Inv P) (solve : Remaining H K P) :
    ∀ c, Valid c → Q P c := by
  have all (k : ℕ) : ∀ c, Valid c → price H K c=k → Q P c := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro c valid eq
      have low : Below (price H K) P c :=
        fun d p a lt => ih _ (lt.trans_eq eq) d ⟨p,a⟩ rfl
      by_cases s : H c
      · exact solve c s low
      exact v.outside inv valid s low
  exact fun c h => all _ c h rfl

theorem Cover.constant (v : Cover H K) (inv : Inv P) (gates : ∀ c, H c → Q P c)
    (n : ℕ) (pos : 0<n) : P n ↔ P 1 := by
  have retained (y : ℕ) (yp : 0<y) (ky : Keep y) : P y ↔ P 1 := by
    by_contra bad
    obtain ⟨m,_,h⟩ := Row314SourceContact.minimum bad yp ky
    obtain ⟨d,s,_,fail⟩ := v.hit inv h
    exact fail (gates _ s)
  by_cases kn : Keep n
  · exact retained n pos kn
  have odd : n%2=1 := by
    by_contra no
    exact kn (.inl (by omega))
  have eq := inv n
  rw [OneFamilyRetainedSource.step_odd odd] at eq
  exact eq.trans (retained _ (by omega) (.inr (.inl (by omega))))

theorem Cover.open_steps_iff (v : Cover H K) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining H K ReachesOne := by
  constructor
  · intro done c s _
    have pos := (v.valid s).1
    have all := collatz_of_open_steps done.1 done.2
    exact iff_of_true (all _ pos) (all (9*c-1) (by omega))
  intro step
  have inv := reachesOne_shortcut_invariant
  apply open_steps_of_collatz
  intro n pos
  exact (v.constant inv (fun d s => v.all inv step d (v.valid s)) n pos).mpr ⟨0,rfl⟩

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Remaining Tracked 196609 ReachesOne := tracked.open_steps_iff

#print axioms obligation
#print axioms third
#print axioms tracked
#print axioms retains
#print axioms Cover.interval
#print axioms Cover.active
#print axioms Cover.open_steps_iff
#print axioms open_steps_iff
end CollatzConjecture.Row314SourcePrice
