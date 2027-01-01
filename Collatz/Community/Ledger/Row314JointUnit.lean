import Collatz.Community.Ledger.Row314OrbitRank
import Collatz.Community.Ledger.Row314MinimumRank
import Collatz.Community.Ledger.Row314UnitContacts
import Collatz.Community.Ledger.Row314PartialRequests

namespace CollatzConjecture.Row314JointUnit
open Row314CriticalTransfer (Inv Valid Distinct Link Active)
open Row314CommonRank (Below parent)
open Row314CriticalOriginal (old L lp two_original original_distinct original_buyer)
open Row314MinimumRank (price winner)
open Row314OrbitRank (single Origin rank Agree)
open Row314UnitSingle (Root)
open Row314UnitContacts (Near near29 near40 price29)
open Row314Ray29Transfer (B)
open Row314Ray40Price (buyer)
open Row314FilteredPairs (Filtered)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)
open ThreeLowPairRank (Q)
set_option maxRecDepth 70000
set_option maxHeartbeats 67000000
set_option exponentiation.threshold 8192

abbrev unit := rank single
def Protected (U : ℕ → ℕ) : Prop := ∀ ⦃x⦄, Active U x → x%72=10
abbrev cost (U : ℕ → ℕ) (t : ℕ) := price U unit t
abbrev Paid (U : ℕ → ℕ) (t d : ℕ) := Row314MinimumRank.Paid (cost U t) d

variable {U : ℕ → ℕ} {n b d c g t : ℕ} {P : ℕ → Prop}

theorem base : Protected old := by
  intro x a
  have := (two_original a).1
  omega

theorem common : Protected Row314CommonSparse.cost := by
  intro x a
  rcases Row314CommonSparse.classify a with ⟨q,_⟩|u
  · exact base q
  have := Row314MixedRank.profile u.support
  omega

theorem disjoint (s : Protected U) (a : Active U d) : ¬Active unit d :=
  fun h => (Row314OrbitRank.required h).1 (s a)

theorem replay (tp : 0 < t) (v : Valid d) (r : d%72=10) (inv : Inv P)
    (h : Below U P d → Q P d) (low : Below (cost U t) P d) : Q P d := by
  apply Row314MinimumRank.replay (V:=unit) tp h _ low
  intro l
  by_contra no
  exact (Row314OrbitRank.required ⟨v,P,inv,l,no⟩).1 r

theorem replay_head (tp : 0 < t) (h : ℕ) (inv : Inv P)
    (paid : Below Row314ResidualBuyerRank.rank P (parent h) → Q P (parent h))
    (low : Below (cost old t) P (parent h)) : Q P (parent h) := by
  apply replay (U:=old) (d:=parent h) tp ⟨by unfold parent; omega,by unfold parent; omega⟩
    (by unfold parent; omega) inv ((Row314CriticalHead.step inv _).mpr paid) low

theorem replay_sparse (tp : 0 < t) (v : Valid d) (r : d%72=10)
    (h : Row314CommonSparse.Paid d) : Paid Row314CommonSparse.cost t d :=
  fun P inv => replay tp v r inv (h P inv)

theorem separate (su : Distinct U) (tp : 0 < t) : Distinct (cost U t) :=
  Row314MinimumRank.distinct su (Row314OrbitRank.distinct single) tp

theorem paired (q : Origin U b n) (pick : single.pick n=some c) :
    Link U b unit c ∧ unit c=n := by
  obtain ⟨d,p,l⟩ := q.link single
  have eq : d=c := Option.some.inj (p.symm.trans pick)
  subst d
  exact ⟨l,(Row314OrbitRank.at_root q.root pick).1⟩

theorem threshold (su : Distinct U) (s : Protected U) (tp : 0 < t)
    (q : Origin U b n) :
    Paid U t b ↔ t*n < U b := by
  obtain ⟨c,p,_⟩ := q.link single
  obtain ⟨l,e⟩ := paired q p
  rw [← e]
  exact Row314MinimumRank.retained_iff su (Row314OrbitRank.distinct single) tp l
    (disjoint s l.active)

theorem exposed (su : Distinct U) (s : Protected U) (tp : 0 < t)
    (q : Origin U b n) (pick : single.pick n=some c) :
    Active (cost U t) c ↔ t*n < U b := by
  obtain ⟨l,e⟩ := paired q pick
  rw [← e]
  exact Row314MinimumRank.moved_iff su (Row314OrbitRank.distinct single) tp l
    (fun a => disjoint s a l.flip.active)

theorem same_source (tp : 0 < t) (q : Origin U b n) (pick : single.pick n=some c)
    (l : t*n < U b) :
    cost U t c=2*(t*n)+1 ∧ Link U b (cost U t) c ∧ Origin (cost U t) c n := by
  obtain ⟨f,e⟩ := paired q pick
  have x := Row314MinimumRank.move tp f (by rw [e]; exact l)
  exact ⟨by rw [← e]; exact x.1,x.2.1,c,x.2.2,e⟩

theorem stay (q : Origin U b n) (h : U b ≤ t*n) :
    cost U t b=2*U b ∧ Link U b (cost U t) b ∧ Origin (cost U t) b n := by
  obtain ⟨c,p,_⟩ := q.link single
  obtain ⟨f,e⟩ := paired q p
  have x := Row314MinimumRank.keep (t:=t) f (h.trans_eq (congrArg (t*·) e.symm))
  exact ⟨x.1,x.2.1,c,x.2.2,e⟩

theorem near_bound (q : Origin old b n) (w : Near b g) : g*n < b := by
  obtain ⟨P,inv,low,bad,f⟩ := q.obstruction
  obtain ⟨x,y,⟨xp,u,l⟩,⟨yp,v,r⟩,eq⟩ := w
  by_contra! no
  have lt : x < n := lt_of_not_ge (fun ge => (not_le_of_gt l) (no.trans (Nat.mul_le_mul_left g ge)))
  have rt : y < n := lt_of_not_ge (fun ge => (not_le_of_gt r) (no.trans (Nat.mul_le_mul_left g ge)))
  exact bad ((eq P inv low).mpr ((f.prior x xp u lt).trans (f.prior y yp v rt).symm))

theorem room (tp : 0 < t) (w : Near b g) (fee : old b=L*b) (le : t ≤ L*g)
    (v : Valid b) (row : b%72=10) : Paid old t b := by
  apply (Row314MinimumRank.paid_iff v).mpr
  intro a
  obtain ⟨x,y,l,e⟩ := (Row314MinimumRank.active_iff original_distinct
    (Row314OrbitRank.distinct single) tp).mp a
  unfold winner at e
  split at e
  next low =>
    subst x
    have lt := near_bound (n:=unit y) ⟨y,l,rfl⟩ w
    have cap := Nat.mul_le_mul_right (unit y) le
    rw [mul_assoc] at cap
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left lt lp))
      (fee.symm.trans_le (low.trans cap))
  next =>
    subst y
    have ex := l.flip.active
    have u := (Row314OrbitRank.required ex).1
    exact u row

theorem purchase29 (i : ℕ) : Paid old (L*136) (B i) :=
  room (Nat.mul_pos lp (by decide)) (near29 i) (price29 i) le_rfl
    ⟨by unfold B; omega,by unfold B; omega⟩ (by unfold B; omega)

theorem purchase40 (i : ℕ) : Paid old (L*136) (buyer i) :=
  room (Nat.mul_pos lp (by decide)) (near40 i) (original_buyer i)
    (Nat.mul_le_mul_left L (by decide)) ⟨by unfold buyer; omega,by unfold buyer; omega⟩
    (by unfold buyer; omega)

theorem size (q : Origin old b n) (w : Near b g) (p : single.pick n=some c) :
    n < 6*c ∧ c ≤ 256*n+179 ∧ g*c < 257*b := by
  obtain ⟨l,e⟩ := paired q p
  obtain ⟨_,lt,le,r⟩ := Row314OrbitRank.required l.flip.active
  change rank single c=n at e
  rw [e] at lt le r
  refine ⟨r,le,?_⟩
  calc
    _ ≤ g*(257*n) := Nat.mul_le_mul_left g lt.le
    _ = 257*(g*n) := by ring
    _ < 257*b := Nat.mul_lt_mul_of_pos_left (near_bound q w) (by decide)

/-- The same issuer determines the physical case on the new rank.
The 40 comparison is more than five times smaller. -/
theorem index40 {i : ℕ} (q : Origin old (buyer i) n) (p : single.pick n=some c) :
    Active (cost old (L*136)) c ∧ 5*c < buyer i ∧ Origin (cost old (L*136)) c n := by
  have lt := (threshold (t:=L*136) original_distinct base (Nat.mul_pos lp (by decide)) q).mp (purchase40 i)
  have m := same_source (Nat.mul_pos lp (by decide)) q p lt
  have w := (size q (near40 i) p).2.2
  exact ⟨m.2.1.flip.active,by omega,m.2.2⟩

def Guarded (b : ℕ) :=
  ∃ h j c m, b=parent h ∧ Filtered h j c m ∧ ¬Row314PartialRequests.Family (parent j)

theorem guarded (a : Active old b) : Guarded b := by
  obtain ⟨h,rfl,_⟩ := Row314CriticalHead.guards a
  obtain ⟨j,c,n,k,x⟩ := Row314RequestedHead.from_old a
  have f := Row314FilteredPairs.need (Row314PairedFrontier.keep k x) x
  exact ⟨h,j,c,n,rfl,f,Row314PartialAudit.outside f.kept.1.revised.2.1⟩

structure Source (b n : ℕ) : Prop where
  original : Guarded b
  root : Root n
  paired : Origin old b n
  bounded : ∀ g, Near b g → g*n < b
  affordable : ∀ p c, Row314UnitSingle.Bridge p n c → old b ≤ old c

theorem source (q : Origin old b n) : Source b n := by
  obtain ⟨_,_,l⟩ := q.link single
  exact ⟨guarded l.active,q.root,q,fun _ => near_bound q,fun _ _ => q.price⟩

def Prior (U : ℕ → ℕ) (k : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ c, Valid c → U c ≤ k → Q P c

theorem before_iff (tp : 0 < t) (inv : Inv P) (e : cost U t c=2*(t*n)+1)
    (h : unit c=n) :
    Below (cost U t) P c ↔ Agree P n ∧ Prior U (t*n) P := by
  constructor
  · intro low
    have f : price U unit t c=2*(t*unit c)+1 := by rw [h]; exact e
    have a := Row314OrbitRank.prior single inv (Row314MinimumRank.scaled tp f low)
    refine ⟨?_,?_⟩
    · rw [← h]; exact a
    intro x v le
    apply low _ v.1 v.2
    rw [e]
    exact (min_le_left (2*U x) (2*(t*unit x)+1)).trans_lt (by omega)
  rintro ⟨a,w⟩ x p u le
  rw [e] at le
  by_cases l : U x ≤ t*n
  · exact w _ ⟨p,u⟩ l
  have lt : unit x < n := by
    by_contra! ge
    have := Nat.mul_le_mul_left t ge
    change min (2*U x) (2*(t*unit x)+1) < 2*(t*n)+1 at le
    omega
  exact Row314OrbitRank.earlier single inv a ⟨p,u⟩ lt

theorem identified (tp : 0 < t) (inv : Inv P) (q : Origin U b n)
    (p : single.pick n=some c) (l : t*n < U b) :
    (Below (cost U t) P c → Q P c) ↔ (Agree P n → Prior U (t*n) P → (P n ↔ P 1)) := by
  have e := (same_source tp q p l).1
  have h := (paired q p).2
  have test := before_iff tp inv e h
  have cmp (a : Agree P n) : Q P c ↔ (P n ↔ P 1) := by
    apply Row314OrbitRank.pinned inv q.root p
    apply (Row314OrbitRank.below_iff single inv c).mpr
    rw [show rank single c=n from h]
    exact a
  exact ⟨fun y a w => (cmp a).mp (y (test.mpr ⟨a,w⟩)),
    fun y v => (cmp (test.mp v).1).mpr (y (test.mp v).1 (test.mp v).2)⟩

/-- Only the cheaper member of every pair is required. -/
def Remaining (t : ℕ) (P : ℕ → Prop) :=
  ∀ b n, Source b n →
    (old b ≤ t*n → Below (cost old t) P b → Q P b) ∧
    (t*n < old b → Agree P n → Prior old (t*n) P → (P n ↔ P 1))

theorem all (tp : 0 < t) (inv : Inv P) (solve : Remaining t P) :
    ∀ b, Valid b → Q P b := by
  have h (k : ℕ) : ∀ d, Valid d → cost old t d=k → Q P d := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro d v eq
      have low : Below (cost old t) P d :=
        fun c p u lt => ih _ (lt.trans_eq eq) c ⟨p,u⟩ rfl
      by_contra no
      have a : Active (cost old t) d := ⟨v,P,inv,low,no⟩
      obtain ⟨x,y,l,e⟩ := (Row314MinimumRank.active_iff original_distinct
        (Row314OrbitRank.distinct single) tp).mp a
      have q : Origin old x (unit y) := ⟨y,l,rfl⟩
      have w := solve x _ (source q)
      unfold winner at e
      split at e
      next le =>
        subst d
        exact no (w.1 le low)
      next ng =>
        subst d
        have lt := lt_of_not_ge ng
        have p := (Row314OrbitRank.active l.flip.active).2.1
        exact no ((identified tp inv q p lt).mpr (w.2 lt) low)
  exact fun x v => h _ x v rfl

theorem open_steps_iff (tp : 0 < t) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining t ReachesOne := by
  constructor
  · intro done b n q
    have ok := collatz_of_open_steps done.1 done.2
    have p := q.root.1
    obtain ⟨_,l,_⟩ := q.paired
    have w := l.first.1
    exact ⟨fun _ _ => iff_of_true (ok b w) (ok (9*b-1) (by omega)),
      fun _ _ _ => iff_of_true (ok n (by omega)) (ok 1 (by decide))⟩
  intro solve
  have gates := all tp reachesOne_shortcut_invariant solve
  apply Row314FilteredPairs.open_steps_iff.mpr
  intro h _ _
  exact gates (parent h) ⟨by unfold parent; omega,by unfold parent; omega⟩

#print axioms replay_head
#print axioms replay_sparse
#print axioms separate
#print axioms threshold
#print axioms exposed
#print axioms same_source
#print axioms stay
#print axioms near_bound
#print axioms purchase29
#print axioms purchase40
#print axioms size
#print axioms index40
#print axioms source
#print axioms before_iff
#print axioms identified
#print axioms all
#print axioms open_steps_iff
end CollatzConjecture.Row314JointUnit
