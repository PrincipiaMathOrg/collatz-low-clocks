import Collatz.Community.Ledger.Row314SparseTransport
import Collatz.Community.Ledger.Row314Ray40Prior
import Collatz.Community.Ledger.Row314OrbitSource
import Collatz.Community.Ledger.Row314MixedRank
import Collatz.Community.Ledger.Row314FilteredPairs
import Collatz.Community.Ledger.Row314PartialRequests
import Collatz.Community.Ledger.ForwardSourceReduction

namespace CollatzConjecture.Row314Q0Pivot
open Row314SparseIntersection (Block Member unionCost)
open Row314CriticalTransfer (Inv)
open OneFamilyRetainedSource (live step_odd)
open OneFamilyChainEndToEnd (V label_iterate)
open TriplingOneFamilySparseRequests (sparse_profile rank_at_sparse drops_sound)
open Row314Ray40Prior (D)
open Row314Ray40Contacts (X W)
open Row314Ray40Price (buyer)
open Row314CriticalOriginal (old)
open ThreeLowPairRank (Q)
open private two from Collatz.Community.Ledger.Row314SparseIntersection

set_option maxHeartbeats 20000000
set_option maxRecDepth 60000

variable {P : ℕ → Prop} {U T : ℕ → ℕ} {b y c m d t : ℕ}

theorem low (inv : Inv P) (r : d%144=10) :
    0 < d/8 ∧ d=8*(d/8)+2 ∧ (P d ↔ P (d/8)) := by
  let u := d/8
  have f : d=8*u+2 := by unfold u; omega
  have o : u%2=1 := by unfold u; omega
  have h1 : shortcutStep d=4*u+1 := by
    rw [shortcutStep,if_pos (Nat.even_iff.mpr (by omega))]
    omega
  have h2 : shortcutStep (4*u+1)=6*u+2 := by
    rw [step_odd (by omega : (4*u+1)%2=1)]
    omega
  have h3 : shortcutStep (6*u+2)=3*u+1 := by
    rw [shortcutStep,if_pos (Nat.even_iff.mpr (by omega))]
    omega
  have h4 : shortcutStep (3*u+1)=shortcutStep u := by
    rw [step_odd o,shortcutStep,if_pos (Nat.even_iff.mpr (by omega))]
  have z : shortcutStep^[4] d=shortcutStep u := by
    change shortcutStep (shortcutStep (shortcutStep (shortcutStep d)))=shortcutStep u
    rw [h1,h2,h3,h4]
  have a := label_iterate inv 4 d
  rw [z] at a
  exact ⟨by omega,f,a.trans (inv u).symm⟩

variable (x : Block U b T y c m)
include x

theorem self : Member U b T y c m m :=
  Row314JointCut.reflexive (unionCost U b T y) b V c m

theorem alive : live m := by
  apply (Row314SparseTransport.safe m m _).mpr
  intro i _ p
  exact x.cut.least _ p ((label_iterate x.budgets.1 i m).mp (self x))

theorem except39 : ¬Member U b T y c m 39 := by
  intro h
  have a := (label_iterate x.budgets.1 23 39).mp h
  rw [show shortcutStep^[23] 39=1 by decide +kernel] at a
  exact (not_le_of_gt x.cut.large) (x.cut.least 1 (by decide) a)

theorem ceiling (r : d%144=10) (h : Member U b T y c m (4*d-1))
    (a : live (4*d-1)) : c ≤ d ∨ 8*m+2 ≤ d := by
  obtain ⟨u,p,eq⟩ := low x.budgets.1 r
  by_cases hit : Member U b T y c m d
  · have z := x.cut.least _ u (eq.mp hit)
    exact .inr (by omega)
  have ne : d≠10 := by
    rintro rfl
    exact except39 x h
  have f : d=154+144*(d/144-1) := by omega
  have s : TriplingMersenneSupport.S d := by
    rw [f] at a ⊢
    exact Row314SparseTransport.support _ a
  have miss : ¬Q (Member U b T y c m) d :=
    fun yes => hit (yes.mpr ((two x.budgets.1 (by omega : 0 < d)).mp h))
  exact .inl ((x.prices (d:=d) ⟨by omega,by omega⟩ miss).2.2.trans_eq (rank_at_sparse s))

theorem orientation :
    (8*m+2 ≤ c ∧ Member U b T y c m c ∧ ¬Member U b T y c m (9*c-1)) ∨
    (¬Member U b T y c m c ∧ Member U b T y c m (9*c-1)) := by
  have no := x.budgets.2.2.2.2.2.2
  by_cases hit : Member U b T y c m c
  · obtain ⟨u,p,eq⟩ := low x.budgets.1 (sparse_profile x.sparse.1)
    have z := x.cut.least _ u (eq.mp hit)
    exact .inl ⟨by omega,hit,fun k => no (iff_of_true hit k)⟩
  right
  refine ⟨hit,?_⟩
  by_contra h
  exact no (iff_of_false hit h)

theorem pin : m%576=39 ↔ m=4*c-1 := by
  have bound := x.bounds.2.2.1
  have row := sparse_profile x.sparse.1
  constructor
  · intro r
    have f : 4*((m+1)/4)-1=m := by omega
    have le := ceiling x (d:=(m+1)/4) (by omega)
      (by rw [f]; exact self x) (by rw [f]; exact alive x)
    omega
  omega

theorem sharpen (r : m%576=39) :
    c=(m+1)/4 ∧ ¬Member U b T y c m c ∧ Member U b T y c m (9*c-1) := by
  have f := (pin x).mp r
  have z := sparse_profile x.sparse.1
  rcases orientation x with ⟨bad,_⟩|w
  · omega
  exact ⟨by omega,w⟩

omit x in
theorem ray (z : Block old (buyer t) T y c m) (r : m%576=39) :
    7667*c < buyer t ∧
    (¬Member old (buyer t) T y c m (X t) → 349523*c < buyer t) ∧
    (m=D t → c=77315626+60466176*t) := by
  obtain ⟨l,_,w⟩ := Row314Ray40Prior.limit z
  obtain ⟨f,_⟩ := sharpen z r
  have big : 40000000000 < buyer t := by unfold buyer; omega
  refine ⟨by omega,fun no => ?_,?_⟩
  · have u := (w no).1
    omega
  unfold D
  omega

omit x in
theorem w_branch (z : Block old (buyer t) T y c m)
    (w : Member old (buyer t) T y c m (W t)) :
    c ≤ 77315626+60466176*t ∨ 32*m+7 ≤ D t ∨
    ∃ i, i ≤ Nat.size (D t) ∧ m ≤ shortcutStep^[i] (D t) ∧ shortcutStep^[i] (D t) < D t := by
  have h := (Row314Ray40Prior.contacts z.budgets.1 t).2.1.mpr w
  by_cases a : live (D t)
  · let k := 77315626+60466176*t
    have f : 4*k-1=D t := by unfold k D; omega
    rcases ceiling z (d:=k) (by unfold k; omega)
      (by rw [f]; exact h) (by rw [f]; exact a) with l|r
    · exact .inl l
    exact .inr (.inl (by omega))
  have miss : ¬ Row314SparseTransport.Safe (D t) (D t) (Nat.size (D t)) :=
    fun u => a ((Row314SparseTransport.safe _ _ _).mpr u)
  unfold Row314SparseTransport.Safe at miss
  push Not at miss
  obtain ⟨i,le,p,lt⟩ := miss
  exact .inr (.inr ⟨i,le,z.cut.least _ p ((label_iterate z.budgets.1 i (D t)).mp h),lt⟩)

#print axioms low
#print axioms alive
#print axioms except39
#print axioms ceiling
#print axioms orientation
#print axioms pin
#print axioms sharpen
#print axioms ray
#print axioms w_branch
end CollatzConjecture.Row314Q0Pivot

namespace CollatzConjecture.Row314PinInvariant
open Row314OrbitSource (Orbit invariant)
open Row314CriticalTransfer (Active Valid Inv)
open Row314CommonRank (Below)
open Row314SparseIntersection (Block Member)
open Row314Q0Pivot (pin low)
open OneFamilyRetainedSource (live)
open TriplingOneFamilySparseRequests (RequestRay RayBounds SourceRule source parent drops_sound)
open ThreeLowPairRank (Q)
open private two from Collatz.Community.Ledger.Row314SparseIntersection

set_option maxRecDepth 65000
set_option maxHeartbeats 20000000

variable {U T R : ℕ → ℕ} {P : ℕ → Prop} {b y c m z : ℕ}

/-- An actual least positive point of a separated component. -/
structure Least (P : ℕ → Prop) (m : ℕ) : Prop where
  positive : 1 < m
  inside : P m
  least : ∀ z, 0 < z → P z → m ≤ z

theorem base (x : Block U b T y c m) : Least (Member U b T y c m) m :=
  ⟨x.cut.large,Row314Q0Pivot.self x,x.cut.least⟩

theorem Least.small (l : Least P m) (pos : 0 < z) (lt : z < m) : ¬P z :=
  fun t => (not_le_of_gt lt) (l.least z pos t)

theorem Least.live (l : Least P m) (inv : Inv P) : OneFamilyRetainedSource.live m := by
  apply (Row314SparseTransport.safe m m _).mpr
  intro i _ p
  exact l.least _ p ((OneFamilyChainEndToEnd.label_iterate inv i m).mp l.inside)

theorem Least.original (l : Least P (4*c-1)) (inv : Inv P) (p : Valid c) : ¬Q P c := by
  have h := l.positive
  intro yes
  have g : P c := yes.mpr ((two inv p.1).mp l.inside)
  exact l.small p.1 (by omega) g

theorem Least.order (l : Least P (4*c-1)) (inv : Inv P)
    (prior : ∀ d, Valid d → R d < R c → d < c) : Below R P c := by
  intro d pos r lt
  have pd := prior d ⟨pos,r⟩ lt
  have x := l.small pos (by omega)
  have y : ¬P (9*d-1) := fun g => l.small (z:=4*d-1) (by omega) (by omega) ((two inv pos).mpr g)
  exact iff_of_false x y

theorem Least.pin (l : Least P (4*c-1)) (inv : Inv P) (p : Valid c)
    (prior : ∀ d, Valid d → R d < R c → d < c) : Active R c :=
  ⟨p,P,inv,l.order inv prior,l.original inv p⟩

theorem frozen (x : Block U b T y c m) (r : m%576=39)
    (prior : ∀ d, Valid d → R d < R c → d < c) : Active R c := by
  have f := base x
  have v := x.last.second
  have eq := (pin x).mp r
  exact (show Least (Member U b T y c m) (4*c-1) by rw [←eq]; exact f).pin x.budgets.1 v prior

theorem physical (x : Block U b T y c m) (r : m%576=39)
    (e : R c=c) (floor : ∀ d, d ≤ R d) : Active R c :=
  frozen x r (fun d _ h => (floor d).trans_lt (h.trans_eq e))

/-- A normalized comparison crossing this component cannot be earlier.
The only equality case has a live high source, so a high drop forces a
strictly larger incoming comparison. -/
theorem later (l : Least P (4*c-1)) (inv : Inv P) {d : ℕ}
    (p : 0 < d) (bad : ¬Q P d) (fall : ¬live (4*d-1)) : c < d := by
  by_contra! le
  rcases le.eq_or_lt with eq|lt
  · subst d
    exact fall (l.live inv)
  exact bad (iff_of_false (l.small p (by omega))
    (fun q => l.small (z:=4*d-1) (by omega) (by omega) ((two inv p).mpr q)))

theorem clean (pos : 1 < 4*c-1) (no : ∀ z, 0 < z → z < 4*c-1 → ¬Orbit (4*c-1) z) :
    Least (Orbit (4*c-1)) (4*c-1) := by
  exact ⟨pos,Row314OrbitSource.self _,fun z p t => le_of_not_gt (fun lt => no z p lt t)⟩

theorem compulsory (pos : 1 < 4*c-1) (valid : Valid c)
    (no : ∀ z, 0 < z → z < 4*c-1 → ¬Orbit (4*c-1) z)
    (pay : ∀ P, Row314CriticalTransfer.Inv P → Below R P c → Q P c) :
    ∃ d, Valid d ∧ c < d ∧ R d < R c ∧ ¬Q (Orbit (4*c-1)) d := by
  have l:=clean pos no
  have inv:=invariant (4*c-1)
  have miss := l.original inv valid
  by_contra absent
  apply miss
  apply pay _ inv
  intro d p u lt
  by_contra bad
  have gt : c < d := by
    by_contra! le
    rcases le.eq_or_lt with eq|earlier
    · subst d
      exact (lt_irrefl _ lt)
    exact bad (iff_of_false (l.small p (by omega))
      (fun h => l.small (z:=4*d-1) (by omega) (by omega) ((two inv p).mpr h)))
  exact absent ⟨d,⟨p,u⟩,gt,lt,bad⟩

#print axioms base
#print axioms Least.live
#print axioms Least.order
#print axioms Least.pin
#print axioms frozen
#print axioms physical
#print axioms later
#print axioms compulsory
end CollatzConjecture.Row314PinInvariant

namespace CollatzConjecture.Row314SingleSwap
open Row314CriticalTransfer (Active Link Distinct Valid Inv)
open Row314CriticalOriginal (old L lp original_buyer two_original original_distinct)
open Row314CommonRank (Below parent)
open Row314Ray40Price (buyer)
open Row314FilteredPairs (Filtered)
open OneFamilyChainEndToEnd (label_iterate reachesOne_shortcut_invariant)
open ThreeLowPairRank (Q)

set_option maxRecDepth 65000
set_option maxHeartbeats 32000000
set_option exponentiation.threshold 8192

abbrev donor (t : ℕ) := 1334507155066+1043677052928*t
abbrev idx (d : ℕ) := (d-1334507155066)/1043677052928

theorem index_donor (t : ℕ) : idx (donor t)=t := by unfold idx donor; omega

theorem sizes (t : ℕ) :
    81*donor t+1966=4*buyer t ∧ 20*donor t < buyer t ∧
      donor t%144=10 ∧ buyer t%576=82 := by
  unfold donor buyer
  omega

private theorem run (a d j l s : ℕ) (dv : 2^j ∣ d)
    (check : shortcutStep^[j] a=l ∧ shortcutSlope j a*(d/2^j)=s) (t : ℕ) :
    shortcutStep^[j] (a+d*t)=l+s*t := by
  rw [ForwardSourceReduction.iterate_on_ray dv,check.1,check.2]

private theorem high (a d j l s : ℕ) (pos : 0 < a) (dv : 2^j ∣ 9*d)
    (check : shortcutStep^[j] (9*a-1)=l ∧ shortcutSlope j (9*a-1)*(9*d/2^j)=s) (t : ℕ) :
    shortcutStep^[j] (9*(a+d*t)-1)=l+s*t := by
  rw [show 9*(a+d*t)-1=9*a-1+(9*d)*t by rw [Nat.mul_add,← Nat.mul_assoc]; omega]
  exact run _ _ j _ _ dv check t

theorem clocks (t : ℕ) :
    shortcutStep^[30] (buyer t)=shortcutStep^[32] (9*donor t-1) ∧
    shortcutStep^[30] (9*buyer t-1)=shortcutStep^[32] (donor t) := by
  constructor
  · exact (run 27023769890578 21134460321792 30 40125677255 31381059609
      (by decide +kernel) (by decide +kernel) t).trans
      (high 1334507155066 1043677052928 32 40125677255 31381059609
        (by decide) (by decide +kernel) (by decide +kernel) t).symm
  exact (high 27023769890578 21134460321792 30 120377031761 94143178827
      (by decide) (by decide +kernel) (by decide +kernel) t).trans
      (run 1334507155066 1043677052928 32 120377031761 94143178827
        (by decide +kernel) (by decide +kernel) t).symm

variable {b d t : ℕ} {P : ℕ → Prop}

theorem labels (inv : Inv P) (t : ℕ) :
    (P (buyer t) ↔ P (9*donor t-1)) ∧ (P (9*buyer t-1) ↔ P (donor t)) := by
  obtain ⟨l,r⟩ := clocks t
  have x := label_iterate inv 30 (buyer t)
  have y := label_iterate inv 30 (9*buyer t-1)
  rw [l] at x
  rw [r] at y
  exact ⟨x.trans (label_iterate inv 32 (9*donor t-1)).symm,
    y.trans (label_iterate inv 32 (donor t)).symm⟩

theorem equivalent (inv : Inv P) (t : ℕ) : Q P (buyer t) ↔ Q P (donor t) := by
  obtain ⟨l,r⟩ := labels inv t
  unfold Q
  rw [l,r]
  exact iff_comm

/-- Make exactly one capped offer for each buyer, just below its old price. -/
noncomputable def cost (d : ℕ) : ℕ :=
  if d=donor (idx d) then min (2*old d) (2*old (buyer (idx d))-1)
  else 2*old d

theorem ceiling (d : ℕ) : cost d ≤ 2*old d := by
  unfold cost
  split
  · exact min_le_left _ _
  exact le_rfl

theorem offer (t : ℕ) :
    cost (donor t)=min (2*old (donor t)) (2*old (buyer t)-1) := by
  unfold cost
  rw [index_donor,if_pos rfl]

theorem ordinary (p : b%144≠10) : cost b=2*old b := by
  unfold cost
  split
  · rename_i e
    exact (p ((congrArg (fun y : ℕ => y%144) e).trans (sizes (idx b)).2.2.1)).elim
  exact rfl

theorem buyer_price (t : ℕ) : cost (buyer t)=2*old (buyer t) :=
  ordinary (by unfold buyer; omega)

theorem strict (t : ℕ) : cost (donor t) < cost (buyer t) := by
  rw [offer,buyer_price,original_buyer]
  have pos := Nat.mul_pos lp (show 0 < buyer t by unfold buyer; omega)
  omega

theorem cheaper (eq : cost b=2*old b) (low : Below cost P b) : Below old P b := by
  intro d p u lt
  exact low d p u ((ceiling d).trans_lt (by omega))

theorem replay (h : ℕ) (inv : Inv P)
    (known : Below Row314ResidualBuyerRank.rank P (parent h) → Q P (parent h))
    (low : Below cost P (parent h)) : Q P (parent h) :=
  (Row314CriticalHead.step inv (parent h)).mpr known
    (cheaper (ordinary (b:=parent h) (by unfold parent; omega)) low)

theorem ray (t : ℕ) (inv : Inv P) (low : Below cost P (buyer t)) : Q P (buyer t) := by
  apply (equivalent inv t).mpr
  exact low (donor t) (by unfold donor; omega) (by unfold donor; omega) (strict t)

theorem vb (t : ℕ) : Valid (buyer t) := by unfold Valid buyer; omega
theorem vd (t : ℕ) : Valid (donor t) := by unfold Valid donor; omega

/-- Under a failed comparison the donor cannot be using its old price.
That would make a residue 10 mod 144 an original active buyer. -/
theorem exact_price (a : Active cost (donor t)) :
    cost (donor t)=2*old (buyer t)-1 ∧ cost (donor t) < 2*old (donor t) := by
  have ne : cost (donor t)≠2*old (donor t) := by
    intro eq
    obtain ⟨v,P,inv,low,bad⟩ := a
    have o : Active old (donor t) := ⟨v,P,inv,cheaper eq low,bad⟩
    have pr := (two_original o).1
    have sp := (sizes t).2.2.1
    omega
  have cap := offer t
  omega

theorem preimage (inv : Inv P) (low : Below old P b) (v : Valid d) (bad : ¬ Q P d)
    (lt : cost d < 2*old b) :
    ∃ s, d=donor s ∧ old (buyer s)=old b ∧ Active old (buyer s) := by
  have base : old b ≤ old d := le_of_not_gt (fun h => bad (low d v.1 v.2 h))
  have hit : d=donor (idx d) := by
    by_contra no
    unfold cost at lt
    rw [if_neg no] at lt
    omega
  let s := idx d
  have e : d=donor s := hit
  have fail : ¬Q P (buyer s) := by
    intro ok
    apply bad
    rw [e]
    exact (equivalent inv s).mp ok
  have cmp : old b ≤ old (buyer s) :=
    le_of_not_gt (fun h => fail (low _ (vb s).1 (vb s).2 h))
  rw [e,offer] at lt
  rw [e] at base
  have eq : old (buyer s)=old b := by omega
  exact ⟨s,e,eq,vb s,P,inv,fun x p u h => low x p u (h.trans_eq eq),fail⟩

theorem transfer_low (inv : Inv P) (low : Below old P (buyer t)) :
    Below cost P (donor t) := by
  intro d p u h
  by_contra no
  have lt := h.trans (strict t)
  rw [buyer_price] at lt
  obtain ⟨s,e,eq,_⟩ := preimage inv low ⟨p,u⟩ no lt
  have base : old (buyer t) ≤ old d := le_of_not_gt (fun g => no (low _ p u g))
  rw [e,offer,offer] at h
  rw [e] at base
  omega

theorem original_low (inv : Inv P) (low : Below cost P (donor t)) (bad : ¬Q P (donor t)) :
    Below old P (buyer t) := by
  have price := (exact_price (t:=t) ⟨vd t,P,inv,low,bad⟩).1
  intro d p u h
  exact low _ p u ((ceiling d).trans_lt (by omega))

/-- Per invariant, the exact outstanding step at a capped donor is the
previous outstanding step at its buyer. -/
theorem step_iff (inv : Inv P) (t : ℕ) :
    (Below cost P (donor t) → Q P (donor t)) ↔
      (Below Row314ResidualBuyerRank.rank P (buyer t) → Q P (buyer t)) := by
  rw [← Row314CriticalHead.step inv (buyer t)]
  constructor
  · exact fun buy low => (equivalent inv t).mpr (buy (transfer_low inv low))
  intro buy low
  by_contra bad
  exact bad ((equivalent inv t).mp (buy (original_low inv low bad)))

theorem active_iff (t : ℕ) : Active cost (donor t) ↔ Active old (buyer t) := by
  constructor
  · rintro ⟨_,P,inv,low,bad⟩
    exact ⟨vb t,P,inv,original_low inv low bad,fun h => bad ((equivalent inv t).mp h)⟩
  rintro ⟨_,P,inv,low,bad⟩
  exact ⟨vd t,P,inv,transfer_low inv low,fun h => bad ((equivalent inv t).mpr h)⟩

theorem unchanged (out : ∀ t, b≠buyer t) (miss : ∀ t, b≠donor t) :
    Active cost b ↔ Active old b := by
  have eq : cost b=2*old b := by unfold cost; rw [if_neg (miss (idx b))]
  constructor
  · rintro ⟨v,P,inv,low,bad⟩
    exact ⟨v,P,inv,cheaper eq low,bad⟩
  intro a
  have keep := a
  obtain ⟨v,P,inv,low,bad⟩ := a
  refine ⟨v,P,inv,?_,bad⟩
  intro d p u lt
  rw [eq] at lt
  by_contra no
  obtain ⟨s,_,price,act⟩ := preimage inv low ⟨p,u⟩ no lt
  exact out s (original_distinct keep act price.symm)

theorem classify (a : Active cost d) :
    (Active old d ∧ ∀ t, d≠buyer t) ∨ ∃ t, d=donor t ∧ Active old (buyer t) := by
  by_cases hit : ∃ t, d=donor t
  · obtain ⟨t,rfl⟩ := hit
    exact .inr ⟨t,rfl,(active_iff t).mp a⟩
  have out (t : ℕ) : d≠buyer t := by
    intro e
    rw [e] at a
    obtain ⟨_,P,inv,low,bad⟩ := a
    exact bad (ray t inv low)
  exact .inl ⟨(unchanged out (fun s eq => hit ⟨s,eq⟩)).mp a,out⟩

theorem paired (a : Active old (buyer t)) : Link old (buyer t) cost (donor t) := by
  obtain ⟨v,P,inv,low,bad⟩ := a
  exact ⟨v,vd t,⟨P,inv,low,transfer_low inv low,bad⟩,
    .inr ⟨fun _ i _ _ => (labels i t).1,fun _ i _ _ => (labels i t).2⟩⟩

def Guarded (b : ℕ) :=
  ∃ h j c m, b=parent h ∧ Filtered h j c m ∧ ¬Row314PartialRequests.Family (parent j)

theorem guarded (a : Active old b) : Guarded b := by
  obtain ⟨h,rfl,_⟩ := Row314CriticalHead.guards a
  obtain ⟨j,c,m,p,x⟩ := Row314RequestedHead.from_old a
  have f := Row314FilteredPairs.need (Row314PairedFrontier.keep p x) x
  exact ⟨h,j,c,m,rfl,f,Row314PartialAudit.outside f.kept.1.revised.2.1⟩

def Needed (d : ℕ) :=
  (Guarded d ∧ ∀ t, d≠buyer t) ∨
  (∃ t, d=donor t ∧ Guarded (buyer t) ∧ cost d=2*old (buyer t)-1 ∧
    cost d < 2*old d ∧ 20*d < buyer t)

theorem needed (a : Active cost d) : Needed d := by
  rcases classify a with ⟨o,h⟩|⟨t,rfl,o⟩
  · exact .inl ⟨guarded o,h⟩
  exact .inr ⟨t,rfl,guarded o,(exact_price a).1,(exact_price a).2,(sizes t).2.1⟩

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ d, Valid d → Needed d → Below cost P d → Q P d

theorem all (inv : Inv P) (solve : Remaining P) :
    ∀ b, Valid b → Q P b := by
  have h (k : ℕ) : ∀ d, Valid d → cost d=k → Q P d := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro d v eq
      have low : Below cost P d := fun c p u lt => ih _ (lt.trans_eq eq) c ⟨p,u⟩ rfl
      by_contra miss
      exact miss (solve d v (needed ⟨v,P,inv,low,miss⟩) low)
  exact fun d v => h _ d v rfl

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne := by
  constructor
  · intro done d v _ _
    have ok := collatz_of_open_steps done.1 done.2
    have p := v.1
    exact iff_of_true (ok _ p) (ok (9*d-1) (by omega))
  intro solve
  have inv := reachesOne_shortcut_invariant
  have gates := all inv solve
  apply Row314FilteredPairs.open_steps_iff.mpr
  intro h _ _
  exact gates (parent h) ⟨by unfold parent; omega,by unfold parent; omega⟩

#print axioms sizes
#print axioms clocks
#print axioms equivalent
#print axioms strict
#print axioms replay
#print axioms ray
#print axioms exact_price
#print axioms step_iff
#print axioms active_iff
#print axioms unchanged
#print axioms classify
#print axioms paired
#print axioms guarded
#print axioms needed
#print axioms all
#print axioms open_steps_iff
end CollatzConjecture.Row314SingleSwap
