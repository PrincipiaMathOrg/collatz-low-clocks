import Collatz.Community.Ledger.Row314RelaySpan
import Collatz.Community.Ledger.Row314CommonSparse
import Collatz.Community.Ledger.Row314FourIntervalCore

namespace CollatzConjecture.Row314RelayStock
open Row314CriticalTransfer (Valid Active Distinct Inv Link exists_link)
open Row314CommonRank (Guard parent Below)
open Row314CriticalOriginal (old original_distinct L)
open Row314CostedPointed (K cap terminal)
open Row314FirstMeet (Initial)
open Row314FirstCut (Genuine)
open Row314OrbitSource (Orbit)
open Row314OwnTwoLift (OwnOne)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314TwoFamilyIndependentPointed (fee)
open Row314OwnOneFullGradeTable (grade)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor Middle)
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open private stock Residual Discounted purchases from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private tariff positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
open private oldPaid five from Collatz.Community.Ledger.Row314CostedPointed
open private live_of_guard from Collatz.Community.Ledger.Row314OwnTwoLift

set_option maxRecDepth 90000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 8192

noncomputable abbrev base := stock

variable {b c d p h x n k : ℕ} {P : ℕ → Prop}

theorem responsible (a : Active base p) :
    ∃ h, p=parent h ∧ Guard h ∧ Residual h := by
  classical
  obtain ⟨⟨pos,unit⟩,P,i,l,no⟩ := a
  obtain ⟨h,rfl,g⟩ := Row314LocalPayment.guarded_step i
    ((positive 0).trans_le (tariff.bounded 0)) tariff.bounded pos unit l no
  refine ⟨h,rfl,g,?_⟩
  by_contra off
  exact no (oldPaid i tariff (purchases i) g off l)

def Five (p : ℕ) : Prop :=
  ∃ h, p=parent h ∧ Guard h ∧ Residual h ∧ h%8=7

def Cases (p : ℕ) : Prop :=
  (OwnOne p ∧ Shield p ∧ base p=2^30*p) ∨
  (Five p ∧ p%2304=2098 ∧
    ((Floor LowDonors p ∧ base p=p) ∨
     (¬Floor LowDonors p ∧ Middle p ∧ base p=2^65*p)))

theorem shield (one : b%576=82) (held : Shield b) : base b=2^30*b := by
  have live : Live b := by
    obtain ⟨k,eq,ev⟩ : ∃ k, b=parent k ∧ k%2=0 := ⟨b/288,by unfold parent;omega,by omega⟩
    rw [eq]
    exact Row314OwnOneTwinVariableClock.own1_live ev
  have eq : base b=fee b*b := ThreeRow314Price.at_open314 live (by omega)
  rw [eq,fee,Row314TwoFamilyPrice.off_six grade (by omega),
    Row314FlexiblePrice.at_low grade one held]
  <;> rfl

theorem cases_of (a : Active base p) : Cases p := by
  obtain ⟨h,rfl,g,r⟩ := responsible a
  rcases Row314CostedPointed.classify g r with u | ph
  · have one := u.1
    have held : Shield (parent h) := by
      rcases r.1 with ⟨_,s⟩ | ⟨five,_⟩
      · exact s
      change (82+288*h)%576=82 at one
      omega
    exact .inl ⟨u,held,shield one held⟩
  exact .inr ⟨⟨h,rfl,g,r,ph⟩,by unfold parent;omega,Row314RelayCrown.owner_stock g r ph⟩

theorem prices (a : Active base p) :
    p%4=2 ∧ (base p=p ∨ base p=2^30*p ∨ base p=2^65*p) := by
  rcases cases_of a with ⟨⟨one,_⟩,_,q⟩|⟨_,phase,⟨_,q⟩|⟨_,_,q⟩⟩
  · exact ⟨by omega,.inr (.inl q)⟩
  · exact ⟨by omega,.inl q⟩
  exact ⟨by omega,.inr (.inr q)⟩

theorem distinct : Distinct base := by
  intro x y a b eq
  obtain ⟨px,tx⟩ := prices a
  obtain ⟨py,ty⟩ := prices b
  rcases tx with x0|x1|x2 <;> rcases ty with y0|y1|y2 <;> omega

theorem floor (a : Active base p) : p ≤ base p := by
  have h := (prices a).2
  omega

/-- Short interval at the actual price before terminal discounts. -/
theorem active (f : Genuine n) (a : Active base p) :
    128*n ≤ 243*base p+10 := by
  rcases cases_of a with ⟨_,_,pay⟩|⟨⟨j,rfl,g,r,ph⟩,_⟩
  · obtain ⟨v,P,i,_,no⟩ := a
    have l : n < 6*p := by
      by_contra! e
      exact no (Row314OrbitRank.cheap i v ((Row314FirstCut.earlier f i).mono e))
    omega
  have t := Row314RelayCrown.size f g r ph
  have u := floor a
  omega

theorem first (f : Genuine n) (v : Valid d) (no : ¬Orbit d (9*d-1)) :
    128*n ≤ 243*base d+10 := by
  classical
  have ex : ∃ j, ∃ c, Valid c ∧ base c=j ∧ ¬Orbit c (9*c-1) :=
    ⟨base d,d,v,rfl,no⟩
  obtain ⟨c,w,e,m⟩ := Nat.find_spec ex
  have i : Initial base c := by
    refine ⟨w,?_,m⟩
    intro y vy lt
    by_contra bad
    exact Nat.find_min ex (lt.trans_eq e) ⟨y,vy,rfl,bad⟩
  have l : base c ≤ base d := e.trans_le (Nat.find_min' ex ⟨d,v,rfl,no⟩)
  have h := active f i.active
  omega

theorem through (f : Genuine n) (inv : Inv P) (l : 243*k+10 < 128*n) :
    Row314FirstCut.Funds base k P := by
  intro d v le
  suffices g : Orbit d (9*d-1) from g.labels inv
  by_contra no
  have h := first f v no
  omega

theorem link (a : Active old b) : ∃! p, Link old b base p := exists_link a distinct

theorem back (a : Active base p) : ∃! b, Link base p old b :=
  exists_link a original_distinct

theorem left_strict (e : Link old b base p) (ne : b≠p) : old b < old p := by
  refine lt_of_le_of_ne e.first_cost ?_
  intro eq
  obtain ⟨P,i,l,r,no⟩ := e.separated
  have ac : Active old p := ⟨e.second,P,i,fun c pos u lt => l c pos u (lt.trans_eq eq.symm),
    fun paid => no ((e.agreement i l r).mpr paid)⟩
  exact ne (original_distinct e.active ac eq)

theorem right_strict (e : Link old b base p) (ne : b≠p) : base p < base b := by
  refine lt_of_le_of_ne e.flip.first_cost ?_
  intro eq
  obtain ⟨P,i,l,r,no⟩ := e.separated
  have ac : Active base b := ⟨e.first,P,i,fun c pos u lt => r c pos u (lt.trans_eq eq.symm),no⟩
  exact ne (distinct ac e.flip.active eq.symm)

theorem old_limit (a : Active base p) : old p ≤ K*base p := by
  classical
  by_cases h : Discounted p
  · have q : old p=p := Row314CostlyTerminalLift.at_discount h
    rw [q]
    exact (floor a).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  exact (show old p=K*base p from Row314CostlyTerminalLift.at_retained h).le

theorem changed (e : Link old b base p) (ne : b≠p) :
    Discounted b ∧ old b=b ∧ b < old p ∧ base p < base b := by
  classical
  have lt := left_strict e ne
  have low := right_strict e ne
  have h : Discounted b := by
    by_contra denied
    have q : old b=K*base b := Row314CostlyTerminalLift.at_retained denied
    have large := (old_limit e.flip.active).trans (Nat.mul_le_mul_left K low.le)
    exact lt.not_ge (large.trans_eq q.symm)
  have price : old b=b := Row314CostlyTerminalLift.at_discount h
  exact ⟨h,price,price.symm.trans_lt lt,low⟩

theorem fixed (e : Link old b base p) (full : old b=L*b) : p=b := by
  by_contra bad
  have q := (changed e (Ne.symm bad)).2.1
  have lt := Nat.mul_lt_mul_of_pos_right (show 1 < L by decide +kernel) e.first.1
  rw [one_mul,←full,q] at lt
  exact (lt_irrefl _ lt).elim

theorem earlier (e : Link old b base p) (no : b≠p) (s : Shield b) :
    (OwnOne p ∧ Shield p ∧ p<b ∧ old p=L*p ∧ ¬Active old p) ∨
    (Five p ∧ ((Floor LowDonors p ∧ p<2^30*b) ∨
      (¬Floor LowDonors p ∧ Middle p ∧ 2^35*p < b))) := by
  classical
  obtain ⟨_,_,lt,u⟩ := changed e no
  rw [shield (Row314CriticalOriginal.two_original e.active).1 s] at u
  rcases cases_of e.flip.active with ⟨one,held,q⟩|⟨five,_,⟨fl,q⟩|⟨off,m,q⟩⟩
  · have small : p < b := by omega
    have nd : ¬Discounted p := by
      intro hit
      have t : old p=p := Row314CostlyTerminalLift.at_discount hit
      omega
    have full := Row314CriticalOriginal.at_shield one.1 held nd
    refine .inl ⟨one,held,small,full,?_⟩
    intro act
    obtain ⟨x,a,_⟩ := link act
    have ep := fixed a full
    subst x
    exact no (e.flip.unique a.flip original_distinct)
  · exact .inr ⟨five,.inl ⟨fl,by omega⟩⟩
  exact .inr ⟨five,.inr ⟨off,m,by omega⟩⟩

/-- A necessary expense at the actual active companion-five caller.
The comparison must fail on the same predicate that fails at the caller. -/
def Charge (b h d : ℕ) : Prop :=
  terminal h d ∧ OwnOne d ∧ d≤cap*parent h ∧
    base (parent h) ≤ base d ∧ Discounted d ∧ old d=d ∧ old b ≤ d

theorem charged (g : Guard h) (r : Residual h) (ph : h%8=7)
    (i : Inv P) (l : Below old P b) (u : Below base P (parent h))
    (no : ¬Q P (parent h)) : ∃ d, Charge b h d ∧ ¬Q P d := by
  classical
  by_contra absent
  apply no
  apply five i ph
  intro d t own top
  have row := own.1
  by_cases lt : base d < base (parent h)
  · exact u d (by omega) (by omega) lt
  have keep : Discounted d := ⟨own,h,g,r,ph,t,le_of_not_gt lt⟩
  have rate : old d=d := Row314CostlyTerminalLift.at_discount keep
  by_cases low : d<old b
  · exact l d (by omega) (by omega) (by omega)
  exact Classical.byContradiction (fun bad => absent
    ⟨d,⟨t,own,top,le_of_not_gt lt,keep,rate,le_of_not_gt low⟩,bad⟩)

theorem bill (e : Link old b base p) (comp : Five p) :
    ∃ h, p=parent h ∧ Guard h ∧ Residual h ∧ h%8=7 ∧
      ∃ d, Charge b h d ∧ ¬Orbit d (9*d-1) := by
  obtain ⟨h,rfl,g,r,ph⟩ := comp
  obtain ⟨P,i,l,u,no⟩ := e.flip.separated
  obtain ⟨d,c,bad⟩ := charged g r ph i u l no
  exact ⟨h,rfl,g,r,ph,d,c,fun hit => bad (hit.labels i)⟩

/-- Independent minimums for the two orders. No transitivity of Link
is assumed. At a first comparison, Earlier means actual orbit contacts. -/
theorem before (o : Initial old b) (s : Initial base p) (ne : b≠p) :
    Discounted b ∧ old b=b ∧ b < old p ∧ base p < base b := by
  classical
  have l : old b < old p := by
    have le : old b ≤ old p := le_of_not_gt (fun e => s.2.2 (o.2.1 _ s.1 e))
    apply lt_of_le_of_ne le
    intro eq
    have j : Initial old p := ⟨s.1,fun c v h => o.2.1 c v (h.trans_eq eq.symm),s.2.2⟩
    exact ne (o.unique j original_distinct)
  have t : base p < base b := by
    have le : base p ≤ base b := le_of_not_gt (fun e => o.2.2 (s.2.1 _ o.1 e))
    apply lt_of_le_of_ne le
    intro eq
    have j : Initial base b := ⟨o.1,fun c v h => s.2.1 c v (h.trans_eq eq.symm),o.2.2⟩
    exact ne (j.unique s distinct)
  have hit : Discounted b := by
    by_contra denied
    have q : old b=K*base b := Row314CostlyTerminalLift.at_retained denied
    exact l.not_ge (((old_limit s.active).trans (Nat.mul_le_mul_left K t.le)).trans_eq q.symm)
  have price : old b=b := Row314CostlyTerminalLift.at_discount hit
  exact ⟨hit,price,price.symm.trans_lt l,t⟩

theorem joint (o : Initial old b) (s : Initial base p) (full : old b=L*b) : p=b := by
  by_contra bad
  have q := (before o s (Ne.symm bad)).2.1
  have lt := Nat.mul_lt_mul_of_pos_right (show 1 < L by decide +kernel) o.1.1
  rw [one_mul,←full,q] at lt
  exact (lt_irrefl _ lt).elim

theorem faces (o : Initial old b) (s : Initial base (parent h)) (g : Guard h)
    (r : Residual h) (ph : h%8=7) :
    (∃ x, Charge b h x ∧ ¬Orbit x (9*x-1) ∧
      (Orbit (parent h) x ∨ Orbit (parent h) (9*x-1))) ∧
    (∃ y, Charge b h y ∧ ¬Orbit y (9*y-1) ∧
      (Orbit (9*parent h-1) y ∨ Orbit (9*parent h-1) (9*y-1))) := by
  have edge (v : ℕ) (sep : ¬Q (Orbit v) (parent h)) :
      ∃ x, Charge b h x ∧ ¬Orbit x (9*x-1) ∧ (Orbit v x ∨ Orbit v (9*x-1)) := by
    have i := Row314OrbitSource.invariant v
    obtain ⟨d,pay,no⟩ := charged g r ph i (o.2.1.below i) (s.2.1.below i) sep
    refine ⟨d,pay,fun m => no (m.labels i),?_⟩
    by_cases a : Orbit v d
    · exact .inl a
    exact .inr (Classical.byContradiction (fun c => no (iff_of_false a c)))
  exact ⟨edge _ (fun a => s.2.2 (a.mp (Row314OrbitSource.self _))),
    edge _ (fun a => s.2.2 (a.mpr (Row314OrbitSource.self _)).rev)⟩

def Pair (b p : ℕ) : Prop :=
  Initial old b ∧ Initial base p ∧ Row314CommonSparse.Guarded b ∧ Cases p ∧
  ((p=b ∧ OwnOne b ∧ Shield b ∧ base b=2^30*b) ∨
    (Discounted b ∧ old b=b ∧ b < old p ∧ base p < base b))

theorem pair (o : Initial old b) (s : Initial base p) : Pair b p := by
  have casesP := cases_of s.active
  refine ⟨o,s,Row314CommonSparse.guarded o.active,casesP,?_⟩
  by_cases eq : b=p
  · subst p
    rcases casesP with a | ⟨_,ph,_⟩
    · exact .inl ⟨rfl,a⟩
    have one := (Row314CriticalOriginal.two_original o.active).1
    omega
  exact .inr (before o s eq)

theorem separate (l : ¬Orbit b (9*b-1)) (u : ¬Orbit p (9*p-1)) :
    ∃ P, Row314CriticalTransfer.Inv P ∧ ¬Q P b ∧ ¬Q P p := by
  classical
  have lb : ¬Q (Orbit b) b := fun q => l (q.mp (Row314OrbitSource.self b))
  have up : ¬Q (Orbit p) p := fun q => u (q.mp (Row314OrbitSource.self p))
  by_cases x : Q (Orbit b) p
  · by_cases y : Q (Orbit p) b
    · refine ⟨fun z => Orbit b z ↔ Orbit p z,
        fun z => iff_congr (Row314OrbitSource.invariant b z) (Row314OrbitSource.invariant p z),?_,?_⟩
      · change ¬((Orbit b b ↔ Orbit p b) ↔ (Orbit b (9*b-1) ↔ Orbit p (9*b-1)))
        unfold Q at lb y
        tauto
      · change ¬((Orbit b p ↔ Orbit p p) ↔ (Orbit b (9*p-1) ↔ Orbit p (9*p-1)))
        unfold Q at up x
        tauto
    exact ⟨Orbit p,Row314OrbitSource.invariant p,y,up⟩
  exact ⟨Orbit b,Row314OrbitSource.invariant b,lb,x⟩

def Remaining : Prop :=
  ∀ b p, Pair b p →
    ∀ P, Row314CriticalTransfer.Inv P → Below old P b → Below base P p →
      Q P b ∨ Q P p

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining := by
  constructor
  · intro done b p w
    have all := collatz_of_open_steps done.1 done.2
    have pos := w.1.1.1
    have i := Row314OrbitSource.invariant b
    have l := Row314FirstCut.label i (all b pos)
    have u := Row314FirstCut.label i (all (9*b-1) (by omega))
    exact (w.1.2.2 (u.mpr (l.mp (Row314OrbitSource.self b)))).elim
  intro solve
  by_contra bad
  obtain ⟨b,o⟩ := Row314FirstMeet.existence old bad
  obtain ⟨p,s⟩ := Row314FirstMeet.existence base bad
  obtain ⟨P,i,l,r⟩ := separate o.2.2 s.2.2
  exact (solve b p (pair o s) P i (o.2.1.below i) (s.2.1.below i)).elim l r

#print axioms responsible
#print axioms cases_of
#print axioms distinct
#print axioms active
#print axioms first
#print axioms through
#print axioms link
#print axioms back
#print axioms changed
#print axioms fixed
#print axioms earlier
#print axioms charged
#print axioms bill
#print axioms before
#print axioms joint
#print axioms faces
#print axioms separate
#print axioms pair
#print axioms open_steps_iff
end CollatzConjecture.Row314RelayStock

namespace CollatzConjecture.Row314RelayInterval
open Row314RelaySpan (grow step embedded Unused pick_safe bad)
open Row314RelayCrown (size)
open Row314CompFiveData
open Row314CompFiveGraph (book Used)
open Row314EnvelopeFootprintBatch (Node)
open Row314EnvelopePaths (Claim)
open Row314CompFiveLocate
open Row314CompFiveSelector
open Row314GraphModularAvoid (In)
open Row314CriticalTransfer (Active Valid Inv)
open Row314CommonRank (Below parent)
open Row314CriticalOriginal (old L)
open Row314FirstCut (Genuine early)
open Row314OrbitSource (Orbit self invariant)
open Row314UpperCriterion (Moved)
open Row314FirstMeet (Initial)
open Row314FourIntervalCore (clock_label)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)
open ThreeHeightSixGateCertificates (Form value endpoint)
open ThreeLowPairRank (Q)
open private audit from Collatz.Community.Ledger.Row314RelaySpan
open private matches_eq from Collatz.Community.Ledger.Row314EnvelopeFootprintBatch
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG
open private Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
set_option exponentiation.threshold 8192

variable {i u c m r n b d : ℕ} {P : ℕ → Prop}

def Contact (x y : Form) (i j : ℕ) : Prop :=
  2^i ∣ x.slope ∧ 2^j ∣ y.slope ∧ endpoint x i=endpoint y j

instance (x y : Form) (i j : ℕ) : Decidable (Contact x y i j) := by
  unfold Contact
  infer_instance

theorem contact {x y : Form} {i j : ℕ} (inv : Inv P) (m : Contact x y i j) (t : ℕ) :
    P (value x t) ↔ P (value y t) := by
  have a := clock_label inv x i t m.1
  rw [m.2.2] at a
  exact a.trans (clock_label inv y j t m.2.1).symm

def Short (b : ℕ) : Prop := ∃ f t, Row314RelaySpan.Small f ∧ b=value f t

theorem both (used : Used i u c) :
    ∀ {d : Claim}, header i=some d →
      3*value d.form u < 14*c ∧ (value d.form u < c ∨ Unused i ∨ Short c) := by
  induction used with
  | @primitive i u n e found mem bare =>
    intro d hdr
    have valid : n.Valid header i := by simpa using book.valid i n found
    have ident := matches_eq valid.1 hdr
    subst d
    have ok := List.all_eq_true.mp (audit _ _ found) e mem
    simp only [step,bare] at ok
    obtain ⟨a,b⟩ := of_decide_eq_true ok
    refine ⟨grow a u,?_⟩
    rcases b with b|b|b
    · exact .inl (by simpa only [one_mul] using grow b u)
    · exact .inr (.inl b)
    exact .inr (.inr ⟨_,u,b,rfl⟩)
  | @via i u n e k dst j c found mem ref dep member hs _ ih =>
    intro d hdr
    have valid : n.Valid header i := by simpa using book.valid i n found
    have ident := matches_eq valid.1 hdr
    subst d
    have ok := List.all_eq_true.mp (audit _ _ found) e mem
    simp only [step,ref,dep] at ok
    have high := grow (of_decide_eq_true ok) u
    have low := (ih hs).1
    have rel : value (embedded e.gate.form dst.form) u =
        value dst.form (offset dst.form e.gate.form + stride dst.form e.gate.form*u) := by
      simp only [embedded,value,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
    rw [rel] at high
    exact ⟨by omega,.inl (by omega)⟩

theorem selected {z : Row314EnvelopeLocate.Contact}
    (pickZ : pick r=some z)
    (used : Used z.index z.parameter c) :
    2098+2304*r<c ∨ Short c := by
  obtain ⟨y,p,h,e,_⟩ := Row314CompFiveLocate.pick_spec r
  rw [pickZ] at p
  cases Option.some.inj p
  have keep : ¬Unused z.index := by
    intro banned
    exact pick_safe r pickZ (0,1) (by simp [bad,banned]) (by change z.parameter%1=0%1;omega)
  rcases (both used h).2 with l|ban|s
  · exact .inl (e.symm.trans_lt l)
  · exact (keep ban).elim
  exact .inr s

theorem cheaper {h : ℕ} (five : h%8=7)
    (t : Row314CostedPointed.terminal h c) :
    Row314CommonRank.parent h < c ∨ Short c := by
  obtain ⟨z,p,g,_⟩ := t
  rcases selected p g with b|x
  · left
    unfold Row314CommonRank.parent
    omega
  exact .inr x

def Band (b : ℕ) : Prop := ∃ t, b=91090+165888*t

def Bound (n b : ℕ) : Prop :=
  128*n ≤ 243*b+10 ∨ (Band b ∧ 1024*n ≤ 2187*b+250)

theorem Bound.interval (l : Bound n b) : 1024*n ≤ 2187*b+250 := by
  rcases l with h|⟨_,h⟩ <;> omega

theorem Limit (f : Genuine n) (a : Active old b) {x : ℕ}
    (p : 0<x) (v : x%3≠0) (e : ReachesOne (9*b-1) ↔ ReachesOne x) :
    n≤b ∨ n≤x := by
  by_contra! lt
  obtain ⟨⟨pos,u⟩,P,inv,_,bad⟩ := a
  have l := early f pos (by omega) lt.1
  have r := e.mpr (early f p v lt.2)
  exact bad ((Row314FirstCut.label inv l).trans (Row314FirstCut.label inv r).symm)

theorem short (f : Genuine n) (a : Active old b) (s : Short b) : Bound n b := by
  obtain ⟨z,t,h,rfl⟩ := s
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · have eq := contact reachesOne_shortcut_invariant
      (show Contact ⟨22634081,161243136⟩ ⟨2685587,19131876⟩ 11 0 by decide +kernel) t
    change ReachesOne (22634081+161243136*t) ↔ ReachesOne (2685587+19131876*t) at eq
    rw [show 22634081+161243136*t=9*(2514898+17915904*t)-1 by omega] at eq
    change Active old (2514898+17915904*t) at a
    have l := Limit f a (x:=2685587+19131876*t) (by omega) (by omega) eq
    change Bound n (2514898+17915904*t)
    left
    omega
  · have eq := contact reachesOne_shortcut_invariant
      (show Contact ⟨264498785,322486272⟩ ⟨23537551,28697814⟩ 13 0 by decide +kernel) t
    change ReachesOne (264498785+322486272*t) ↔ ReachesOne (23537551+28697814*t) at eq
    rw [show 264498785+322486272*t=9*(29388754+35831808*t)-1 by omega] at eq
    change Active old (29388754+35831808*t) at a
    have l := Limit f a (x:=23537551+28697814*t) (by omega) (by omega) eq
    change Bound n (29388754+35831808*t)
    left
    omega
  · have eq := contact reachesOne_shortcut_invariant
      (show Contact ⟨819809,1492992⟩ ⟨194545,354294⟩ 10 0 by decide +kernel) t
    change ReachesOne (819809+1492992*t) ↔ ReachesOne (194545+354294*t) at eq
    rw [show 819809+1492992*t=9*(91090+165888*t)-1 by omega] at eq
    change Active old (91090+165888*t) at a
    have l := Limit f a (x:=194545+354294*t) (by omega) (by omega) eq
    change Bound n (91090+165888*t)
    right
    exact ⟨⟨t,rfl⟩,by omega⟩
  · have eq := contact reachesOne_shortcut_invariant
      (show Contact ⟨1457441,2654208⟩ ⟨57643,104976⟩ 11 0 by decide +kernel) t
    change ReachesOne (1457441+2654208*t) ↔ ReachesOne (57643+104976*t) at eq
    rw [show 1457441+2654208*t=9*(161938+294912*t)-1 by omega] at eq
    change Active old (161938+294912*t) at a
    have l := Limit f a (x:=57643+104976*t) (by omega) (by omega) eq
    change Bound n (161938+294912*t)
    left
    omega
  · have eq := contact reachesOne_shortcut_invariant
      (show Contact ⟨36273185,169869312⟩ ⟨7651375,35831808⟩ 21 14 by decide +kernel) t
    change ReachesOne (36273185+169869312*t) ↔ ReachesOne (7651375+35831808*t) at eq
    rw [show 36273185+169869312*t=9*(4030354+18874368*t)-1 by omega] at eq
    change Active old (4030354+18874368*t) at a
    have l := Limit f a (x:=7651375+35831808*t) (by omega) (by omega) eq
    change Bound n (4030354+18874368*t)
    left
    omega
  · have eq := contact reachesOne_shortcut_invariant
      (show Contact ⟨163675169,254803968⟩ ⟨34525231,53747712⟩ 20 13 by decide +kernel) t
    change ReachesOne (163675169+254803968*t) ↔ ReachesOne (34525231+53747712*t) at eq
    rw [show 163675169+254803968*t=9*(18186130+28311552*t)-1 by omega] at eq
    change Active old (18186130+28311552*t) at a
    have l := Limit f a (x:=34525231+53747712*t) (by omega) (by omega) eq
    change Bound n (18186130+28311552*t)
    left
    omega

theorem marked (f : Genuine n) (a : Active old b) (priced : old b=b) : Bound n b := by
  have hit : Discounted b := by
    classical
    have one := (Row314CriticalOriginal.two_original a).1
    obtain ⟨k,rfl,_,cb,_⟩ := Row314CriticalOriginal.critical a
    by_contra denied
    have held : Row314TwoFamilyIndependentFootprints.Shield (parent k) := by
      rcases (cb.resolve_right denied).1.1 with ⟨_,s⟩|⟨five,_⟩
      · exact s
      change (82+288*k)%576=82 at one
      omega
    have e := (Row314CriticalOriginal.at_shield one held denied).symm.trans priced
    have lt := Nat.mul_lt_mul_of_pos_right (show 1 < L by decide +kernel) a.1.1
    rw [one_mul,e] at lt
    exact (lt_irrefl _ lt).elim
  obtain ⟨_,h,gd,res,ph,t,_⟩ := hit
  rcases cheaper ph t with l|s
  · have u := size f gd res ph
    exact .inl (by omega)
  exact short f a s

theorem active (f : Genuine n) (a : Active old b) : Bound n (old b) := by
  rcases (Row314CriticalOriginal.two_original a).2 with e|e
  · rw [e]
    exact marked f a e
  left
  have p := (Row314FirstAddress.physical f a).1
  have t := Nat.mul_le_mul_right b (show 6 ≤ L by decide +kernel)
  rw [e]
  omega

/-- If the tighter interval fails, an actual cheapest comparison has a
physical address on the single indicated progression. -/
theorem fork (f : Genuine n) (v : Valid d) (bad : ¬Orbit d (9*d-1)) :
    ∃ c, Initial old c ∧ old c ≤ old d ∧
      (128*n ≤ 243*old c+10 ∨
        (old c=c ∧ Band c ∧ 1024*n ≤ 2187*c+250)) := by
  classical
  have ex : ∃ k, ∃ c, Valid c ∧ old c=k ∧ ¬Orbit c (9*c-1) :=
    ⟨old d,d,v,rfl,bad⟩
  obtain ⟨c,w,e,m⟩ := Nat.find_spec ex
  have i : Initial old c := by
    refine ⟨w,?_,m⟩
    intro y vy lt
    by_contra no
    exact Nat.find_min ex (lt.trans_eq e) ⟨y,vy,rfl,no⟩
  have le : old c ≤ old d := e.trans_le (Nat.find_min' ex ⟨d,v,rfl,bad⟩)
  refine ⟨c,i,le,?_⟩
  rcases (Row314CriticalOriginal.two_original i.active).2 with q|q
  · rcases marked f i.active q with h|h
    · exact .inl (by omega)
    exact .inr ⟨q,h⟩
  have p := (Row314FirstAddress.physical f i.active).1
  have t := Nat.mul_le_mul_right c (show 6 ≤ L by decide +kernel)
  exact .inl (by omega)

theorem first (f : Genuine n) (v : Valid d) (bad : ¬Orbit d (9*d-1)) :
    1024*n ≤ 2187*old d+250 := by
  obtain ⟨c,i,le,_⟩ := fork f v bad
  have h := (active f i.active).interval
  omega

theorem sparse (f : Genuine n) (v : Valid d) (bad : ¬Orbit d (9*d-1)) :
    1729*(1024*n) ≤ 2187*Row314CommonSparse.cost d+1729*250 := by
  have h := first f v bad
  have lt : n<6*d := by
    by_contra! le
    have u := (Row314FirstCut.earlier f (invariant d)).mono le
    exact bad ((Row314OrbitRank.cheap (invariant d) v u).mp (self d))
  have t := Nat.mul_le_mul_right d (show 6 ≤ L by decide +kernel)
  unfold Row314CommonSparse.cost
  split
  · omega
  omega

def PaidThrough (n : ℕ) : Prop :=
  ∀ d, Valid d → (2187*old d+250 < 1024*n ∨
    2187*Row314CommonSparse.cost d+1729*250 < 1729*(1024*n)) → Orbit d (9*d-1)

theorem through (f : Genuine n) : PaidThrough n := by
  intro d v l
  by_contra bad
  exact l.elim (not_lt.mpr (first f v bad)) (not_lt.mpr (sparse f v bad))

theorem funds (t : PaidThrough n) (inv : Inv P) (l : 2187*b+250 < 1024*n) :
    Row314FirstCut.Funds old b P := by
  intro d v le
  exact (t d v (.inl (by omega))).labels inv

def Remaining : Prop :=
  ∀ n b, Row314JointUnit.Source b n → Row314OrbitRank.Agree ReachesOne n →
    Bound n (old b) → PaidThrough n →
    ∀ d, Moved b n d → Below Row314UpperRank.cost ReachesOne d → Q ReachesOne d

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining := by
  rw [Row314RelayCrown.open_steps_iff]
  refine ⟨fun solve n b src agr _ _ => solve n b src agr,?_⟩
  intro solve n b src agr
  have f := Row314FirstCut.genuine_of_prior src.paired agr
  exact solve n b src agr (active f (Row314FirstCut.active src.paired)) (through f)

#print axioms contact
#print axioms both
#print axioms cheaper
#print axioms short
#print axioms marked
#print axioms active
#print axioms fork
#print axioms first
#print axioms sparse
#print axioms through
#print axioms funds
#print axioms open_steps_iff
end CollatzConjecture.Row314RelayInterval

namespace CollatzConjecture.Row314RelayJoint
open Row314CriticalTransfer (Valid Inv Active Reached)
open Row314CriticalOriginal (old)
open Row314RelayStock (Pair base Cases Five Charge)
open Row314FirstMeet (Initial)
open Row314FirstCut (Genuine)
open Row314CommonRank (parent Guard Below)
open Row314OrbitSource (Orbit)
open Row314OwnTwoLift (OwnOne)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor Middle)
open ThreeLowPairRank (Q)
open private Residual from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

set_option maxRecDepth 65000
set_option maxHeartbeats 32000000
set_option exponentiation.threshold 8192

variable {b p c x k j n y : ℕ} {P : ℕ → Prop} {U : ℕ → ℕ}

/-- Only the value at the first comparison is used. The default branch
is irrelevant in the presence of a first failure. -/
noncomputable def start (V : ℕ → ℕ) : ℕ := by
  classical
  exact if h : ∃ b, Initial V b then V h.choose else 0

theorem start_eq (i : Initial U b) : start U=U b := by
  classical
  have h : ∃ c, Initial U c := ⟨b,i⟩
  rw [start,dif_pos h]
  exact (h.choose_spec.lower i.active).antisymm (i.lower h.choose_spec.active)

/-- One natural number order. No comparisons at equal cost may be used. -/
noncomputable def cost (x : ℕ) := min (old x+start base) (base x+start old)

theorem formula (w : Pair b p) (x : ℕ) :
    cost x=min (old x+base p) (base x+old b) := by
  rw [cost,start_eq w.1,start_eq w.2.1]

theorem minima (w : Pair b p) : old b ≤ old p ∧ base p ≤ base b :=
  ⟨le_of_not_gt (fun e => w.2.1.2.2 (w.1.2.1 _ w.2.1.1 e)),
   le_of_not_gt (fun e => w.1.2.2 (w.2.1.2.1 _ w.1.1 e))⟩

theorem tie (w : Pair b p) : cost b=old b+base p ∧ cost p=old b+base p := by
  obtain ⟨l,r⟩ := minima w
  rw [formula w b,formula w p]
  omega

theorem edge (w : Pair b p) : cost x<cost b ↔ old x<old b ∨ base x<base p := by
  rw [(tie w).1,formula w x]
  omega

theorem earlier (w : Pair b p) : Below cost P b ↔ Below old P b ∧ Below base P p := by
  constructor
  · intro l
    exact ⟨fun c a u e => l c a u ((edge w).mpr (.inl e)),
      fun c a u e => l c a u ((edge w).mpr (.inr e))⟩
  rintro ⟨l,r⟩ c a u e
  exact ((edge w).mp e).elim (l c a u) (r c a u)

theorem ordinary (w : Pair b p) : Initial cost b ∧ Initial cost p := by
  have l : Row314FirstMeet.Earlier cost b := by
    intro c v lt
    exact ((edge w).mp lt).elim (w.1.2.1 c v) (w.2.1.2.1 c v)
  have q : cost p=cost b := (tie w).2.trans (tie w).1.symm
  exact ⟨⟨w.1.1,l,w.1.2.2⟩,⟨w.2.1.1,fun c v lt => l c v (lt.trans_eq q),w.2.1.2.2⟩⟩

theorem initial_iff (w : Pair b p) : Initial cost c ↔ c=b ∨ c=p := by
  constructor
  · intro i
    have eq := (i.lower (ordinary w).1.active).antisymm ((ordinary w).1.lower i.active)
    rw [formula w c,(tie w).1] at eq
    rcases le_total (old c+base p) (base c+old b) with l|l
    · rw [min_eq_left l] at eq
      have j : Initial old c :=
        ⟨i.1,fun d v e => w.1.2.1 d v (by omega),i.2.2⟩
      exact .inl (j.unique w.1 Row314CriticalOriginal.original_distinct)
    rw [min_eq_right l] at eq
    have j : Initial base c :=
      ⟨i.1,fun d v e => w.2.1.2.1 d v (by omega),i.2.2⟩
    exact .inr (j.unique w.2.1 Row314RelayStock.distinct)
  rintro (rfl|rfl)
  · exact (ordinary w).1
  exact (ordinary w).2

/-- Measured in actual prices. A payment of b with stock budget k
forces p to cost at most k. The converse estimate swaps the orders. -/
theorem bound_left (w : Pair b p) (h : Reached old b base k) : base p ≤ k := by
  by_contra! l
  have i := Row314OrbitSource.invariant b
  have q := h _ i (w.1.2.1.below i)
    (fun c a u s => w.2.1.2.1.below i c a u (s.trans_lt l))
  exact w.1.2.2 (q.mp (Row314OrbitSource.self _))

theorem bound_right (w : Pair b p) (h : Reached base p old k) : old b ≤ k := by
  by_contra! l
  have i := Row314OrbitSource.invariant p
  have q := h _ i (w.2.1.2.1.below i)
    (fun c a u s => w.1.2.1.below i c a u (s.trans_lt l))
  exact w.2.1.2.2 (q.mp (Row314OrbitSource.self _))

theorem threshold (w : Pair b p) (left : Reached old b base k)
    (right : Reached base p old j) (cut : k < base p ∨ j < old b) : False :=
  cut.elim (not_lt.mpr (bound_left w left)) (not_lt.mpr (bound_right w right))

theorem arm (w : Pair b p) (i : Inv P) (l : Below cost P b)
    (no : ¬Q P p) (cp : Five p) :
    ∃ h d, p=parent h ∧ Guard h ∧ Residual h ∧ h%8=7 ∧
      Charge b h d ∧ ¬Q P d := by
  obtain ⟨h,rfl,g,s,ph⟩ := cp
  obtain ⟨a,u⟩ := (earlier w).mp l
  obtain ⟨d,z,nq⟩ := Row314RelayStock.charged g s ph i a u no
  exact ⟨h,d,rfl,g,s,ph,z,nq⟩

def Window (n : ℕ) : Prop :=
  ∀ x, Valid x → (2187*old x+250<1024*n ∨ 243*base x+10<128*n ∨
    2187*Row314CommonSparse.cost x+1729*250 < 1729*(1024*n)) → Orbit x (9*x-1)

theorem window (f : Genuine n) : Window n := by
  rintro x v (a|a|a)
  · exact Row314RelayInterval.through f x v (.inl a)
  · by_contra no
    exact a.not_ge (Row314RelayStock.first f v no)
  exact Row314RelayInterval.through f x v (.inr a)

theorem cut (w : Pair b p) (f : Genuine n) :
    Row314RelayInterval.Bound n (old b) ∧ 128*n ≤ 243*base p+10 :=
  ⟨Row314RelayInterval.active f w.1.active,Row314RelayStock.active f w.2.1.active⟩

/-- The choice of which endpoint to prove may depend on P. -/
def Remaining : Prop :=
  ∀ b p, Pair b p → ∀ P, Row314CriticalTransfer.Inv P → Below cost P b →
    Q P b ∨ Q P p

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining := by
  rw [Row314RelayStock.open_steps_iff]
  constructor
  · intro all b p w P i h
    exact all b p w P i ((earlier w).mp h).1 ((earlier w).mp h).2
  intro all b p w P i l r
  exact all b p w P i ((earlier w).mpr ⟨l,r⟩)

#print axioms start_eq
#print axioms formula
#print axioms tie
#print axioms edge
#print axioms earlier
#print axioms ordinary
#print axioms initial_iff
#print axioms bound_left
#print axioms bound_right
#print axioms threshold
#print axioms arm
#print axioms window
#print axioms cut
#print axioms open_steps_iff
end CollatzConjecture.Row314RelayJoint
