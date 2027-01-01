import Collatz.Ledger.PowerMidpointRecord
import Collatz.Ledger.PowerSixPath

/-!
# A bidirectional harmonic test and a common minimum for all checked plans

Each tree need only use one direction of one specified progression.
The two harmonic criteria follow by using the invariant label and its
complement separately. The actual-caller conclusion rechecks the
integer price and keeps only comparisons ending at or above the
minimum. The value 1 is the base.
-/
namespace CollatzConjecture.PowerSixTree
open PowerSixPath PowerWindowFilter Filter
open PowerPairTransfer (Inv)
open PowerBoundaryQuartet (halves)
open PowerBoundaryReciprocal (reciprocal)
open PowerBoundarySummable (label fails stable)
open PowerMidpointWindow (Miss full unit_line)
open ThreeHeightSixGateCertificates (Form value)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxHeartbeats 62000000
set_option maxRecDepth 75000
set_option exponentiation.threshold 8192

inductive Tree where
  | endAt (a z : ℕ) (l : List Call)
  | two (x y : Tree)
  | three (x y z : Tree)

def sub (f : Form) (d r : ℕ) : Form := ⟨value f r,f.slope*d⟩
abbrev root : Form := ⟨3,2⟩

def check (p : Plan) : Tree → Form → Bool
  | .endAt a z l, f => leaf p f a z l
  | .two x y, f => check p x (sub f 2 0) && check p y (sub f 2 1)
  | .three x y z, f => check p x (sub f 3 0) && check p y (sub f 3 1) &&
      check p z (sub f 3 2)

def Works (p : Plan) := ∃ t, check p t root=true
def Loss (p : Plan) (P : ℕ → Prop) (v : ℕ) := Index p v ∧ ¬Step P v
def Band (p : Plan) (m v : ℕ) :=
  Index p v ∧ 2*v+1 ≤ p.price*m ∧ m ≤ 12*v+7

variable {p : Plan} {P : ℕ → Prop} {f : Form} {t : Tree} {m : ℕ}

theorem val (f : Form) (d r n : ℕ) :
    value (sub f d r) n = value f (d*n+r) := by
  unfold sub value
  dsimp
  ring

theorem split2 {R : ℕ → Prop}
    (x : ∀ n, R (value (sub f 2 0) n)) (y : ∀ n, R (value (sub f 2 1) n)) :
    ∀ n, R (value f n) := by
  intro n
  have h:=Nat.div_add_mod n 2
  obtain u|u : n%2=0 ∨ n%2=1 := by omega
  · simpa only [val,show 2*(n/2)+0=n by omega] using x (n/2)
  simpa only [val,show 2*(n/2)+1=n by omega] using y (n/2)

theorem split3 {R : ℕ → Prop}
    (x : ∀ n, R (value (sub f 3 0) n)) (y : ∀ n, R (value (sub f 3 1) n))
    (z : ∀ n, R (value (sub f 3 2) n)) : ∀ n, R (value f n) := by
  intro n
  have h:=Nat.div_add_mod n 3
  rcases (show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega) with u|u|u
  · simpa only [val,show 3*(n/3)+0=n by omega] using x (n/3)
  · simpa only [val,show 3*(n/3)+1=n by omega] using y (n/3)
  simpa only [val,show 3*(n/3)+2=n by omega] using z (n/3)

theorem run (inv : Inv P) (ok : check p t f=true) :
    ∀ n, Local p P (value f n) → Target p P (value f n) := by
  induction t generalizing f with
  | endAt a z l => exact leaf_pay inv ok
  | two x y ih jh =>
    obtain ⟨u,v⟩:=Bool.and_eq_true_iff.mp ok
    exact split2 (R:=fun x => Local p P x → Target p P x) (ih u) (jh v)
  | three x y z ih jh kh =>
    obtain ⟨a,c⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨u,v⟩:=Bool.and_eq_true_iff.mp a
    exact split3 (R:=fun x => Local p P x → Target p P x) (ih u) (jh v) (kh c)

theorem often (inv : Inv P) (ok : check p t f=true)
    (s : ∀ᶠ v in usual, Index p v → Step P v) :
    ∀ᶠ n in usual, Target p P (value f n) := by
  induction t generalizing f with
  | endAt a z l => exact leaf_often inv ok s
  | two x y ih jh =>
    obtain ⟨u,v⟩:=Bool.and_eq_true_iff.mp ok
    apply residues (d:=2) (by decide)
    intro r hr
    obtain rfl|rfl : r=0 ∨ r=1 := by omega
    · simpa only [val] using ih u
    simpa only [val] using jh v
  | three x y z ih jh kh =>
    obtain ⟨a,c⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨u,v⟩:=Bool.and_eq_true_iff.mp a
    apply residues (d:=3) (by decide)
    intro r hr
    rcases (show r=0 ∨ r=1 ∨ r=2 by omega) with rfl|rfl|rfl
    · simpa only [val] using ih u
    · simpa only [val] using jh v
    simpa only [val] using kh c

theorem window (w : Works p) (inv : Inv P) (s : Tiny (Loss p P)) :
    Tiny (Miss P p.range) := by
  obtain ⟨t,a⟩:=w
  have h : ∀ᶠ v in usual, Index p v → Step P v :=
    (outside s).mono (fun _ g i => by by_contra d;exact g ⟨i,d⟩)
  apply remove_bad
  filter_upwards [back (often inv a h) 1] with n j
  rintro ⟨c,v,g⟩
  rw [show value root (n-1) = 2*n+1 by change 3+2*(n-1)=_;omega] at j
  obtain ⟨y,⟨_,_,lo,hi⟩,u⟩:=j
  exact g (u (v y (by omega) (by omega)))

theorem scaled (w : Works p) (r : Bool) (s : Tiny (Loss p (label r))) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  apply (PowerBoundarySummable.scaled_iff r).mpr
  change Tiny (fails r)
  apply remove_bad
  have h:=stable r
  filter_upwards [unit_line h (full h (window w h s))] with n g
  rintro ⟨_,x⟩
  obtain ⟨a,b⟩:=not_imp.mp x
  apply b
  rw [show 2+729*n=1+729*n+1 by omega]
  exact PowerWindowCenter.next_value (by omega) (g a)

theorem open_steps_iff (w : Works p) (r : Bool) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      Summable (reciprocal (Loss p (label r))) := by
  constructor
  · intro h
    have empty (i : ℕ) : ¬Loss p (label r) i := by
      rintro ⟨_,a⟩
      apply a
      intro b
      cases r
      · exact collatz_of_open_steps h.1 h.2 _ (by omega)
      exact False.elim (b (collatz_of_open_steps h.1 h.2 _ (by omega)))
    have z : reciprocal (Loss p (label r)) = 0 := by
      funext i
      simp [reciprocal,PowerBoundaryQuartet.mark,empty]
    rw [z]
    exact summable_zero
  exact fun s => scaled w r (PowerBoundaryReciprocal.small s)

theorem pay (w : Works p) (inv : Inv P) (high : 1 < m)
    (earlier : ∀ n, 0<n → n < m → P n)
    (at_price : ∀ v, Band p m v → Step P v) : P m := by
  by_cases e : m=2*(m/2)
  · rw [e]
    exact (halves inv _).mpr (earlier _ (by omega) (by omega))
  obtain ⟨t,h⟩:=w
  have h':=run inv h (m/2-1)
  rw [show value root (m/2-1)=m by change 3+2*(m/2-1)=_;omega] at h'
  have c : Local p P m := by
    intro v a b
    by_cases d : m ≤ 12*v+7
    · exact at_price _ ⟨a,b,d⟩
    exact fun _ => earlier _ (by omega) (by omega)
  obtain ⟨y,v,q⟩:=h' c
  exact q (earlier _ v.1 (v.2.1 high))

theorem forced (bad : ¬(NoNontrivialCycle ∧ NoDivergentOrbit)) :
    ∃ m, 1 < m ∧ ¬ReachesOne m ∧ (∀ n, 0<n → n < m → ReachesOne n) ∧
      ∀ p, Works p → ∃ v, Band p m v ∧ ¬Step ReachesOne v := by
  obtain ⟨_,i,_,u,v⟩:=PowerMidpointRecord.forced bad
  have e : ∀ n, 0<n → n<2*i+1 → ReachesOne n := by
    intro n p q
    exact v n p q
  have g : 1 < 2*i+1 := by
    by_contra! c
    rw [show 2*i+1=1 by omega] at u
    exact u ⟨0,rfl⟩
  refine ⟨2*i+1,g,u,e,?_⟩
  intro p w
  by_contra t
  apply u
  apply pay w invariant g e
  intro j v
  by_contra d
  exact t ⟨j,v,d⟩

#print axioms val
#print axioms split2
#print axioms split3
#print axioms run
#print axioms often
#print axioms window
#print axioms scaled
#print axioms open_steps_iff
#print axioms pay
#print axioms forced
end CollatzConjecture.PowerSixTree
