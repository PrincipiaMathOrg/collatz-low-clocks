import Collatz.Community.Ledger.Row314RelayOctave
import Collatz.Community.Ledger.Row314UnitCore

/-!
Every tail of one sparsely supported path suffices. Enter the path
through a new visit to the label of 1 at an arbitrarily high index.
Then follow the path to a higher visit to the desired label.
-/
namespace CollatzConjecture.Row314RelayRestart
open Row314CriticalTransfer (Inv Valid Active)
open Row314RelayPositive (unit_pow double_pow)
open Row314RelayRay (Route Hit Ask calls Both Adj f g)
open Row314RelayOctave (Counted Keep)
open Row314RelayBounded (Pack Holds Serves)
open Row314RelayLimit (Cover Need Remaining)
open Row314RelayTicket (Clean)
open ThreeLowPairRank (Q)
set_option maxRecDepth 25000
set_option maxHeartbeats 7200000

variable {R S P : ℕ → Prop} {n k x u t b : ℕ} {L : ℕ → List ℕ}

def Tail (S : ℕ → Prop) (n d : ℕ) := S d ∧ n≤ d
def Fresh (S : ℕ → Prop) := ∀ n, Cover (Tail S n)

theorem visit (r : Route R) (a : x%3≠0) (n : ℕ) :
    ∃ t, R t ∧ n≤ t ∧ Hit x t := by
  let k:=Nat.log 2 (3*n+2)+1
  obtain ⟨t,h,j,d⟩:=r.reaches _ (unit_pow a k)
  have l : 3*n+2 < 2^j*(2^k*x) :=
    (Nat.lt_pow_succ_log_self (by decide : 1<2) _).trans_le
      ((Nat.le_mul_of_pos_right (2^k) (show 0< x by omega)).trans
        (Nat.le_mul_of_pos_left _ (by positivity)))
  refine ⟨t,h,by rcases d with d|d <;> omega,j+k,?_⟩
  rw [pow_add,Nat.mul_assoc]
  exact d

theorem self_call (u : ℕ) : u∈calls u := by
  unfold calls Row314RelayRay.digit
  split_ifs <;> simp only [List.mem_cons,List.not_mem_nil,or_false] <;> omega

theorem reach (i : Inv P) (a : Both P t) (w : Hit x t) : P x ↔ P 1 := by
  obtain ⟨j,d⟩:=w
  apply (double_pow i j x).symm.trans
  rcases d with d|d
  · rw [d];exact a.1
  rw [d];exact a.2

theorem start (i : Inv P) (w : Hit 1 t) (g : Adj P t) : Both P t := by
  obtain ⟨j,d⟩:=w
  have h:=double_pow i j 1
  rcases d with d|d
  · rw [d] at h
    exact Row314RelayRay.from_f g h
  rw [d] at h
  exact Row314RelayRay.from_g g h

theorem proceed (r : Route R) (i : Inv P) (a : R t) (l : 2*n+2≤ t)
    (s : Both P t) (f : ∀ y, Ask R y → n≤ y → Adj P y)
    (h : R u) (z : t≤ u) : Both P u := by
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    by_cases e : t=u
    · rwa [←e]
    have q:=r.gap a h (by omega)
    have p : 1< u := by omega
    apply Row314RelayRay.carry i (ih (u/3) (by omega) (r.parent h p) (by omega)) rfl
    intro y j
    have b:=Row314RelayRay.span j
    exact f y ⟨u,h,p,j⟩ (by omega)

theorem full (r : Route R) (i : Inv P) (f : ∀ y, Ask R y → n≤ y → Adj P y)
    (x : ℕ) (p : 0< x) : P x ↔ P 1 := by
  obtain ⟨t,a,l,v⟩:=visit r (show (1:ℕ)%3≠0 by decide) (2*n+2)
  have s:=start i v (f _ ⟨_,a,by omega,self_call t⟩ (by omega))
  obtain ⟨y,_,b,_,h⟩:=Row314UnitCore.lift_to_unit i p
  obtain ⟨u,m,g,w⟩:=visit r b t
  exact h.trans (reach i (proceed r i a l s f m g) w)

theorem fresh (r : Route R) (s : ∀ d, S d → Clean d) (p : 0< k)
    (w : ∀ x, Pack S x k (L x))
    (h : ∀ x (P : ℕ → Prop), Inv P → Holds (L x) P → Row314RelayBounded.Adj x P) :
    Fresh (Keep R L) := by
  intro n
  constructor
  · intro d a
    exact s d (Row314RelayOctave.keep_sub w a.1)
  intro d v P i pay
  have a : ∀ x, Ask R x → k*n≤ x → Adj P x := by
    intro x e q
    apply h x P i
    intro d m
    have z:=(w x).2 d m
    exact pay d ⟨⟨_,e,m⟩,Nat.le_of_mul_le_mul_left (q.trans ((Nat.le_succ _).trans z.2.1)) p⟩
  exact (full r i a d v.1).trans (full r i a (9*d-1) (by have:=v.1;omega)).symm

theorem construct (s : ∀ d, S d → Clean d) (a : Serves S Row314RelayBounded.Adj) :
    ∃ T, (∀ d, T d → S d) ∧ Counted T ∧ Fresh T := by
  classical
  obtain ⟨R,r⟩:=Row314RelayOctave.route
  obtain ⟨k,b⟩:=a
  choose L w h using b
  have v (x : ℕ) := (w x).up (Nat.le_succ k)
  exact ⟨Keep R L,fun _ g => Row314RelayOctave.keep_sub w g,
    Row314RelayOctave.count r (Nat.succ_pos k) v, fresh r s (Nat.succ_pos k) v h⟩

theorem paid (f : Fresh S) (i : Inv P) (v : Valid b) (a : ¬Tail S n b)
    (w : Row314CommonRank.Below (Row314RelayLimit.rank (Tail S n)) P b) : Q P b :=
  Row314RelayLimit.paid (f n) i v a w

theorem open_steps_iff (f : Fresh S) (n : ℕ) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining (Tail S n) ReachesOne :=
  Row314RelayLimit.open_steps_iff (f n)

#print axioms visit
#print axioms self_call
#print axioms reach
#print axioms start
#print axioms proceed
#print axioms full
#print axioms fresh
#print axioms construct
#print axioms paid
#print axioms open_steps_iff
end CollatzConjecture.Row314RelayRestart
