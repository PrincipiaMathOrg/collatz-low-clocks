import Collatz.Community.Ledger.Row314RelayRise
import Collatz.Community.Ledger.Row314RelayRay
import Collatz.Community.Ledger.Row314RelayBounded

/-!
Boundedly many physical buyers in every dyadic interval. The derivation
retains the actual prior budget at the chosen support. No distribution
or density assumption on the unchosen inputs is needed.
-/
namespace CollatzConjecture.Row314RelayOctave
open Row314CriticalTransfer (Inv Active Valid)
open Row314RelayLimit (Need Cover Remaining Prior)
open Row314RelayTicket (Clean)
open Row314RelayAway (Single)
open Row314RelayRay (Route Ask)
open Row314RelayBounded (Serves Pack Holds D Adj)
open ThreeLowPairRank (Q)

set_option maxHeartbeats 12000000
set_option maxRecDepth 36000

variable {R S T P : ℕ → Prop} {k n x d u : ℕ} {L : ℕ → List ℕ}

def Counted (S : ℕ → Prop) : Prop :=
  ∃ k : ℕ, ∀ n : ℕ, ∃ xs : List ℕ, xs.length≤ k ∧ ∀ d, S d → n≤ d → d<2*n → d∈xs

def Keep (R : ℕ → Prop) (L : ℕ → List ℕ) (d : ℕ) :=
  ∃ x, Ask R x ∧ d∈L x

theorem range (r : Route R) (m j : ℕ) :
    ∃ xs : List ℕ, xs.length≤ j*8 ∧
      ∀ x, Ask R x → m≤ x → x< m+j*m → x∈xs := by
  induction j with
  | zero => exact ⟨[],by simp,fun x _ l v => by omega⟩
  | succ j ih =>
    obtain ⟨xs,b,s⟩:=ih
    obtain ⟨ys,c,t⟩:=Row314RelayRay.eight r (m+j*m)
    refine ⟨xs++ys,?_,?_⟩
    · rw [List.length_append,Nat.succ_mul]
      exact Nat.add_le_add b c
    intro x a l w
    rw [Nat.succ_mul] at w
    apply List.mem_append.mpr
    by_cases h : x< m+j*m
    · exact .inl (s x a l h)
    exact .inr (t x a (by omega) (by omega))

theorem width (L : ℕ → List ℕ) (b : ∀ x, (L x).length≤ k) (xs : List ℕ) :
    (xs.flatMap L).length≤ xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm _ k]
    exact Nat.add_le_add (b x) ih

theorem scale (p : 0< k) (a : 0< x) (s : x+1≤ k*d) (u : d≤ k*(x+1))
    (l : n≤ d) (h : d<2*n) :
    let m:=max 1 (n/(2*k))
    m≤ x ∧ x< m+(8*k*k)*m := by
  let m:=max 1 (n/(2*k))
  have e : 0< m := by dsimp [m];omega
  have q : 0<2*k := by omega
  have lo : n ≤ x*(2*k) := by
    calc
      _ ≤ k*(x+1) := l.trans u
      _ ≤ k*(2*x) := Nat.mul_le_mul_left k (by omega)
      _ = _ := by ring
  have hi : n < (m+1)*(2*k) :=
    (Nat.div_lt_iff_lt_mul q).mp (by dsimp [m];omega)
  have c : n/(2*k)< x+1 := (Nat.div_lt_iff_lt_mul q).mpr
    (by rw [Nat.add_mul,one_mul];omega)
  refine ⟨max_le a (by omega),?_⟩
  have v : n ≤ 4*k*m := by
    apply hi.le.trans
    nlinarith [Nat.mul_le_mul_left k (show 1≤ m from e)]
  have y : x < k*(2*n) := lt_of_le_of_lt (by omega : x≤ k*d)
    (Nat.mul_lt_mul_of_pos_left h p)
  apply y.trans_le
  calc
    _ ≤ k*(2*(4*k*m)) := Nat.mul_le_mul_left k (Nat.mul_le_mul_left 2 v)
    _ = 8*k*k*m := by ring
    _ ≤ m+8*k*k*m := Nat.le_add_left _ _

theorem count (r : Route R) (p : 0< k) (w : ∀ x, Pack S x k (L x)) :
    Counted (Keep R L) := by
  refine ⟨8*k*k*8*k,fun n => ?_⟩
  obtain ⟨xs,c,a⟩:=range r (max 1 (n/(2*k))) (8*k*k)
  refine ⟨xs.flatMap L,?_,?_⟩
  · exact (width L (fun x => (w x).1) xs).trans (Nat.mul_le_mul_right _ c)
  rintro d ⟨x,g,h⟩ l v
  have q : 0< x := by
    obtain ⟨u,_,m,b⟩:=g
    have f:=Row314RelayRay.span b
    omega
  obtain ⟨_,b,y⟩:=(w x).2 d h
  have s:=scale p q b y l v
  exact List.mem_flatMap.mpr ⟨x,a x g s.1 s.2,h⟩

theorem keep_sub (w : ∀ x, Pack S x k (L x)) (a : Keep R L d) : S d := by
  obtain ⟨x,_,h⟩:=a
  exact ((w x).2 d h).1

theorem cover (r : Route R) (s : ∀ d, S d → Clean d)
    (w : ∀ x, Pack S x k (L x))
    (p : ∀ x (P : ℕ → Prop), Inv P → Holds (L x) P → Adj x P) : Cover (Keep R L) where
  sound d h := s d (keep_sub w h)
  total := by
    intro b v P i pay
    have a : ∀ x, Ask R x → Row314RelayRay.Adj P x :=
      fun x e => p x P i (fun d m => pay _ ⟨_,e,m⟩)
    have t:=Row314RelayRay.constant r i a
    exact (t b v.1).trans (t (9*b-1) (by have := v.1;omega)).symm

theorem route : ∃ R, Route R := Row314RelayRay.route
  (fun {_ _} p q => Row314RelayRise.trail p q)

theorem construct (s : ∀ d, S d → Clean d) (a : D S ⟨1,9⟩ ⟨8,81⟩) :
    ∃ T, (∀ d, T d → S d) ∧ Counted T ∧ Cover T := by
  classical
  obtain ⟨R,r⟩:=route
  obtain ⟨k,b⟩:=Row314RelayBounded.adj a
  choose L w h using b
  refine ⟨Keep R L,fun _ g => keep_sub w g,?_,cover r s w h⟩
  exact count r (Nat.succ_pos k) (fun x => (w x).up (Nat.le_succ _))

theorem single : ∃ T, (∀ d, T d → Single d) ∧ Counted T ∧ Cover T :=
  construct (fun _ h => Row314RelayAway.narrow h) Row314RelayBounded.first

noncomputable def support : ℕ → Prop := single.choose

theorem subset (h : support d) : Single d := single.choose_spec.1 d h

theorem counted : Counted support := single.choose_spec.2.1

theorem sufficient : Cover support := single.choose_spec.2.2

noncomputable abbrev rank := Row314RelayLimit.rank support

theorem paid (i : Inv P) (v : Valid d) (off : ¬support d)
    (h : Row314CommonRank.Below rank P d) : Q P d :=
  Row314RelayLimit.paid sufficient i v off h

theorem active (a : Active rank d) : Need support d :=
  Row314RelayLimit.necessary sufficient a

theorem budget (i : Inv P) (h : support d) :
    Row314CommonRank.Below rank P d ↔ Prior support P d :=
  Row314RelayLimit.budget sufficient i h

theorem open_steps_iff :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining support ReachesOne :=
  Row314RelayLimit.open_steps_iff sufficient

theorem adj_iff : ∃ A : ℕ → Prop, (∀ n : ℕ, ∃ xs : List ℕ, xs.length≤8 ∧
    ∀ x, A x → n≤ x → x<2*n → x∈xs) ∧
    ((NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∀ x, A x → (ReachesOne (3*x+1) ↔ ReachesOne (3*x+2))) := by
  obtain ⟨R,r⟩:=route
  exact ⟨Ask R,Row314RelayRay.eight r,Row314RelayRay.open_steps_iff r⟩

#print axioms range
#print axioms width
#print axioms scale
#print axioms count
#print axioms keep_sub
#print axioms cover
#print axioms route
#print axioms construct
#print axioms single
#print axioms subset
#print axioms counted
#print axioms sufficient
#print axioms paid
#print axioms active
#print axioms budget
#print axioms open_steps_iff
#print axioms adj_iff
end CollatzConjecture.Row314RelayOctave
