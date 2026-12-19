import Collatz.Ledger.PowerCycleLifts
import Collatz.Ledger.PowerCycleReduction

/-!
# Variable-clock descent inside the cycle comparison

A smaller near comparison identifies the two phases of the positive
cycle at its index. This also identifies all smaller indices with
the same part coprime to six. In particular a positive centre needs
no extra binary precision beyond the two actual arrival times.
-/
namespace CollatzConjecture.PowerNearWindow
open Function
open PowerCycleLine (Near)
open PowerCycleBudget (toEven toOdd)
open PowerCycleLifts (Ready stable)
open Row314CriticalTransfer (Inv)
open Row314PositiveFloor (line)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxHeartbeats 92000000
set_option maxRecDepth 95000
set_option exponentiation.threshold 8192

def Low (P : ℕ → Prop) (N : ℕ) := ∀ u, 0<u → u<N → Near P u
def F (P : ℕ → Prop) (u : ℕ) := P (1+729*u)

variable {P : ℕ → Prop} {N n x y u a b i j c k w : ℕ}

theorem twice (inv : Inv P) (low : Low P N) (pos : 0<u) (lt : 2*u<N) :
    F P (2*u) ↔ F P u := by
  have p:=low _ (by omega) lt
  have h:=toOdd inv (729*u)
  rw [Nat.mul_left_comm 2] at h
  exact p.trans h

theorem triple (inv : Inv P) (low : Low P N) (pos : 0<u) (lt : 3*u<N) :
    F P (3*u) ↔ F P u := by
  have p:=low _ (by omega) lt
  have q:=toEven inv (729*u)
  rw [Nat.mul_left_comm 2,Nat.mul_left_comm 3] at q
  exact p.trans (q.symm.trans (twice inv low pos (by omega)))

theorem powers (inv : Inv P) (low : Low P N) (pos : 0<w)
    (lt : 2^a*(3^b*w)<N) : F P (2^a*(3^b*w)) ↔ F P w := by
  induction a with
  | succ a ih =>
    rw [pow_succ',Nat.mul_assoc] at lt ⊢
    exact (twice inv low (by positivity) lt).trans (ih (by omega))
  | zero =>
    rw [pow_zero,one_mul] at lt ⊢
    induction b with
    | zero => simp
    | succ b ih =>
      rw [pow_succ',Nat.mul_assoc] at lt ⊢
      exact (triple inv low (by positivity) lt).trans (ih (by omega))

def Hit (N w x : ℕ) :=
  ∃ i a b z : ℕ, (z=1 ∨ z=2) ∧ shortcutStep^[i] x=z+729*(2^a*(3^b*w)) ∧ 2^a*(3^b*w)<N

def Join (N x y : ℕ) := ∃ w, 0<w ∧ Hit N w x ∧ Hit N w y

theorem to_unit (inv : Inv P) (low : Low P N) (pos : 0<w) (hit : Hit N w x) :
    P x ↔ F P w := by
  obtain ⟨d,r,s,z,p,e,lt⟩:=hit
  have path:=line inv d x
  rw [e] at path
  have base:=powers inv low pos lt
  rcases p with rfl|rfl
  · exact path.trans base
  exact path.trans ((low _ (by positivity) lt).symm.trans base)

theorem agree (inv : Inv P) (low : Low P N) (h : Join N x y) : P x ↔ P y := by
  obtain ⟨v,p,l,r⟩:=h
  exact (to_unit inv low p l).trans (to_unit inv low p r).symm

theorem slope (big : 2<c) (done : Ready c k) : shortcutSlope k c<2^k := by
  have l:=shortcutSlope_mul_le_shortcutIterate k c
  have le : shortcutStep^[k] c≤2 := by unfold Ready at done;omega
  have tight:=l.trans (Nat.mul_le_mul_left _ le)
  have p:3*shortcutSlope k c ≤ 2^k*2 := by
    rw [Nat.mul_comm 3]
    exact (Nat.mul_le_mul_left _ big).trans tight
  have positive:=Nat.two_pow_pos k
  omega

theorem anchor (done : Ready c k) (room : shortcutSlope k c*w<N) :
    Hit N w (c+2^k*(729*w)) := by
  refine ⟨k,0,shortcutOddCount k c,_,done,?_,?_⟩
  · rw [shortcutIterate_add_pow,shortcutSlope_eq_three_pow,pow_zero,one_mul,
      Nat.mul_left_comm (3^_)]
  rwa [pow_zero,one_mul,←shortcutSlope_eq_three_pow]

theorem center (cp : 0<c) (wp : 0<w) (e : n=c+2^k*w)
    (l : Ready (1+729*c) k) (r : Ready (2+729*c) k) : Join n (1+729*n) (2+729*n) := by
  have hit (a : ℕ) (p : 0<a) (done : Ready (a+729*c) k) : Hit n w (a+729*n) := by
    have bound:=Nat.mul_lt_mul_of_pos_right (slope (by omega) done) wp
    have fit : shortcutSlope k (a+729*c)*w<n := by omega
    have eq : a+729*n=a+729*c+2^k*(729*w) := by rw [e];ring
    rw [eq]
    exact anchor done fit
  exact ⟨w,wp,hit 1 (by decide) l,hit 2 (by decide) r⟩

theorem at_clocks (inv : Inv P) (low : Low P n) (cp : 0<c) (wp : 0<w)
    (e : n=c+2^(max i j)*w) (l : Ready (1+729*c) i) (r : Ready (2+729*c) j) : Near P n :=
  agree inv low (center cp wp e (stable l (le_max_left ..)) (stable r (le_max_right ..)))

def Remaining (P : ℕ → Prop) :=
  ∀ n, 0<n → n%4≠0 → ¬Join n (1+729*n) (2+729*n) → Low P n → Near P n

theorem all (inv : Inv P) (rest : Remaining P) : ∀ n, 0<n → Near P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p
    have low : Low P n := fun m mp lt => ih m lt mp
    by_cases div : n%4=0
    · obtain ⟨t,h⟩ : ∃ t,n=4*t := ⟨n/4,by omega⟩
      rw [h,PowerCycleLine.descent inv]
      exact low _ (by omega) (by omega)
    by_cases hit : Join n (1+729*n) (2+729*n)
    · exact agree inv low hit
    exact rest _ p div hit low

theorem open_steps_iff :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne := by
  constructor
  · intro ok n _ _ _ _
    have c:=collatz_of_open_steps ok.1 ok.2
    exact iff_of_true (c _ (by omega)) (c _ (by omega))
  intro sol
  exact PowerCycleReduction.line_iff.mpr (fun n p _ => all invariant sol n p)

#print axioms twice
#print axioms triple
#print axioms powers
#print axioms to_unit
#print axioms agree
#print axioms slope
#print axioms anchor
#print axioms center
#print axioms at_clocks
#print axioms all
#print axioms open_steps_iff
end CollatzConjecture.PowerNearWindow
