import Collatz.Community.Ledger.Row314RelayBounded
import Collatz.Community.Ledger.Row314RelayAlign
import Collatz.Community.Ledger.Row314RelayCenters

/-!
Uniform prices for the level-11 jump. Every query here is on the
surviving 20 progression with its parameter not divisible by four.
-/
namespace CollatzConjecture.Row314RelayQuantified
open Row314CriticalTransfer (Inv)
open Row314RelayLattice (F E AtE right exchange four_e to_two)
open Row314RelayPositive (B pair_pow double_pow)
open Row314RelayCenters (Ask Triple down period)
open Row314RelayBounded (Pack Holds Serves)
open Row314RelayAlign (Plus Minus bounded plus minus)
open ThreeLowPairRank (Q)

set_option maxRecDepth 52000
set_option maxHeartbeats 22000000
variable {P : ℕ → Prop} {u t x n k j r : ℕ}

def Link (x : ℕ) (P : ℕ → Prop) := F P x ↔ F P (8*x)
def Series (n x : ℕ) (P : ℕ → Prop) := ∀ j, j≤ n → Link (2^j*x) P
def Regular (x : ℕ) : Prop := x%3≠0 ∧ ¬16∣x

theorem prime (k x : ℕ) (h : 2^k∣3*x) : 2^k∣x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ'] at h
    obtain ⟨s,e⟩:=h
    rw [Nat.mul_assoc] at e
    obtain ⟨a,w⟩ : ∃ a, x=2*a := ⟨x/2,by omega⟩
    rw [w,pow_succ']
    have b:=ih a ⟨s,by omega⟩
    exact Nat.mul_dvd_mul_left _ b

theorem direct : Serves Ask (fun x P => x%4≠0 → Link x P) := by
  refine ⟨10000000000,fun x => ?_⟩
  by_cases h : x%4=0
  · exact ⟨[],⟨by simp,by simp⟩,fun _ _ _ a => (a h).elim⟩
  refine ⟨[B (E x)],⟨by simp,?_⟩,?_⟩
  · intro d m
    obtain rfl:=List.mem_singleton.mp m
    exact ⟨⟨x,h,rfl⟩,by unfold B E;omega,by unfold B E;omega⟩
  intro P i f _
  exact (period i x).mp ((right i _).mp (f _ (List.mem_singleton.mpr rfl)))

theorem paid (k : ℕ) : Serves Ask (fun x P => (¬2^k∣x) → Link x P) := by
  induction k with
  | zero =>
    apply direct.map
    intro x P _ _ no
    exact (no (by simp)).elim
  | succ k ih =>
    have p:=ih.pull (fun x => 3*(x/4)) (show 0<4 by decide)
      (by intro x;omega) (by intro x;omega)
    apply (direct.pair p).map
    intro x P i a no
    by_cases z : x%4=0
    · have h : ¬2^k∣3*(x/4) := by
        intro d
        obtain ⟨s,w⟩:=prime _ _ d
        apply no
        refine ⟨2*s,?_⟩
        rw [pow_succ',show 2*2^k*(2*s)=4*(2^k*s) by ring]
        omega
      have b : AtE P (3*(x/4)) := (period i _).mpr (a.2 h)
      have e : x=4*(x/4) := by omega
      rw [e]
      exact (period i _).mp ((four_e i _).mpr b)
    exact a.1 z

theorem series (n k : ℕ) : Serves Ask (fun x P => (¬2^k∣x) → Series n x P) := by
  induction n generalizing k with
  | zero =>
    apply (paid k).map
    intro x P _ e no j l
    have r : j=0 := by omega
    rw [r,pow_zero,one_mul]
    exact e no
  | succ n ih =>
    have h:=(ih (k+1)).pull (fun x => 2*x) (show 0<2 by decide)
      (by intro x;omega) (by intro x;omega)
    apply ((paid k).pair h).map
    intro x P i a no j le
    cases j with
    | zero =>
      rw [pow_zero,one_mul]
      exact a.1 no
    | succ j =>
      have e : ¬2^(k+1)∣2*x := by
        rintro ⟨y,h⟩
        rw [pow_succ',Nat.mul_assoc] at h
        exact no ⟨y,by omega⟩
      rw [pow_succ,Nat.mul_assoc]
      exact a.2 e j (by omega)

theorem descend (p : Series n x P) (l : r≤ n) (b : Triple P (2^r*x)) : Triple P x := by
  induction r with
  | zero => simpa using b
  | succ r ih =>
    rw [pow_succ',Nat.mul_assoc] at b
    exact ih (by omega) (down (p _ (by omega : r≤ n)) b)

theorem transit (p : Series n x P) (a : Triple P x) (l : j≤ n) :
    F P x ↔ F P (2^j*x) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases w : j<3
    · rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with z|z|z
      · subst j;simp
      · subst j;exact a.1
      subst j;exact a.2
    obtain ⟨m,rfl⟩ : ∃ m, j=3+m := ⟨j-3,by omega⟩
    rw [pow_add,Nat.mul_assoc]
    exact (ih m (by omega) (by omega)).trans (p m (by omega))

theorem triple : Serves Ask (fun x P => Regular x → Triple P x) := by
  obtain ⟨k,h,pos,f,l,g,a⟩:=bounded Plus (fun _ _ _ e => .inl e) plus
  have v:=(series 6 1).pull f pos l g
  apply ((series (k+3) 4).pair v).map
  intro x P i b m
  obtain ⟨w,j,c,e⟩:=a x m.1
  have v0:=b.1 m.2
  have w0:=b.2 (show ¬2^1 ∣ f x by omega)
  have s : Link (8*f x) P := w0 3 (by decide)
  have t : Link (64*f x) P := w0 6 (by decide)
  unfold Link at s t
  rw [show 8*(8*f x)=64*f x by omega] at s
  rw [show 8*(64*f x)=512*f x by omega] at t
  have u:=Row314RelayCenters.upper i (u:=f x) (x:=2^j*x) e s t
  apply descend v0 (show 3+j≤ k+3 by omega)
  rw [pow_add,Nat.mul_assoc]
  exact u

theorem local_jump (i : Inv P) (a : Minus x j u) (b : Triple P u)
    (c : F P x ↔ F P (2^j*x)) : P x ↔ F P x := by
  have r := a.1
  have left : F P (3*u) ↔ F P (2*u) :=
    (exchange i _).symm.trans (b.2.symm.trans b.1)
  have eq : P (4194304*(2^j*x)) ↔ P (1+4194304*(2^j*x)) := by
    rw [←r,show 1+(1+531441*u)=2+531441*u by omega,
      show 1+531441*u=1+177147*(3*u) by omega]
    exact left.trans (to_two i u)
  apply (double_pow i j x).symm.trans
  apply (double_pow i 22 (2^j*x)).symm.trans
  exact eq.trans ((pair_pow i 11 _).trans c.symm)

theorem jump : Serves Ask (fun x P => Regular x → (P x ↔ F P x)) := by
  obtain ⟨k,h,pos,f,l,g,a⟩:=bounded Minus (fun _ _ _ e => .inr e) minus
  have v:=triple.pull f pos l g
  apply (triple.pair ((series k 4).pair v)).map
  intro x P i b m
  obtain ⟨w,j,c,e⟩:=a x m.1
  have r : Regular (f x) := ⟨e.2,by omega⟩
  exact local_jump i e (b.2.2 r) (transit (b.2.1 m.2) (b.1 m) c)

#print axioms prime
#print axioms direct
#print axioms paid
#print axioms series
#print axioms descend
#print axioms transit
#print axioms triple
#print axioms local_jump
#print axioms jump
end CollatzConjecture.Row314RelayQuantified
