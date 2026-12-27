import Collatz.Community.Ledger.Row314RelayBeats
import Collatz.Community.Ledger.Row314RelayOdd

/-!
Arbitrary runs of equal labels along the powers of three. Return gaps
refer to the exponent at one fixed base. They may depend on that base.
-/
namespace CollatzConjecture.Row314RelayRuns
open Row314CriticalTransfer (Inv Valid)
open WalletPairedWords (Arm val)
open WalletPairedAll (Compatible)
open OneFamilyChainEndToEnd (label_iterate reachesOne_shortcut_invariant)
open Row314RelayPositive (pow_mod_three odd_change)
open Row314RelayBeats (suitable lift_bits)
open Row314RelayLattice (F)
open Row314RelayOdd (Call)
open ThreeLowPairRank (Q)
set_option maxRecDepth 34000
set_option maxHeartbeats 18000000

variable {P : ℕ → Prop} {U V : Prop} {x m d a c : ℕ}

def Same (x c a L : ℕ) :=
  ∀ P : ℕ → Prop, Inv P → ∀ j, j≤ L → (P (c+3^a*x) ↔ P (3^j*x))

theorem cylinder (c a L d x : ℕ) :
    ∃ n r, r<2^n ∧ ∀ z, Same (x+2^d*(r+2^n*z)) c a L := by
  let p : Arm := ⟨c,3^a,Nat.odd_iff.mpr (pow_mod_three a)⟩
  have step (j y b : ℕ) :
      ∃ k u, u<2^k ∧ ∀ z, let t:=y+2^b*(u+2^k*z)
        ∀ P : ℕ → Prop, Inv P → (P (c+3^a*t) ↔ P (3^j*t)) := by
    let q : Arm:=⟨0,3^j,Nat.odd_iff.mpr (pow_mod_three j)⟩
    have co : Compatible p q := ⟨j,a,Nat.mul_comm _ _⟩
    obtain ⟨k,u,v,f⟩:=WalletPairedAll.every co b y 1 (by decide)
    refine ⟨k,u,v,?_⟩
    intro z t P i
    have e : shortcutStep^[k+b] (val p t) = shortcutStep^[k+b] (val q t) := by
      simpa only [t,mul_one] using f z
    have l:=label_iterate i (k+b) (val p t)
    rw [e] at l
    have r:=l.trans (label_iterate i (k+b) (val q t)).symm
    simpa only [val,p,q,zero_add] using r
  induction L with
  | zero =>
    obtain ⟨k,u,v,w⟩:=step 0 x d
    refine ⟨k,u,v,fun z P i j b => ?_⟩
    obtain rfl : j=0 := by omega
    exact w z P i
  | succ L ih =>
    obtain ⟨n,r,b,g⟩:=ih
    obtain ⟨k,u,l,h⟩:=step (L+1) (x+2^d*r) (d+n)
    refine ⟨n+k,r+2^n*u,?_,fun z P i j s => ?_⟩
    · have v:=Nat.mul_le_mul_left (2^n) (show u+1≤2^k by omega)
      rw [Nat.mul_add,Nat.mul_one] at v
      rw [pow_add]
      omega
    by_cases small : j≤ L
    · rw [show r+2^n*u+2^(n+k)*z=r+2^n*(u+2^k*z) by rw [pow_add];ring]
      exact g _ P i j small
    obtain rfl : j=L+1 := by omega
    have e : x+2^d*(r+2^n*u+2^(n+k)*z)=
        x+2^d*r+2^(d+n)*(u+2^k*z) := by rw [pow_add,pow_add];ring
    rw [e]
    exact h z P i

theorem block (o : x%2=1) (p : 0< m) (c a L : ℕ) :
    ∃ j, Same (3^(m*j)*x) c a L := by
  obtain ⟨d,l,h⟩:=suitable p
  obtain ⟨n,r,v,f⟩:=cylinder c a L d x
  obtain ⟨j,t,e⟩:=lift_bits h l o n r v
  refine ⟨2*j,?_⟩
  rw [show (3:ℕ)^(m*(2*j))=(9^m)^j by
        rw [show (9:ℕ)=3^2 by decide,←pow_mul,←pow_mul,Nat.mul_left_comm m 2 j],e]
  exact f t

def Returns (P : ℕ → Prop) (x : ℕ) (U : Prop) :=
  ∃ L : ℕ, ∀ n : ℕ, ∃ j, j≤ L ∧ (P (3^(n+j)*x) ↔ U)

theorem recurrence (i : Inv P) (o : x%2=1) (p : 0< m)
    (q : Returns P x U)
    (v : ∀ j, V ↔ P (c+3^a*(3^(m*j)*x))) : V ↔ U := by
  obtain ⟨L,h⟩:=q
  obtain ⟨j,f⟩:=block o p c a L
  obtain ⟨r,l,w⟩:=h (m*j)
  rw [Nat.add_comm (m*j) r,pow_add,Nat.mul_assoc] at w
  exact (v j).trans ((f P i r l).trans w)

theorem unique (i : Inv P) (o : x%2=1) (a : Returns P x U) (b : Returns P x V) :
    U ↔ V := by
  obtain ⟨L,f⟩:=a
  obtain ⟨N,g⟩:=b
  obtain ⟨j,v⟩:=block o (show 0<1 by decide) 0 0 (L+N)
  obtain ⟨s,l,h⟩:=f (1*j)
  obtain ⟨t,r,w⟩:=g (1*j)
  rw [Nat.add_comm (1*j),pow_add,Nat.mul_assoc] at h w
  exact h.symm.trans ((v P i s (by omega)).symm.trans ((v P i t (by omega)).trans w))

theorem tower (i : Inv P) (o : x%2=1) : P (3^10*x) ↔ F P x := by
  have f : (3^10*x)%2=1 := by rw [Nat.mul_mod,pow_mod_three,o]
  have t:=odd_change i f
  unfold F
  rwa [←Nat.mul_assoc] at t

def Recurs (P : ℕ → Prop) :=
  ∀ x, Call x → Returns P x (P x) ∧ Returns P x (P (3^10*x))

theorem every (i : Inv P) (r : Recurs P) (v : Valid d) : Q P d :=
  Row314RelayOdd.every i (fun x m =>
    (unique i m.1 (r x m).1 (r x m).2).trans (tower i m.1)) v

theorem open_steps_iff :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Recurs ReachesOne := by
  constructor
  · intro done x m
    have h:=collatz_of_open_steps done.1 done.2
    have o : 0< x := by have:=m.1;omega
    have t (y : ℕ) (a : 0< y) : Returns ReachesOne x (ReachesOne y) :=
      ⟨0,fun n => ⟨0,le_rfl,iff_of_true (h _ (by positivity)) (h _ a)⟩⟩
    exact ⟨t x o,t _ (by positivity)⟩
  intro r
  apply Row314RelayCenters.open_steps_iff.mpr
  intro d h _
  exact every reachesOne_shortcut_invariant r
    (Row314RelayBridge.unit (Row314RelayCenters.cover.sound d h.1).1)

#print axioms cylinder
#print axioms block
#print axioms recurrence
#print axioms unique
#print axioms tower
#print axioms every
#print axioms open_steps_iff
end CollatzConjecture.Row314RelayRuns
