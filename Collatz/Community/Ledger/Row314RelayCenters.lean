import Collatz.Community.Ledger.Row314RelayLattice

/-!
Only the second gate is needed. Three calls on one rotated progression
yield the missing equivalence between the three powers of two modulo the
period. All clocks below are constant and checked on affine forms.
-/
namespace CollatzConjecture.Row314RelayCenters
open Row314CriticalTransfer (Inv Valid Active)
open Row314RelayLattice (F A E AtE AtA exchange left right a_gate e_gate four_e)
open Row314RelayPositive (B)
open Row314RelayTwin (rotate Gate)
open Row314RelayInterval (contact)
open Row314RelayLimit (Cover Need All Prior Remaining)
open ThreeLowPairRank (Q)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)

set_option maxRecDepth 64000
set_option maxHeartbeats 29000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {x t r u d : ℕ}

def Period (P : ℕ → Prop) : Prop := ∀ x, F P x ↔ F P (8*x)
def Triple (P : ℕ → Prop) (x : ℕ) : Prop := (F P x ↔ F P (2*x)) ∧ (F P x ↔ F P (4*x))

theorem period (i : Inv P) (x : ℕ) : AtE P x ↔ (F P x ↔ F P (8*x)) := by
  have h:=exchange i (2*x)
  rw [show 4*(2*x)=8*x by omega,show 3*(2*x)=6*x by omega] at h
  exact iff_congr Iff.rfl h.symm

theorem align_one (h : x%3=1) :
    ∃ r u : ℕ, 1+8388608*(2^r*x)=177147*u := by
  obtain ⟨k,b,c⟩:=rotate (177146*8388608*x) (by omega) 10
  rw [Nat.mul_left_comm,show (4:ℕ)^k=2^(2*k) by rw [pow_mul] <;> rfl] at c
  change 177146*8388608*(2^(2*k)*x)=1+177147*b at c
  exact ⟨2*k,8388608*(2^(2*k)*x)-b,by omega⟩

theorem align (h : x%3≠0) : ∃ r u : ℕ, 1+8388608*(2^r*x)=177147*u := by
  by_cases b : x%3=1
  · exact align_one b
  obtain ⟨k,u,e⟩:=align_one (show 2*x%3=1 by omega)
  exact ⟨k+1,u,by rw [pow_succ,Nat.mul_assoc];exact e⟩

theorem row0 (i : Inv P) (u x : ℕ) (e : 1+8388608*x=177147*u) :
    F P u ↔ F P x := by
  have w : P (2+8388608*x) ↔ F P x :=
    contact (x:=⟨2,8388608⟩) (y:=⟨1,177147⟩) (i:=23) (j:=0) i (by decide +kernel) x
  unfold F at w ⊢
  rw [show 1+177147*u=2+8388608*x by omega]
  exact w

theorem row1 (i : Inv P) (u x : ℕ) (e : 1+8388608*x=177147*u) :
    F P (8*u) ↔ F P (8*x) := by
  have w : P (9+67108864*x) ↔ P (1+1417176*x) :=
    contact (x:=⟨9,67108864⟩) (y:=⟨1,1417176⟩) (i:=23) (j:=0) i (by decide +kernel) x
  unfold F
  rw [show 1+177147*(8*u)=9+67108864*x by omega,show 177147*(8*x)=1417176*x by omega]
  exact w

theorem row2 (i : Inv P) (u x : ℕ) (e : 1+8388608*x=177147*u) :
    F P (64*u) ↔ F P (16*x) := by
  have w : P (65+536870912*x) ↔ P (1+2834352*x) :=
    contact (x:=⟨65,536870912⟩) (y:=⟨1,2834352⟩) (i:=25) (j:=0) i (by decide +kernel) x
  unfold F
  rw [show 1+177147*(64*u)=65+536870912*x by omega,show 177147*(16*x)=2834352*x by omega]
  exact w

theorem row3 (i : Inv P) (u x : ℕ) (e : 1+8388608*x=177147*u) :
    F P (512*u) ↔ F P (32*x) := by
  have w : P (513+4294967296*x) ↔ P (1+5668704*x) :=
    contact (x:=⟨513,4294967296⟩) (y:=⟨1,5668704⟩) (i:=27) (j:=0) i (by decide +kernel) x
  unfold F
  rw [show 1+177147*(512*u)=513+4294967296*x by omega,show 177147*(32*x)=5668704*x by omega]
  exact w

theorem upper (i : Inv P) (e : 1+8388608*x=177147*u)
    (b : F P (8*u) ↔ F P (64*u))
    (c : F P (64*u) ↔ F P (512*u)) : Triple P (8*x) := by
  have m:=(row1 i u x e).symm.trans b
  unfold Triple
  rw [show 2*(8*x)=16*x by omega,show 4*(8*x)=32*x by omega]
  exact ⟨m.trans (row2 i u x e),m.trans (c.trans (row3 i u x e))⟩

theorem climb (i : Inv P) (p : Period P) (e : 1+8388608*x=177147*u) :
    Triple P x := by
  have b : F P (8*u) ↔ F P (64*u) := by
    simpa only [←Nat.mul_assoc] using p (8*u)
  have c : F P (64*u) ↔ F P (512*u) := by
    simpa only [←Nat.mul_assoc] using p (64*u)
  have s:=(row0 i u x e).symm.trans ((p u).trans b)
  have v : F P (2*x) ↔ F P (16*x) := by
    simpa only [←Nat.mul_assoc] using p (2*x)
  have w : F P (4*x) ↔ F P (32*x) := by
    simpa only [←Nat.mul_assoc] using p (4*x)
  exact ⟨s.trans ((row2 i u x e).trans v.symm),
         s.trans (c.trans ((row3 i u x e).trans w.symm))⟩

theorem down (f : F P x ↔ F P (8*x)) (h : Triple P (2*x)) : Triple P x := by
  have a:=h.1
  have b:=h.2
  rw [show 2*(2*x)=4*x by omega] at a
  rw [show 4*(2*x)=8*x by omega] at b
  exact ⟨f.trans b.symm,f.trans (b.symm.trans a)⟩

theorem back (p : Period P) (r : ℕ) (h : Triple P (2^r*x)) : Triple P x := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    rw [pow_succ',Nat.mul_assoc] at h
    exact ih (down (p _) h)

theorem triple (i : Inv P) (p : Period P) (x : ℕ) : Triple P x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases h : x%3=0
    · by_cases z : x=0
      · subst x
        exact ⟨Iff.rfl,Iff.rfl⟩
      let u:=x/3
      have a:=ih u (by dsimp [u];omega)
      have e : x=3*u := by dsimp [u];omega
      have y : F P x ↔ F P (4*u) := by rw [e];exact (exchange i u).symm
      have v : F P (2*x) ↔ F P u := by
        rw [e,Nat.mul_left_comm 2 3]
        apply (exchange i _).symm.trans
        rw [show 4*(2*u)=8*u by omega]
        exact (p u).symm
      have w : F P (4*x) ↔ F P (2*u) := by
        rw [e,Nat.mul_left_comm 4 3]
        apply (exchange i _).symm.trans
        rw [show 4*(4*u)=8*(2*u) by omega]
        exact (p _).symm
      exact ⟨y.trans (a.2.symm.trans v.symm),y.trans (a.2.symm.trans (a.1.trans w.symm))⟩
    obtain ⟨r,u,c⟩:=align h
    exact back p r (climb i p c)

theorem recover (i : Inv P) (p : Period P) (u : ℕ) : AtA P u := by
  have a:=triple i p (9*u)
  unfold AtA
  rw [show 18*u=2*(9*u) by omega,show 27*u=3*(9*u) by omega]
  exact a.1.symm.trans (a.2.trans (exchange i _))

theorem twin (i : Inv P) (p : Period P) : All Row314RelayTwin.Ask P := by
  rintro d ⟨t,g,rfl⟩
  rcases g with a|b
  · obtain ⟨u,rfl⟩ : ∃ u, t=A u := ⟨t/67108864,by unfold A;omega⟩
    exact (left i _).mpr (recover i p u)
  obtain ⟨u,rfl⟩ : ∃ u, t=E u := ⟨t/16777216,by unfold E;omega⟩
  exact (right i _).mpr ((period i _).mpr (p u))

theorem every (i : Inv P) (p : Period P) (v : Valid d) : Q P d :=
  Row314RelayTwin.cover.total _ v P i (twin i p)

def Ask (d : ℕ) : Prop := ∃ u, u%4≠0 ∧ d=B (E u)

theorem subset (h : Ask d) : Row314RelayTwin.Ask d := by
  obtain ⟨u,_,rfl⟩:=h
  exact ⟨_,e_gate u,rfl⟩

theorem all_e (i : Inv P) (h : All Ask P) (u : ℕ) : AtE P u := by
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    by_cases m : u%4=0
    · by_cases z : u=0
      · subst u
        exact Iff.rfl
      have e : u=4*(u/4) := by omega
      have a:=ih (3*(u/4)) (by omega)
      rw [e]
      exact (four_e i (u/4)).mpr a
    exact (right i _).mp (h _ ⟨u,m,rfl⟩)

theorem obtain_period (i : Inv P) (h : All Ask P) : Period P :=
  fun u => (period i u).mp (all_e i h u)

theorem cover : Cover Ask where
  sound d h := Row314RelayTwin.cover.sound d (subset h)
  total := fun _ v _ i h => every i (obtain_period i h) v

noncomputable abbrev rank := Row314RelayLimit.rank Ask

theorem paid (i : Inv P) (v : Valid d) (a : ¬Ask d)
    (b : Row314CommonRank.Below rank P d) : Q P d := Row314RelayLimit.paid cover i v a b

theorem active (a : Active rank d) : Need Ask d := Row314RelayLimit.necessary cover a

theorem sparse : PairedWalk.Sparse (Need Ask) := Row314RelayLimit.sparse _

theorem budget (i : Inv P) (m : u%4≠0) :
    Row314CommonRank.Below rank P (B (E u)) ↔
      ∀ v, v%4≠0 → v<u → AtE P v := by
  rw [Row314RelayLimit.budget cover i (show Ask (B (E u)) from ⟨u,m,rfl⟩)]
  constructor
  · intro h v g l
    exact (right i v).mp (h _ ⟨v,g,rfl⟩ (by unfold B E;omega))
  rintro h d ⟨v,g,rfl⟩ l
  exact (right i _).mpr (h v g (by unfold B E at l;omega))

theorem open_steps_iff :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining Ask ReachesOne :=
  Row314RelayLimit.open_steps_iff cover

theorem on_parameter :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∀ u, u%4≠0 → Need Ask (B (E u)) →
        (∀ v, v%4≠0 → v<u → AtE ReachesOne v) → AtE ReachesOne u := by
  have i:=reachesOne_shortcut_invariant
  rw [open_steps_iff]
  constructor
  · intro h u m n p
    apply (right i u).mp
    apply h _ n
    rintro _ ⟨v,g,rfl⟩ l
    exact (right i v).mpr (p v g (by unfold B E at l;omega))
  intro h d n w
  obtain ⟨u,m,rfl⟩:=n.1
  apply (right i _).mpr
  apply h u m n
  intro v g l
  exact (right i _).mp (w _ ⟨v,g,rfl⟩ (by unfold B E;omega))

theorem period_iff :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Period ReachesOne := by
  constructor
  · intro done x
    have o:=collatz_of_open_steps done.1 done.2
    unfold F
    exact iff_of_true (o _ (by omega)) (o _ (by omega))
  intro h
  exact open_steps_iff.mpr (fun d n _ => every reachesOne_shortcut_invariant h
    (Row314RelayBridge.unit (cover.sound d n.1).1))

#print axioms period
#print axioms align_one
#print axioms align
#print axioms row0
#print axioms row1
#print axioms row2
#print axioms row3
#print axioms upper
#print axioms climb
#print axioms down
#print axioms back
#print axioms triple
#print axioms recover
#print axioms twin
#print axioms every
#print axioms subset
#print axioms all_e
#print axioms obtain_period
#print axioms cover
#print axioms paid
#print axioms active
#print axioms sparse
#print axioms budget
#print axioms open_steps_iff
#print axioms on_parameter
#print axioms period_iff
end CollatzConjecture.Row314RelayCenters
