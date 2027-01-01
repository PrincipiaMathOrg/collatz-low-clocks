import Collatz.Community.Ledger.Row314RelayTracks
import Collatz.Community.Ledger.Row314RelayBeats
import Collatz.Community.Ledger.Row314RelayTen

/-!
A single family of actual vertical buyers. Only odd address bases
multiplied by powers of nine are requested. The rotated request lies
on the same list and uses one of the first three comparisons.
-/
namespace CollatzConjecture.Row314RelayNine
open Row314CriticalTransfer (Inv Valid Active)
open Row314RelayLattice (F)
open Row314RelayInterval (contact)
open Row314RelayOdd (Call)
open Row314RelayTen (D Step Enough Need Remaining)
open Row314RelayTracks (Track Low First Repeat)
open Row314RelayPositive (odd_change pow_mod_three)
open ThreeLowPairRank (Q)
set_option maxRecDepth 48000
set_option maxHeartbeats 11000000

variable {P S : ℕ → Prop} {x w u y d : ℕ}

def Line (P : ℕ → Prop) (x : ℕ) := ∀ j : ℕ, Step P (9^j*x)
def Keep (u : ℕ) := ∃ x, Call x ∧ ∃ j : ℕ, u=9^j*x

theorem clock (i : Inv P) (m : Low w) (e : 1+129140163*w=64*y) :
    F P (81*w) ↔ P (1+y) := by
  obtain ⟨t,r⟩:=Row314RelayTracks.residue m
  have c : 81*w=37+64*(26+162*t) := by rw [r];ring
  have p : P (6554440+11337408*(26+162*t)) ↔ P (921719+1594323*(26+162*t)) :=
    contact (x:=⟨6554440,11337408⟩) (y:=⟨921719,1594323⟩) (i:=6) (j:=0)
      i (by decide +kernel) (26+162*t)
  unfold F
  have eq : y=921718+1594323*(26+162*t) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<64 by decide)
    rw [←e,r]
    ring
  rw [show 1+177147*(81*w)=6554440+11337408*(26+162*t) by rw [c];ring,
      show 1+y=921719+1594323*(26+162*t) by rw [eq];ring]
  exact p

theorem track (i : Inv P) (q : Repeat S x)
    (h : ∀ w, S w → Low w → Step P (81*w)) : Track P x := by
  apply Row314RelayTracks.realize (r:=6) i q (by decide)
  intro w g a y e
  have v:=h w g a
  unfold Step at v
  rw [show 9*(81*w)=729*w by omega] at v
  exact v.symm.trans (clock i a e)

theorem chain (l : Line P x) (n : ℕ) : F P x ↔ F P (9^n*x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Nat.mul_assoc]
    exact ih.trans (l n)

theorem match_line (i : Inv P) (o : x%2=1) (a : Track P x) (l : Line P x) :
    P x ↔ F P x := by
  obtain ⟨m,c,b,q,h⟩:=a
  obtain ⟨j,e⟩:=Row314RelayBeats.agree i (show 0<2*m by omega) o c 1 b 11
  have z : 3^(2*m*j)=9^(m*j) := by
    rw [Nat.mul_assoc,pow_mul] <;> rfl
  have k:=h (2*j)
  rw [Nat.mul_left_comm m 2 j,←Nat.mul_assoc 2 m j] at k
  apply k.trans
  apply e.trans
  rw [z]
  exact (chain l _).symm

theorem initial (m : First w) : Call w := by
  obtain ⟨t,rfl⟩:=m
  exact ⟨by omega,by omega,(133,144),by decide +kernel,t,rfl⟩

theorem jump (i : Inv P) (h : ∀ x, Call x → Line P x)
    (v : Call x) : P x ↔ F P x := by
  refine match_line i v.1 ?_ (h x v)
  apply track i (Row314RelayTracks.first v.2.1)
  intro w m _
  exact h _ (initial m) 2

theorem enough : Enough Keep := by
  intro P i a b v
  have h : ∀ x, Call x → Line P x :=
    fun x c j => a _ ⟨x,c,j,rfl⟩
  exact Row314RelayOdd.every i (fun _ m => jump i h m) v

theorem odd (g : Keep u) : u%2=1 := by
  obtain ⟨x,h,j,rfl⟩:=g
  have r : (9:ℕ)^j=3^(2*j) := by rw [pow_mul] <;> rfl
  rw [r,Nat.mul_mod,pow_mod_three,h.1]

theorem powers (i : Inv P) (o : u%2=1) :
    Step P u ↔ (P (59049*u) ↔ P (531441*u)) := by
  have f : (3^10*u)%2=1 := by rw [Nat.mul_mod,pow_mod_three,o]
  have g : (3^12*u)%2=1 := by rw [Nat.mul_mod,pow_mod_three,o]
  have a:=odd_change i f
  have b:=odd_change i g
  rw [←Nat.mul_assoc] at a b
  unfold Step F
  rw [←Nat.mul_assoc 177147 9 u]
  exact iff_congr a.symm b.symm

noncomputable abbrev rank := Row314RelayTen.rank Keep

theorem paid (i : Inv P) (v : Valid d) (a : ¬Row314RelayTen.Ask Keep d)
    (l : Row314CommonRank.Below rank P d) : Q P d :=
  Row314RelayTen.paid enough i v a l

theorem active (a : Active rank d) : ∃ u, d=D u ∧ Need Keep u :=
  Row314RelayTen.necessary enough a

theorem budget (i : Inv P) (a : Keep u) :
    Row314CommonRank.Below rank P (D u) ↔ ∀ v, Keep v → v< u → Step P v :=
  Row314RelayTen.budget enough i a

theorem open_steps_iff :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining Keep ReachesOne :=
  Row314RelayTen.open_steps_iff enough

theorem powers_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ u, Need Keep u →
      (∀ v, Keep v → v< u → (ReachesOne (59049*v) ↔ ReachesOne (531441*v))) →
      (ReachesOne (59049*u) ↔ ReachesOne (531441*u)) := by
  rw [open_steps_iff]
  have i:=OneFamilyChainEndToEnd.reachesOne_shortcut_invariant
  constructor
  · intro h u n p
    exact (powers i (odd n.1)).mp (h u n (fun v e l => (powers i (odd e)).mpr (p v e l)))
  intro h u n p
  exact (powers i (odd n.1)).mpr (h u n (fun v e l => (powers i (odd e)).mp (p v e l)))

#print axioms clock
#print axioms track
#print axioms chain
#print axioms match_line
#print axioms initial
#print axioms jump
#print axioms enough
#print axioms odd
#print axioms powers
#print axioms paid
#print axioms active
#print axioms budget
#print axioms open_steps_iff
#print axioms powers_iff
end CollatzConjecture.Row314RelayNine
