import Collatz.Ledger.PowerSixTriple

/-!
# Tripling a failure near the first failure

An ordinary invariant with a first positive failure m has a forced
five-term pattern around 3x whenever x fails and 27x+23 < 32m.
The central success at 3x is proved at a smaller explicit input.
-/

namespace CollatzConjecture.PowerTriplingBand
open PowerPairTransfer (Inv)
open PowerSixBand (First)
open PowerBoundaryQuartet (halves)
open PowerSixShort (turn)
open PowerSixTriple (hit lift triple)
set_option maxHeartbeats 2800000
set_option maxRecDepth 65000

variable {P : ℕ → Prop} {m x y : ℕ}

def Near (m x : ℕ) := 0 < x ∧ 27*x+23 < 32*m

def next (x : ℕ) := (9*x+5)/8

structure Shape (x : ℕ) : Prop where
  trit : x%3 ≠ 2
  bits : x%8=7 ∨ x%32=27

structure Pattern (P : ℕ → Prop) (x : ℕ) : Prop extends Shape x where
  prev : P (3*x-1)
  paid : P (3*x)
  first : ¬P (3*x+1)
  second : ¬P (3*x+2)
  last : P (3*x+3)
  lower : P (2*x-1)
  upper : ¬P (2*x+1)

theorem large (i : Inv P) (h : First P m) : 7 ≤ m := by
  have u:=PowerSixShort.shape i h
  by_contra! g
  have e : m=3 := by omega
  subst m
  have a:=turn i (x:=3) (y:=5) (by decide) (by decide)
  have b:=turn i (x:=5) (y:=8) (by decide) (by decide)
  exact h.missing (a.mpr (b.mpr ((halves i 4).mpr ((halves i 2).mpr
    (h.earlier 2 (by decide) (by decide))))))

theorem near (i : Inv P) (h : First P m) : Near m m := by
  have l:=large i h
  constructor <;> omega

theorem step (i : Inv P) (e : x%8=3) : P x ↔ P (next x) := by
  unfold next
  have a:=turn i (x:=x) (y:=(3*x+1)/2) (by omega) (by omega)
  have b:=turn i (x:=(3*x+1)/2) (y:=2*((9*x+5)/8)) (by omega) (by omega)
  exact a.trans (b.trans (halves i _))

theorem shape (i : Inv P) (h : First P m) (n : Near m x) (f : ¬P x) : Shape x := by
  obtain ⟨p,e⟩:=n
  have hi:=large i h
  have lo : m ≤ x := le_of_not_gt (fun l => f (h.earlier _ p l))
  have a : x%3 ≠ 2 := by
    intro b
    have u:=turn i (x:=(2*x-1)/3) (y:=x) (by omega) (by omega)
    exact f (u.mp (h.earlier _ (by omega) (by omega)))
  have b : x%2=1 := by
    by_contra g
    have u:=halves i (x/2)
    rw [show 2*(x/2)=x by omega] at u
    exact f (u.mpr (h.earlier _ (by omega) (by omega)))
  have c : x%4=3 := by
    by_contra g
    have u:=turn i b (y:=2*((3*x+1)/4)) (by omega)
    exact f (u.mpr ((halves i _).mpr (h.earlier _ (by omega) (by omega))))
  refine ⟨a,?_⟩
  by_cases o : x%8=7
  · exact .inl o
  right
  have t:=step i (x:=x) (by omega)
  unfold next at t
  have q : (9*x+5)/8%2=1 := by
    by_contra g
    have u:=halves i (((9*x+5)/8)/2)
    rw [show 2*((9*x+5)/8/2)=(9*x+5)/8 by omega] at u
    exact f (t.mpr (u.mpr (h.earlier _ (by omega) (by omega))))
  by_contra g
  have u:=turn i q (y:=2*((27*x+23)/32)) (by omega)
  exact f (t.mpr (u.mpr ((halves i _).mpr (h.earlier _ (by omega) (by omega)))))

theorem seven (i : Inv P) (e : x%8=7) : P (3*x) ↔ P ((3*x-1)/4) := by
  have a:=turn i (x:=3*x) (y:=2*(2*((9*x+1)/8))) (by omega) (by omega)
  have b:=turn i (x:=(3*x-1)/4) (y:=(9*x+1)/8) (by omega) (by omega)
  exact (a.trans ((halves i _).trans (halves i _))).trans b.symm

theorem twentySeven (i : Inv P) (e : x%32=27) : P (3*x) ↔ P ((9*x-3)/16) := by
  let z:=(9*x+5)/8
  have c : z%4=3 := by unfold z;omega
  have a:=turn i (x:=3*x) (y:=2*(2*z-1)) (by omega) (by unfold z;omega)
  have b:=(lift i (x:=z) (by omega)).trans (hit i c).symm
  rw [show z-1=2*((9*x-3)/16) by unfold z;omega] at b
  exact a.trans ((halves i _).trans (b.trans (halves i _)))

theorem paid (i : Inv P) (h : First P m) (n : Near m x) (s : Shape x) : P (3*x) := by
  obtain ⟨p,e⟩:=n
  rcases s.bits with a|a
  · exact (seven i a).mpr (h.earlier _ (by omega) (by omega))
  exact (twentySeven i a).mpr (h.earlier _ (by omega) (by omega))

theorem pattern (i : Inv P) (h : First P m) (n : Near m x) (f : ¬P x) : Pattern P x := by
  have s:=shape i h n f
  have r:=s.bits
  have o : x%4=3 := by omega
  have y:=paid i h n s
  obtain ⟨p,e⟩:=n
  have a:=h.earlier (x/2) (by omega) (by omega)
  have b : P (3*x-1) := (hit i o).mp (by
    rw [show x-1=2*(x/2) by omega]
    exact (halves i _).mpr a)
  have c : ¬P (2*x+1) := by
    rcases triple i (m:=x) (by omega) with j|j
    · exact (f (j.mpr a)).elim
    exact fun q => f (j.mpr q)
  refine ⟨s,b,y,?_,?_,?_,(lift i p).mpr b,c⟩
  · have u:=turn i (x:=x) (y:=(3*x+1)/2) (by omega) (by omega)
    have l:=halves i ((3*x+1)/2)
    rw [show 2*((3*x+1)/2)=3*x+1 by omega] at l
    exact fun q => f (u.mpr (l.mp q))
  · have u:=turn i (x:=2*x+1) (y:=3*x+2) (by omega) (by omega)
    exact fun q => c (u.mpr q)
  rw [show 3*x+3=2*(2*((3*x+3)/4)) by omega]
  exact (halves i _).mpr ((halves i _).mpr (h.earlier _ (by omega) (by omega)))

theorem at_first (i : Inv P) (h : First P m) : Pattern P m :=
  pattern i h (near i h) h.missing

theorem second (i : Inv P) (h : First P m) (g : m%8=3) :
    m < next m ∧ Near m (next m) ∧ ¬P (next m) ∧ Pattern P (next m) := by
  have s:=(at_first i h).bits
  have l : m < next m := by unfold next;omega
  have n : Near m (next m) := by unfold Near next;constructor <;> omega
  have f:=fun q => h.missing ((step i g).mpr q)
  exact ⟨l,n,f,pattern i h n f⟩

#print axioms large
#print axioms near
#print axioms step
#print axioms shape
#print axioms seven
#print axioms twentySeven
#print axioms paid
#print axioms pattern
#print axioms at_first
#print axioms second
end CollatzConjecture.PowerTriplingBand
