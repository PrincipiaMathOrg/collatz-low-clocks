import Collatz.Ledger.PowerPairedResidual

/-!
# The first failed number prime to three

The two candidates have different ternary residues. Their minimum
is a true reverse gap, even if it is outside the ordinary near band.
-/
namespace CollatzConjecture.PowerPairedUnit
open PowerPairTransfer (Inv)
open PowerBoundaryQuartet (halves)
open PowerSixBand (First)
open PowerSixShort (turn)
open PowerShortWitness (Missing)
open PowerPairedHeight (Early)
set_option maxHeartbeats 5000000
set_option maxRecDepth 65000

def next (m : ℕ) := (3*m+1)/2
def tip (m w : ℕ) := min (6*w+1) (next m)
def edge (m w : ℕ) := min (6*w+1) (2*m+1)

structure LeastUnit (P : ℕ → Prop) (u : ℕ) : Prop where
  high : 1<u
  unit : u%3 ≠ 0
  missing : ¬P u
  below : ∀ n, n%3 ≠ 0 → n<u → P n

variable {P : ℕ → Prop} {m w n u : ℕ}

/-- The earlier interval in the class 1 modulo 3. -/
theorem one_mod (i : Inv P) (f : First P m) (l : Early P w)
    (a : n%3=1) (e : n < edge m w) : P n := by
  have hi:=f.high
  unfold edge at e
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases small : n < m
    · exact f.earlier _ (by omega) small
    by_cases ev : n%2=0
    · have t:=(turn i (x:=(n-1)/3) (y:=n/2) (by omega) (by omega)).mp
        (f.earlier _ (by omega) (by omega))
      have g:=(halves i _).mpr t
      rwa [show 2*(n/2)=n by omega] at g
    by_cases q : n%4=1
    · apply (turn i (x:=n) (y:=2*((3*n+1)/4)) (by omega) (by omega)).mpr
      exact (halves i _).mpr (ih _ (by omega) (by omega) (by omega))
    have v:=l (n/6) (by omega) (by omega)
      (f.earlier _ (by omega) (by omega)) (f.earlier _ (by omega) (by omega))
    rwa [show 6*(n/6)+1=n by omega] at v

theorem two_mod (i : Inv P) (f : First P m) (a : n%3=2) (e : n<next m) :
    P n := by
  unfold next at e
  exact (turn i (x:=(2*n-1)/3) (y:=n) (by omega) (by omega)).mp
    (f.earlier _ (by omega) (by omega))

theorem next_bad (i : Inv P) (f : First P m) : ¬P (next m) := by
  have a:=(PowerTriplingBand.at_first i f).bits
  unfold next
  exact fun p => f.missing ((turn i (by omega) (by omega)).mpr p)

theorem least (i : Inv P) (f : First P m) (l : Early P w) (s : Missing P w) :
    LeastUnit P (tip m w) := by
  have a:=(PowerTriplingBand.at_first i f).bits
  have b:=f.high
  have c:=s.odd
  have miss : ¬P (tip m w) := by
    unfold tip
    rcases le_total (6*w+1) (next m) with h|h
    · rw [min_eq_left h]
      exact s.middle
    rw [min_eq_right h]
    exact next_bad i f
  refine ⟨by unfold tip next;omega,by unfold tip next;omega,miss,?_⟩
  intro n t e
  rcases (show n%3=1 ∨ n%3=2 by omega) with h|h
  · exact one_mod i f l h (by unfold edge;unfold tip next at e;omega)
  exact two_mod i f h (by unfold tip at e;omega)

/-- Each descent in the bit test lands at a smaller unit. -/
theorem shape (i : Inv P) (h : LeastUnit P u) : u%8=7 ∨ u%32=27 := by
  have a:=h.high
  have b:=h.unit
  have o : u%2=1 := by
    by_contra e
    apply h.missing
    have p:=(halves i _).mpr (h.below (u/2) (by omega) (by omega))
    rwa [show 2*(u/2)=u by omega] at p
  have c : u%4=3 := by
    by_contra e
    apply h.missing
    apply (turn i o (y:=2*((3*u+1)/4)) (by omega)).mpr
    exact (halves i _).mpr (h.below _ (by omega) (by omega))
  by_cases z : u%8=7
  · exact .inl z
  right
  have t:=PowerTriplingBand.step i (x:=u) (by omega)
  unfold PowerTriplingBand.next at t
  have d : (9*u+5)/8%2=1 := by
    by_contra e
    apply h.missing
    apply t.mpr
    have p:=(halves i _).mpr (h.below (((9*u+5)/8)/2) (by omega) (by omega))
    rwa [show 2*(((9*u+5)/8)/2)=(9*u+5)/8 by omega] at p
  by_contra e
  apply h.missing
  apply t.mpr
  apply (turn i d (y:=2*((27*u+23)/32)) (by omega)).mpr
  exact (halves i _).mpr (h.below _ (by omega) (by omega))

theorem paid (i : Inv P) (f : First P m) (h : LeastUnit P u) (v : u ≤ next m) :
    P (3*u) := by
  unfold next at v
  have a:=h.high
  rcases shape i h with x|x
  · apply (PowerTriplingBand.seven i x).mpr
    exact (turn i (x:=(u-1)/2) (by omega) (by omega)).mp
      (f.earlier _ (by omega) (by omega))
  exact (PowerTriplingBand.twentySeven i x).mpr (f.earlier _ (by omega) (by omega))

theorem second (i : Inv P) (f : First P m) (l : Early P w)
    (h : LeastUnit P u) (v : u ≤ next m) (a : u%32=27) : 16*w ≤ 3*u-1 := by
  unfold next at v
  by_contra! e
  have t:=PowerTriplingBand.step i (x:=u) (by omega)
  unfold PowerTriplingBand.next at t
  apply h.missing
  exact t.mpr (one_mod i f l (by omega) (by unfold edge;omega))

theorem large_seed (i : Inv P) (f : First P m) (l : Early P w)
    (s : Missing P w) (g : m ≤ 3*w) : m%48=15 := by
  have h:=least i f l s
  have y:=PowerTriplingBand.at_first i f
  have b:=y.bits
  have c:=y.trit
  have a:=f.high
  have j : tip m w=next m := by unfold tip next;omega
  rw [j] at h
  have q:=h.below
  have k : m%3=0 := by
    by_contra z
    exact f.missing (q _ z (by unfold next;omega))
  rcases shape i h with x|x
  · unfold next at x
    omega
  have d:=second i f l h le_rfl x
  unfold next at d
  omega

#print axioms one_mod
#print axioms two_mod
#print axioms next_bad
#print axioms least
#print axioms shape
#print axioms paid
#print axioms second
#print axioms large_seed
end CollatzConjecture.PowerPairedUnit
