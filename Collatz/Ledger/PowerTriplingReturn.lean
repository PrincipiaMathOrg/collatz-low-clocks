import Collatz.Ledger.PowerTriplingBand
import Collatz.Ledger.PowerResidueWindow

/-!
# Opposite directions on a single doubling sequence

At a first ordinary failure or at an actual odd buyer, the sequence
P(1+3*2^j*u) succeeds at zero, fails at one and returns by four.
The corresponding Q comparisons are valid when 9 divides u.
-/
namespace CollatzConjecture.PowerTriplingReturn
open PowerPairTransfer (Inv)
open PowerSixBand (First)
open PowerSixOrder (Below)
open PowerTriplingBand (Near Pattern pattern at_first)
open PowerSixTriple (source interval previous)
open PowerRayUniversal (two)
open PowerRayTernary (oddStep)
open ThreeLowPairRank (Q)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxHeartbeats 3500000
set_option maxRecDepth 66000

variable {P : ℕ → Prop} {m x u : ℕ}

def Forward (P : ℕ → Prop) (c : ℕ) := P c ∧ ¬P (9*c-1)
def Reverse (P : ℕ → Prop) (c : ℕ) := ¬P c ∧ P (9*c-1)

def Return (P : ℕ → Prop) (u : ℕ) :=
  P (1+3*u) ∧ ¬P (1+6*u) ∧
    (P (1+12*u) ∨ (¬P (1+12*u) ∧ P (1+48*u)))

theorem top (i : Inv P) (u : ℕ) : P (9*(1+4*u)-1) ↔ P (1+6*u) := by
  have a:=PowerSixTriple.lift i (x:=1+4*u) (by omega)
  have b:=PowerSixTriple.hit i (x:=3*(1+4*u)) (by omega)
  have c:=two i (2*u)
  rw [show 2*(1+4*u)-1=1+4*(2*u) by omega] at a
  rw [show 3*(2*u)=6*u by omega] at c
  rw [show 9*(1+4*u)=3*(3*(1+4*u)) by omega]
  exact (a.trans b).symm.trans c

theorem even_rungs (i : Inv P) (o : u%2=1) :
    (P (1+3*u) ↔ P u) ∧ (P (1+12*u) ↔ P (3*u)) ∧ (P (1+48*u) ↔ P (9*u)) := by
  have a:=two i (3*u)
  have b:=PowerRayUniversal.transport i 2 (3*u)
  norm_num at b
  rw [show 4*(3*u)=12*u by omega] at a
  rw [show 16*(3*u)=48*u by omega,show 9*(3*u)=3*(9*u) by omega] at b
  exact ⟨(oddStep i o).symm,a.trans (oddStep i (by omega)).symm,
    b.trans (oddStep i (by omega)).symm⟩

theorem directed (i : Inv P) (q : Return P u) :
    Forward P (1+4*u) ∧
      (Reverse P (1+8*u) ∨ Reverse P (1+12*u) ∨ Reverse P (1+24*u)) := by
  obtain ⟨a,b,c⟩:=q
  refine ⟨⟨(two i _).mpr a,fun h => b ((top i _).mp h)⟩,?_⟩
  rcases c with h|⟨g,h⟩
  · left
    rw [show 1+8*u=1+4*(2*u) by omega]
    unfold Reverse
    rw [two i,top i,show 3*(2*u)=6*u by omega,show 6*(2*u)=12*u by omega]
    exact ⟨b,h⟩
  right
  by_cases v : P (1+18*u)
  · left
    refine ⟨g,?_⟩
    rw [show 1+12*u=1+4*(3*u) by omega,top i,show 6*(3*u)=18*u by omega]
    exact v
  right
  rw [show 1+24*u=1+4*(6*u) by omega]
  unfold Reverse
  rw [two i,top i,show 3*(6*u)=18*u by omega,show 6*(6*u)=3*(12*u) by omega]
  rw [show 1+48*u=1+4*(12*u) by omega,two i] at h
  exact ⟨v,h⟩

theorem from_band (i : Inv P) (h : First P m) (n : Near m x) (f : ¬P x) :
    ∃ u, u%2=1 ∧ (x=3*u ∨ x=6*u+1) ∧ Return P u := by
  have q:=pattern i h n f
  have a:=q.trit
  have b:=q.bits
  obtain ⟨p,e⟩:=n
  by_cases z : x%3=0
  · obtain ⟨u,rfl⟩:∃ u, x=3*u := ⟨x/3,by omega⟩
    have o : u%2=1 := by omega
    obtain ⟨c,d,k⟩:=even_rungs i o
    refine ⟨u,o,.inl rfl,c.mpr (h.earlier _ (by omega) (by omega)),?_,.inr ⟨fun j => f (d.mp j),?_⟩⟩
    · rw [show 1+6*u=2*(3*u)+1 by omega]
      exact q.upper
    apply k.mpr
    rw [show 9*u=3*(3*u) by omega]
    exact q.paid
  obtain ⟨u,rfl⟩:∃ u, x=6*u+1 := ⟨x/6,by omega⟩
  have o : u%2=1 := by omega
  obtain ⟨c,d,_⟩:=even_rungs i o
  refine ⟨u,o,.inr rfl,c.mpr (h.earlier _ (by omega) (by omega)),?_,
    .inl (d.mpr (h.earlier _ (by omega) (by omega)))⟩
  rwa [Nat.add_comm 1]

theorem actual (i : Inv P) (a : P 1) (l : Below P u) (o : u%2=1) (f : ¬P (3*u)) :
    u%8=5 ∧ First P (3*u) ∧ Pattern P (3*u) := by
  have g : First P (3*u) := ⟨by omega,f,fun _ => interval i a l⟩
  have b:=at_first i g
  have k:=b.bits
  refine ⟨?_,g,b⟩
  by_contra z
  have s:=PowerTriplingBand.step i (x:=3*u) (by omega)
  unfold PowerTriplingBand.next at s
  exact f (s.mpr (previous i a l (by omega) (by omega)))

theorem at_buyer (i : Inv P) (a : P 1) (l : Below P u) (o : u%2=1)
    (f : ¬P (6*u+1)) : Return P u := by
  obtain ⟨c,d,k⟩:=even_rungs i o
  refine ⟨c.mpr (source i a l (by omega)),?_,?_⟩
  · rwa [Nat.add_comm 1]
  by_cases g : P (3*u)
  · exact .inl (d.mpr g)
  refine .inr ⟨fun j => g (d.mp j),k.mpr ?_⟩
  rw [show 9*u=3*(3*u) by omega]
  exact (actual i a l o g).2.2.paid

def Close (P : ℕ → Prop) := ∀ u, u%2=1 → Below P u → ¬Return P u

theorem all (i : Inv P) (a : P 1) (c : Close P) : ∀ x, 0 < x → P x := by
  have g : ∀ u, u%2=1 → (P u ↔ P (6*u+1)) := by
    intro u
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      intro o
      have l : Below P u := fun v r t => ih v t r
      apply iff_of_true (source i a l (by omega))
      by_contra f
      exact c u o l (at_buyer i a l o f)
  exact fun x p => interval (u:=x) i a (fun v r _ => g v r) p (by omega)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Close ReachesOne := by
  constructor
  · exact fun ok _ _ _ r => r.2.1 (collatz_of_open_steps ok.1 ok.2 _ (by omega))
  intro c
  by_contra g
  obtain ⟨m,h⟩:=PowerSixBand.force g
  exact h.missing (all invariant ⟨0,rfl⟩ c m (by have := h.high;omega))

#print axioms top
#print axioms even_rungs
#print axioms directed
#print axioms from_band
#print axioms actual
#print axioms at_buyer
#print axioms all
#print axioms open_steps_iff
end CollatzConjecture.PowerTriplingReturn
