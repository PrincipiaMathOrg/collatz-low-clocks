import Collatz.Ledger.HLScopeMali
import Collatz.Ledger.HLAllPrimes

/-!
# Local finite termination

The finite list which must increase at every return to a target class
may depend on the chosen descendant of the original witness.
-/

namespace CollatzConjecture.HLScopeTerminal

open HLScopeFilter HLPriority HLRestartPrice HLAllPrimes HLScopeRange
open HLScopeAdaptive (Drift drift_signed drift_shift bounded_cons)

variable {x y e f g : Seq} {K L : List Test} {T : Seq → Prop}

def Above (e f : Seq) : Prop :=
  Preserve e f ∧ ∃ y, Marks y f ∧ HasUnboundedOrbit (y 0)

theorem Above.trans (p : Above e f) (q : Above f g) : Above e g :=
  ⟨p.1.trans q.1,q.2⟩

theorem Above.refl (hx : Marks x e) (u : HasUnboundedOrbit (x 0)) : Above e e :=
  ⟨Preserve.refl _,x,hx,u⟩

def Safe (T : Seq → Prop) (e : Seq) : Prop := ∀ {f}, Above e f → ¬ T f

theorem Safe.transfer (h : Safe T e) (p : Preserve e f) : Safe T f :=
  fun q => h ⟨p.trans q.1,q.2⟩

def barrier (T : Seq → Prop) : Test where
  holds := Safe T
  tail := fun h i => h.transfer (shift _ i)
  signed := fun s h => h.transfer (schedule s)

theorem barrier_stable (T : Seq → Prop) : Prefix (barrier T) :=
  fun h i => Safe.transfer h (pre _ i)

theorem maximize (p : Above e f) (st : Stable K) :
    ∃ g, Above f g ∧ ∀ {h}, Above g h → keep K h g := by
  induction K generalizing e f with
  | nil =>
    obtain ⟨y,hy,u⟩ := p.2
    exact ⟨f,Above.refl hy u,fun _ _ m => by simp at m⟩
  | cons t K ih =>
    have st' : Stable K := fun _ m => st _ (List.mem_cons_of_mem _ m)
    by_cases a : ∃ g, Above f g ∧ t.holds g
    · obtain ⟨g,q,v⟩ := a
      obtain ⟨h,r,b⟩ := ih q st'
      refine ⟨h,q.trans r,?_⟩
      intro z w u m d
      rcases List.mem_cons.mp m with rfl|n
      · exact r.1 _ (st _ List.mem_cons_self) v
      exact b w u n d
    obtain ⟨g,q,v⟩ := ih p st'
    refine ⟨g,q,?_⟩
    intro z w u m d
    rcases List.mem_cons.mp m with rfl|n
    · exact (a ⟨z,q.trans w,d⟩).elim
    exact v w u n d

def Gain (K : List Test) (e : Seq) : Prop :=
  ∃ t ∈ K, ¬ t.holds e ∧ ∃ g, Above e g ∧ t.holds g

theorem close (h : Compared L x e) (st : Stable L) (mem : barrier T ∈ L)
    (u : Above e f) (v : Above f g) (sk : Stable K)
    (gain : ∀ {w}, Above g w → T w → Gain K w) : ¬ T f := by
  obtain ⟨y,t,b⟩ := maximize v sk
  have safe : Safe T y := by
    intro z q a
    obtain ⟨k,m,n,w,r,c⟩ := gain (t.trans q) a
    exact n (q.1.keep sk _ m (b (q.trans r) _ m c))
  obtain ⟨a,ha,ua⟩ := t.2
  have p := u.trans (v.trans t)
  have w := (h.compare ha ua (p.1.keep (stable_tests st))).1
  have se : Safe T e := w (barrier T) (by simp [tests,mem]) safe
  exact se u

variable {U D : ℕ}

def Lower (U D : ℕ) (e : Seq) : Prop :=
  Bounded e ∧ ∃ C, ∀ n, (U+D)*n ≤ U*date e n+C

theorem Lower.transfer (h : Lower U D e) (b : Bounded f) (v : Drift e f) :
    Lower U D f := by
  obtain ⟨_,C,c⟩ := h
  obtain ⟨B,w⟩ := v
  refine ⟨b,U*B+C,fun n => (c n).trans ?_⟩
  rw [← Nat.add_assoc,← Nat.mul_add]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left U (w n).1) C

def lowerTest (U D : ℕ) : Test where
  holds := Lower U D
  tail := by
    intro e h i
    obtain ⟨B,b⟩ := h.1
    exact h.transfer ⟨B,fun n => b (i+n)⟩ (drift_shift h.1 i)
  signed := fun s h => h.transfer (output_bounded s h.1) (drift_signed s h.1)

theorem lower_stable (U D : ℕ) : Prefix (lowerTest U D) := by
  intro e a j
  change Lower U D e at a
  have b := bounded_cons a.1 j
  have v : Drift (cons j e) e := by
    have r := drift_shift b 1
    rwa [show (fun n => cons j e (1+n))=e by
      funext n
      rw [Nat.add_comm]
      rfl] at r
  exact a.transfer b v.symm

theorem Lower.retain (h : Lower U D e) (p : Preserve e f) : Lower U D f :=
  p (lowerTest U D) (lower_stable U D) h

#print axioms barrier_stable
#print axioms maximize
#print axioms close
#print axioms Lower.retain

end CollatzConjecture.HLScopeTerminal
