import Collatz.Ledger.HLLeftFork
import Collatz.Ledger.HLImpulseCombined

/-!
# A single preference for two directions of a change of gap

For bounded lengths of one-runs use nonunique predecessors of equal
parity. For unbounded lengths choose a long run ending in 2 with
a prescribed right buffer, together with late gaps above 2.
-/

namespace CollatzConjecture.HLForkGate

open HLScopeFilter HLScopeLagScore HLScopeRange HLPriority HLRestartPrice
open HLScopeLift HLPrimePacket HLForcedReset HLRestartMachine HLScopeTerminal
open HLLeftFork (Fork)
open HLResidue (Aperiodic)
open HLRestartSpike (Ones)
open HLRestartDyadic (Good)
open HLRestartPads (Pad)
open HLFlatPrimitive (Twos)
open HLImpulse (Avoid)

variable {e f x w s : Seq} {p q : Terms} {D d i H K n m : ℕ}

def Short (e : Seq) := ∃ k, ∀ i, ¬ Ones e i k

def Big (e : Seq) := ∀ n, ∃ i, n ≤ i ∧ 2 < e i

theorem Short.tail (h : Short e) (k : ℕ) : Short (fun i => e (k+i)) := by
  obtain ⟨r,t⟩ := h
  refine ⟨r,fun i u => t (k+i) ?_⟩
  intro j a b
  have v := u (j-k) (by omega) (by omega)
  dsimp only at v
  rwa [Nat.add_sub_of_le (by omega : k ≤ j)] at v

theorem Short.pre (h : Short e) (k : ℕ) : Short (cons k e) := by
  obtain ⟨r,t⟩ := h
  refine ⟨r+1,fun i u => t i ?_⟩
  exact fun j a b => u (j+1) (by omega) (by omega)

theorem Short.transfer (h : Short e) (hx : Marks x e) (dr : HLScopeAdaptive.Drift e f) :
    Short f := by
  obtain ⟨B,b⟩ := dr
  obtain ⟨k,p⟩ := h
  refine ⟨(2*B+1)*k,?_⟩
  intro a w
  obtain ⟨j,_,_,g⟩ := HLRestartSpike.quiet hx b w
  exact p j g

theorem Short.twos (h : Short e) (t : Twos e) : False := by
  obtain ⟨k,p⟩ := h
  obtain ⟨a,_,v,_⟩ := t k
  exact p a v

theorem Big.tail (h : Big e) (k : ℕ) : Big (fun i => e (k+i)) := by
  intro n
  obtain ⟨i,a,b⟩ := h (k+n)
  exact ⟨i-k,by omega,by dsimp only; rwa [Nat.add_sub_of_le (by omega : k ≤ i)]⟩

theorem Big.pre (h : Big e) (k : ℕ) : Big (cons k e) := by
  intro n
  obtain ⟨i,l,t⟩ := h n
  exact ⟨i+1,by omega,t⟩

def Wins (H : ℕ) (e : Seq) := Bounded e ∧
  ((Short e ∧ Aperiodic 3 e ∧ Fork 3 e) ∨ (Pad (H-1) e ∧ Big e))

theorem Wins.tail (h : Wins H e) (k : ℕ) : Wins H (fun i => e (k+i)) := by
  obtain ⟨⟨B,b⟩,h⟩ := h
  refine ⟨⟨B,fun n => b (k+n)⟩,?_⟩
  rcases h with ⟨s,a,f⟩|⟨p,v⟩
  · exact Or.inl ⟨s.tail k,HLResidue.tail a k,f.tail k⟩
  exact Or.inr ⟨p.tail k,v.tail k⟩

theorem Wins.signed (h : Wins H e) (u : Schedule x e p q d D w) :
    Wins H (fun i => w (i+1)-w i) := by
  have two := HLPrimePacket.two3
  rcases h with ⟨b,⟨s,a,f⟩|⟨p,v⟩⟩
  · exact ⟨output_bounded u b,Or.inl
      ⟨s.transfer u.marks (HLScopeAdaptive.drift_signed u b),HLResidue.transfer two u a,
        f.signed two u a⟩⟩
  obtain ⟨k,t⟩ := p.twos.shift u
  rw [t]
  exact Wins.tail ⟨b,Or.inr ⟨p,v⟩⟩ k

def gate (H : ℕ) : Test where
  holds := Wins H
  tail := fun h => h.tail
  signed := fun s h => h.signed s

theorem stable (H : ℕ) : Prefix (gate H) := by
  rintro e ⟨b,w⟩ i
  refine ⟨HLScopeAdaptive.bounded_cons b i,?_⟩
  rcases w with ⟨s,a,f⟩|⟨p,v⟩
  · exact Or.inl ⟨s.pre i,HLResidue.stable HLPrimePacket.two3 a i,f.cons i⟩
  exact Or.inr ⟨p.pre i,v.pre i⟩

theorem Wins.big (h : Wins H e) (hx : Marks x e) : Big e := by
  rcases h.2 with ⟨_,_,g⟩|⟨_,v⟩
  · exact g.big hx.pos
  exact v

theorem Wins.good (h : Wins H e) : Good 0 e := by
  rcases h.2 with ⟨_,a,_⟩|⟨p,_⟩
  · exact HLRestartDyadic.three.mp a
  exact HLTwosPriority.good p.twos

#print axioms Short.transfer
#print axioms Wins.tail
#print axioms Wins.signed
#print axioms stable
#print axioms Wins.big
#print axioms Wins.good

theorem Wins.packet (h : Wins H e) (hx : Marks x e) (p : Packet e) : False := by
  obtain ⟨i,_,a⟩ := h.big hx 0
  rcases Nat.even_or_odd i with ⟨k,t⟩|⟨k,t⟩
  · rw [show i=2*k by omega] at a
    have := hx.pos (2*k+1)
    have := p k
    omega
  rw [show i=2*k+1 by omega] at a
  have := hx.pos (2*k)
  have := p k
  omega

theorem Wins.mixed (h : Wins H e) (p : Concatenation HLRestartMixed.Block e) : False := by
  obtain ⟨q,f,r⟩ := HLRestartMixed.path p
  have t := h.good.tail 3
  have a (i : ℕ) : e (3+i)=1 ∨ e (3+i)=5 := HLRestartMixed.inputs _ _ (r i)
  apply Nat.zero_ne_one (t 0 1 ?_)
  intro n
  dsimp only
  rcases a (0+n) with z|z <;> rcases a (1+n) with v|v <;> rw [z,v] <;> decide

theorem Wins.kept (h : Wins H e) (hx : Marks x e) (K : ℕ) : HLLevelEscape.Kept K x e := by
  have b := h.1
  refine ⟨⟨h.packet hx,h.mixed,fun v => (v b).elim,
    fun k _ => ⟨b,HLRestartDyadic.mono h.good (Nat.zero_le k)⟩,
    fun v => (v b).elim,fun v => (v b).elim⟩,?_,?_⟩
  · intro a c
    have y := a.resolve_left (not_not.mpr b)
    rcases h.2 with ⟨⟨k,u⟩,_⟩|⟨p,_⟩
    · obtain ⟨l,R,_,len,t,_⟩ := y k
      exact u l (fun j lo hi => t j lo (by omega))
    obtain ⟨f,s,D,t',_,_,z,l⟩ := HLFlatLevels.path (a:=11) (b:=1) c (by decide) (by decide)
      (fun _ => HLLevelEleven.read)
    exact l.absent p.twos
  intro _ s D a q r C f d t v _ _ y
  rcases h.2 with ⟨u,_⟩|⟨p,_⟩
  · have dr : HLScopeAdaptive.Drift e f := by
      refine ⟨C,fun i => ?_⟩
      have := v.total_time i
      have := v.lag 0
      have := v.lag i
      omega
    exact ((u.transfer hx dr).twos y).elim
  exact p.twos

#print axioms Wins.packet
#print axioms Wins.mixed
#print axioms Wins.kept

theorem Short.avoid (h : Short e) (H : ℕ) : Avoid H e := by
  obtain ⟨k,t⟩ := h
  intro w n j _ _ _ _ _
  refine ⟨k,?_⟩
  rintro i ⟨c,p,u,v⟩
  apply t (i+(c 0+(1+n)))
  intro a l b
  have f := u.quiet (i:=0) (k:=a-i) (by omega) (by rw [u.len]; have := v 0; omega)
  rwa [HLGridBound.drop,Nat.add_sub_of_le (by omega : i ≤ a)] at f

theorem avoid_pad (v : Pad (H-1) e) : Avoid H e := by
  intro w n j pw a b l d
  have q := d j l b
  rw [HLImpulse.ex_zero pw a] at q
  simp only [Nat.zero_add,Nat.mul_one] at q
  refine ⟨0,?_⟩
  rintro i ⟨c,p,u,_⟩
  obtain ⟨k,_,o,t,z⟩ := v.tail i (1+n)
  obtain ⟨m,g,r⟩ := u.toLayout.locate (k+(1+n))
  have lt : k+(1+n)<c m+(1+n) := by
    by_contra! no
    have := u.quiet no r
    omega
  have eq : c m=k+(1+n) := by
    by_contra ne
    have f := o (c m) (by omega) (by omega)
    rw [u.first (by omega) (by simp [HLRestartMove.tile])] at f
    omega
  have t₀ := u.read m (1+j) (by omega)
  rw [ite_eq_left (by omega),HLRestartMove.tile,ite_eq_right (by omega),
    Nat.add_sub_cancel_left,z _ (by omega) (by omega)] at t₀
  omega

theorem Wins.avoid (h : Wins H e) : Avoid H e := by
  rcases h.2 with ⟨s,_⟩|⟨v,_⟩
  · exact s.avoid H
  exact avoid_pad v

#print axioms Short.avoid
#print axioms avoid_pad
#print axioms Wins.avoid

end CollatzConjecture.HLForkGate
