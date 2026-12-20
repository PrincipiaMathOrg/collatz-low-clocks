import Collatz.Ledger.HLDelayLevels
import Collatz.Ledger.HLRestartMixed

/-!
# A shared preferred witness for arbitrary pauses and finite decoders

A finite affine machine has bounded output gaps. Grant its residue test
priority among bounded escapes. If no such test is attainable the
adaptive delay rule still selects an unbounded witness. This gives
both exclusions simultaneously and keeps the packet transfer.
-/

namespace CollatzConjecture.HLJointRestart

open HLScopeFilter HLScopeRange HLPriority HLRestartPrice HLBlockRestart
open HLGridBound HLPrimePacket HLForcedReset HLRestartAffine
open HLRestartDyadic HLRestartMachine HLRestartPairs HLRestartDecode

variable {x y e f g m : Seq} {k K n l r s : ℕ} {L : List Test}

def Obtains (k : ℕ) := Available (fun f => Bounded f ∧ Good k f)

def Restricted (e : Seq) : Prop := ∀ k, Obtains k → Bounded e ∧ Good k e

noncomputable def test (K : ℕ) : Test where
  holds e := (HLDelayLevels.test (HLDelayLevels.rule K)).holds e ∧ Restricted e
  tail := by
    intro e h i
    refine ⟨(HLDelayLevels.test _).tail h.1 i,?_⟩
    intro k u
    obtain ⟨⟨B,a⟩,t⟩ := h.2 k u
    obtain ⟨p,hp,two,w⟩ := level k
    let : Fact p.Prime := ⟨hp⟩
    exact ⟨⟨B,fun j => a (i+j)⟩,(w _).mp (HLResidue.tail ((w _).mpr t) i)⟩
  signed := by
    intro x e u v d D w q h
    refine ⟨(HLDelayLevels.test _).signed q h.1,?_⟩
    intro k z
    obtain ⟨a,t⟩ := h.2 k z
    obtain ⟨p,hp,two,r⟩ := level k
    let : Fact p.Prime := ⟨hp⟩
    exact ⟨output_bounded q a,(r _).mp (HLResidue.transfer two q ((r _).mpr t))⟩

theorem stable (K : ℕ) : Prefix (test K) := by
  intro e h i
  refine ⟨HLDelayLevels.stable _ h.1 i,?_⟩
  intro k u
  obtain ⟨b,t⟩ := h.2 k u
  obtain ⟨p,hp,two,r⟩ := level k
  let : Fact p.Prime := ⟨hp⟩
  exact ⟨HLScopeAdaptive.bounded_cons b i,(r _).mp (HLResidue.stable two ((r _).mpr t) i)⟩

theorem accepts (K : ℕ) : Accepts (test K) := by
  apply of_shape
  intro y f b hy u a
  have q : Bounded f := by
    refine ⟨3,?_⟩
    intro i
    rcases Nat.even_or_odd i with ⟨j,h⟩|⟨j,h⟩
    · rw [show i=2*j by omega,a.first]
      decide
    rw [show i=2*j+1 by omega,a.second]
    have := a.bit (j+1)
    omega
  refine ⟨Or.inl q,fun k _ => ?_⟩
  obtain ⟨p,hp,two,r⟩ := level k
  let : Fact p.Prime := ⟨hp⟩
  exact ⟨q,(r _).mp (a.prime hy u two)⟩

theorem available (K : ℕ) (hx : Marks x e) (u : HasUnboundedOrbit (x 0)) :
    Available (test K).holds := by
  classical
  by_cases p : ∃ k, Obtains k
  · obtain ⟨y,f,hy,v,q,t⟩ := Nat.find_spec p
    exact ⟨y,f,hy,v,Or.inl q,fun k a => ⟨q,mono t (Nat.find_min' p a)⟩⟩
  obtain ⟨y,f,hy,v,t⟩ := HLDelayLevels.available (HLDelayLevels.rule K) hx u
  exact ⟨y,f,hy,v,t,fun k a => absurd ⟨k,a⟩ p⟩

theorem retained (h : Preferred (test K) L x e) (mem : test K ∈ L)
    (v : keep (tests L) e f) : (test K).holds f :=
  v (test K) (by simp [tests,mem]) (h.priority (available K h.min.marks h.min.escapes))

theorem optimal (h : Preferred (test K) L x e) (mem : test K ∈ L)
    (v : keep (tests L) e f) (q : ¬Bounded f) :
    HLDelayLevels.Optimal (HLDelayLevels.rule K) f :=
  (retained h mem v).1.resolve_left q

#print axioms stable
#print axioms accepts
#print axioms available
#print axioms optimal

section FiniteMachines

variable {Q : Type} [Finite Q] {D : Machine Q} {q : ℕ → Q} {R : List (Q × Q)}

omit [Finite Q] in
private theorem le_sum {v : Row Q} {a : List (Row Q)} (h : v ∈ a) :
    v.output ≤ (a.map Row.output).sum := by
  induction a with
  | nil => simp at h
  | cons w t ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl|a
    · exact Nat.le_add_right _ _
    exact (ih a).trans (Nat.le_add_left _ _)

theorem run_bounded (w : Run D q e f) : Bounded f := by
  classical
  let : Fintype Q := Fintype.ofFinite Q
  let t (i : Q) := ((D.rows i).map Row.output).sum
  exact ⟨Finset.univ.sup t,fun i =>
    (le_sum (w i)).trans (Finset.le_sup (f:=t) (Finset.mem_univ (q i)))⟩

theorem attain (d : Decode q e (fun i => f i % 2^(k+1))) (v : Valid D l)
    (a : Run D q e f) (hx : Marks x e) (u : HasUnboundedOrbit (x 0))
    (b : D.denom=2^r*3^s) : Obtains k := by
  obtain ⟨n,y,hy⟩ := v.visitor a hx u b
  have w := HLRestartDecode.free (h:=e) (fun _ _ => HLScopeLift.distinct hx u) d
  have t : Good k (drop f n) := w.tail n
  obtain ⟨B,p⟩ := run_bounded a
  exact ⟨y,drop f n,hy,unbounded hy t,⟨B,fun i => p (n+i)⟩,t⟩

theorem machine (h : Preferred (test K) L m g) (mem : test K ∈ L)
    (w : keep (tests L) g e) (hx : Marks x e) (u : HasUnboundedOrbit (x 0))
    (v : Valid D l) (a : Run D q e f) (b : D.denom=2^r*3^s)
    (d : Decode q e (fun i => f i % 2^(k+1))) : Good k e :=
  ((retained h mem w).2 k (attain d v a hx u b)).2

end FiniteMachines

theorem mixed (h : Preferred (test K) L m g) (mem : test K ∈ L)
    (w : keep (tests L) g e) (hx : Marks x e) (u : HasUnboundedOrbit (x 0))
    (p : Concatenation HLRestartMixed.Block e) : False := by
  obtain ⟨q,f,r⟩ := HLRestartMixed.path p
  have t : Good 1 (drop e 3) := machine h mem (w.trans (keep_tail _ _ 3))
    (HLScopeCommon.shift hx 3) (HLScopeCommon.unb_shift hx u 3) HLRestartMixed.valid
    r HLRestartMixed.factor (HLRestartMixed.separated.decode r)
  have a (i : ℕ) : drop e 3 i=1 ∨ drop e 3 i=5 := HLRestartMixed.inputs _ _ (r i)
  apply Nat.zero_ne_one (t 0 1 ?_)
  intro n
  dsimp only
  rcases a (0+n) with z|z <;> rcases a (1+n) with v|v <;> rw [z,v] <;> decide

#print axioms run_bounded
#print axioms machine
#print axioms mixed

theorem no_words {P : List ℕ → Prop}
    (m₀ : Preferred (test K) L m g) (mem : test K ∈ L)
    (v : keep (tests L) g e) (hx : Marks x e) (u : HasUnboundedOrbit (x 0))
    (un : ¬Bounded e) (h : HLRestartMachine.Concatenation P e) (oa : Odd a) (ob : Odd b)
    (read : ∀ l, P l → HLHighLanguage.Steps a b C (0,0) l (0,0))
    (enter : b ∣ a*x 0)
    (domain : ¬HLClippedClock.Same K b a ∨ ((∃ n, HLDelayLevels.FullFrom e n) ∧ a≠b)) : False := by
  obtain ⟨f,s,D,w,r,p⟩ := HLHighLanguage.path h oa ob read
  obtain ⟨k,q⟩ := enter
  refine HLDelayLevels.no_path (optimal m₀ mem v un) un hx u w (z:=k) ?_ domain
  simp only [At,node,r,p,pow_zero,mul_one,add_zero]
  exact_mod_cast q.symm

theorem eleven (m₀ : Preferred (test K) L m g) (mem : test K ∈ L)
    (v : keep (tests L) g e) (hx : Marks x e) (u : HasUnboundedOrbit (x 0))
    (un : ¬Bounded e) (h : HLRestartMachine.Concatenation HLHighEleven.Block e)
    (le : 2 ≤ K) : False :=
  no_words (a:=11) (b:=1) m₀ mem v hx u un h (by decide) (by decide)
    (fun _ => HLHighEleven.read) (one_dvd _)
    (Or.inl (fun t => (by unfold HLClippedClock.Same; decide : ¬HLClippedClock.Same 2 1 11) (HLDelayLevels.Same_smaller t le)))

#print axioms no_words
#print axioms eleven

end CollatzConjecture.HLJointRestart
