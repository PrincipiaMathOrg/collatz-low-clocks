import Collatz.Ledger.HLJointEscape
import Collatz.Ledger.HLFlatPrimitive
import Collatz.Ledger.HLScopeTileBarrier
import Collatz.Ledger.HLRestartSmooth

/-!
# A common priority for long runs ending in 2

When a bounded escaping visitor has this property, prefer it. It is
aperiodic on parity alone and admits only signed shifts. If no such
visitor exists, use the previous joint selection.
-/

namespace CollatzConjecture.HLTwosPriority

open HLScopeLift HLScopeFilter HLScopeRange HLPriority HLRestartPrice HLBlockRestart
open HLGridBound HLPrimePacket HLForcedReset HLRestartAffine
open HLRestartMachine HLScopeTerminal HLRestartDyadic
open HLFlatPrimitive (Twos)

variable {x y e f g m s : Seq} {K k a b r C z i q t : ℕ} {L : List Test} {D : ℕ → ℤ}

theorem good (h : Twos e) : Good k e := by
  apply mono (k:=0) _ (Nat.zero_le _)
  have ne {i j : ℕ} (lt : i < j)
      (p : ∀ n, e (i+n)%2=e (j+n)%2) : False := by
    obtain ⟨n,_,u,v⟩ := h j
    have w := p n
    rw [Nat.add_comm j n,v,Nat.add_comm i n,u _ (by omega) (by omega)] at w
    contradiction
  intro i j eq
  exact le_antisymm (le_of_not_gt fun lt => ne lt (fun n => (eq n).symm))
    (le_of_not_gt fun lt => ne lt eq)

theorem not_packet (h : Twos e) (u : Packet e) : False := by
  obtain ⟨i,_,p,_⟩ := h 3
  let k := (i+1)/2
  have q := u k
  rw [p _ (by unfold k; omega) (by unfold k; omega),
    p _ (by unfold k; omega) (by unfold k; omega)] at q
  omega

theorem not_mixed (h : Twos e) (u : Concatenation HLRestartMixed.Block e) : False := by
  obtain ⟨q,f,r⟩ := HLRestartMixed.path u
  obtain ⟨i,_,_,t⟩ := h.tail 3 1
  have y : drop e 3 (i+1)=1 ∨ drop e 3 (i+1)=5 :=
    HLRestartMixed.inputs _ _ (r (i+1))
  change drop e 3 (i+1)=2 at t
  omega

def preferred : Test :=
  HLFlatPrimitive.gate Bounded (by
    rintro e ⟨B,a⟩ i
    exact ⟨B,fun j => a (i+j)⟩)

theorem pref_stable : Prefix preferred :=
  fun h i => ⟨h.1.cons i,HLScopeAdaptive.bounded_cons h.2 i⟩

open Classical in
noncomputable def test (K : ℕ) : Test :=
  if Available preferred.holds then preferred else HLJointRestart.test K

theorem test_stable (K : ℕ) : Prefix (test K) := by
  unfold test
  split
  · exact pref_stable
  exact HLJointRestart.stable K

theorem survives (h : Preferred (test K) L m g)
    (p : test K ∈ L) (le : 2 ≤ K)
    (hy : Marks y f) (v : HasUnboundedOrbit (y 0)) (w : keep (tests L) g f) :
    HLJointEscape.Survivor K y f := by
  unfold test at h p
  split at h
  next av =>
    simp only [av, ↓reduceIte] at p
    obtain ⟨t,b⟩ : Twos f ∧ Bounded f :=
      w preferred (by simp [tests,p]) (h.priority av)
    exact ⟨not_packet t,not_mixed t,fun u => (u b).elim,fun _ _ => ⟨b,good t⟩,
      fun u => (u b).elim,fun u => (u b).elim⟩
  next na =>
    simp only [na, ↓reduceIte] at p
    exact HLJointEscape.survives h p le hy v w

theorem forced (h : Preferred (test K) L m g)
    (p : test K ∈ L) (w : keep (tests L) g e)
    (av : Available preferred.holds) : Twos e := by
  unfold test at h p
  simp only [av, ↓reduceIte] at h p
  exact (w preferred (by simp [tests,p]) (h.priority av)).1

theorem bounded (b₁ : Bounded e) (p : Path e f s D a b r C) : Bounded f := by
  obtain ⟨B,u⟩ := b₁
  refine ⟨B+C,fun i => ?_⟩
  have t := u i
  have y := p.lag (i+1)
  have z := p.clock i
  omega

theorem visitor (h : Preferred (test K) L m g)
    (mem : test K ∈ L) (w : keep (tests L) g e)
    (hx : Marks x e) (u : HasUnboundedOrbit (x 0)) (bd : Bounded e)
    (p : Path e f s D a b r C) (start : At (node a b r s D 0) (x 0) z)
    (hit : Twos f) : Twos e := by
  obtain ⟨y,hy,v,_⟩ := p.visitor hx u start
  exact forced h mem w ⟨y,f,hy,v,hit,bounded bd p⟩

theorem eventual (h : Preferred (test K) L m g)
    (mem : test K ∈ L) (w : keep (tests L) g e)
    (hx : Marks x e) (u : HasUnboundedOrbit (x 0)) (bd : Bounded e)
    (p : Path e f s D a b r C) (bq : b=q*3^t)
    (start : (q:ℤ) ∣ (a:ℤ)*2^r*x 0+D 0)
    (hit : Twos f) : Twos e := by
  obtain ⟨i,z,c⟩ := HLRestartSmooth.opening p hx u bq start
  have bd' : Bounded (drop e i) := by
    obtain ⟨B,a⟩ := bd
    exact ⟨B,fun j => a (i+j)⟩
  exact HLFlatPrimitive.Twos.pre (j:=i) (visitor h mem (w.trans (keep_tail _ _ i))
    (HLScopeCommon.shift hx i) (HLScopeCommon.unb_shift hx u i) bd'
    (HLRestartSmooth.tail p i) (z:=z) c (hit.tail i))

#print axioms good
#print axioms not_packet
#print axioms not_mixed
#print axioms test_stable
#print axioms survives
#print axioms forced
#print axioms bounded
#print axioms visitor
#print axioms eventual

end CollatzConjecture.HLTwosPriority
