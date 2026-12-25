import Collatz.Ledger.HLImpulseLight

/-!
# A single affine replacement along an entirely arbitrary sequence of pauses
-/

namespace CollatzConjecture.HLImpulse

open HLScopeTwoRoot (F two)
open HLScopeFilter HLPriority HLGridBound HLBlockRestart HLRestartAffine
open HLPrimePacket HLRestartPrice HLRestartDyadic
open HLScopeField (Light)

variable {z : F} {e f x p c w v : Seq} {j n a b r t : ℕ}

theorem Train.cut (h : Train w n e c p) (g : Train v n f c p)
    (q : Cut (center a b) w v n) (i : ℕ) : Cut (center a b) e f (c i) := by
  induction i with
  | zero => rw [h.start]; exact ⟨rfl,by simp [date,offset]⟩
  | succ i ih =>
    rw [h.len]
    apply ih.join
    have lw := HLRestartPalette.congruent (e:=drop e (c i)) (f:=w) (n:=n)
      (fun j l => by rw [drop,h.read i j (by omega),ite_eq_left l])
    have lv := HLRestartPalette.congruent (e:=drop f (c i)) (f:=v) (n:=n)
      (fun j l => by rw [drop,g.read i j (by omega),ite_eq_left l])
    have core : Cut (center a b) (drop e (c i)) (drop f (c i)) n := by
      constructor
      · exact lv.1.trans (q.time.trans lw.1.symm)
      rw [lw.1,lw.2,lv.2]
      exact q.scale
    apply core.join
    obtain ⟨s,m⟩ := HLRestartMove.zeros (e:=drop (drop e (c i)) n) (n:=p i)
      (fun j l => by simp only [drop]; rw [h.read i (n+j) (by omega),
        ite_eq_right (by omega)])
    obtain ⟨d,k⟩ := HLRestartMove.zeros (e:=drop (drop f (c i)) n) (n:=p i)
      (fun j l => by simp only [drop]; rw [g.read i (n+j) (by omega),
        ite_eq_right (by omega)])
    rw [center_cut]
    exact ⟨d.trans s.symm,by rw [m,k]; ring⟩

theorem Train.visitor (h : Train w n e c p) (hx : Marks x e) (u : HasUnboundedOrbit (x 0))
    (g : Train v n f c p) (q : Cut (center a (2^r*3^t)) w v n)
    (hp : 0 < a) (pv : ∀ i<n, 0 < v i) :
    ∃ i y, Marks y (drop f i) ∧ HasUnboundedOrbit (y 0) := by
  have pos (i : ℕ) : 0<f i := by
    rcases g.read_at i with a|⟨j,l,b⟩
    · omega
    rw [b]
    exact pv j l
  obtain ⟨i,d,a₀,co⟩ := HLRestartTouch.opening hx u
    (A:=center a (2^r*3^t)) (r:=r) (t:=t) hp rfl
    (fun k => ⟨c k,h.inc.id_le _,h.cut g q k⟩)
  obtain ⟨y,hy,esc,_⟩ := Cut.visitor (HLScopeCommon.shift hx i)
    (HLScopeCommon.unb_shift hx u i) (f:=drop f i) (fun j => pos (i+j))
    hp (by change 0 < 2^r*3^t; positivity) a₀ co
  exact ⟨i,y,hy,esc⟩

theorem good (hx : Marks x e) (u : HasUnboundedOrbit (x 0)) (b : ∀ i, e i ≤ 2) :
    Good 0 e := by
  intro i j q
  apply HLScopeLift.distinct hx u
  intro n
  have eq := q n
  dsimp only at eq
  norm_num at eq
  have := b (i+n)
  have := b (j+n)
  have := hx.pos (i+n)
  have := hx.pos (j+n)
  omega

/-- The mark and aperiodicity of the gap parities. -/
def gate (z : F) : Test where
  holds e := Light (2*z) e ∧ Good 0 e
  tail := by
    intro e h i
    exact ⟨(fieldTest (2*z)).tail h.1 i,three.mp (HLResidue.tail (three.mpr h.2) i)⟩
  signed := by
    intro x e u v d D w q h
    exact ⟨(fieldTest (2*z)).signed q h.1,three.mp (HLResidue.transfer two3 q (three.mpr h.2))⟩

theorem gate_stable (nz : z≠0) : Prefix (gate z) :=
  fun h i => ⟨field_prefix (mul_ne_zero two_ne_zero nz) h.1 i,
    three.mp (HLResidue.stable two3 (three.mpr h.2) i)⟩

theorem Train.available (h : Train w n e c p) (hx : Marks x e) (u : HasUnboundedOrbit (x 0))
    (q : Cut (center a (2^r*3^t)) w v n)
    (hp : 0 < a) (pv : ∀ i<n, 0 < v i ∧ v i ≤ 2)
    (nz : z ≠ 0) (s : ‖z‖<1) (root : mass z v 0 n=0) : Available (gate z).holds := by
  obtain ⟨f,g⟩ := h.toLayout.insert v
  obtain ⟨i,y,hy,esc⟩ := h.visitor hx u g q hp (fun j l => (pv j l).1)
  refine ⟨y,drop f i,hy,esc,(fieldTest (2*z)).tail (g.light root nz s) i,
    good hy esc (fun j => ?_)⟩
  change f (i+j) ≤ 2
  rcases g.read_at (i+j) with d|⟨k,l,w⟩
  · omega
  rw [w]
  exact (pv k l).2

#print axioms Train.cut
#print axioms Train.visitor
#print axioms good
#print axioms gate_stable
#print axioms Train.available

/-- One priority for an arbitrary menu of possible responses. -/
structure Zone (z : F) : Prop where
  nz : z ≠ 0
  sm : ‖z‖ < 1
  diff : ‖z‖^2 ≠ 1/2

def menu (Q : F → Prop) : Test where
  holds e := ∃ z, Q z ∧ Zone z ∧ (gate z).holds e
  tail := by
    rintro e ⟨z,q,u,h⟩ i
    exact ⟨z,q,u,(gate z).tail h i⟩
  signed := by
    rintro x e a b d D y s ⟨z,q,u,h⟩
    exact ⟨z,q,u,(gate z).signed s h⟩

theorem menu_stable (Q : F → Prop) : Prefix (menu Q) := by
  rintro e ⟨z,q,u,h⟩ i
  exact ⟨z,q,u,gate_stable u.nz h i⟩

variable {Q : F → Prop} {L : List Test} {m g : Seq}

structure Swap (Q : F → Prop) (w : Seq) (n : ℕ) : Prop where
  input : ∀ z, Q z → Zone z → mass z w 0 n ≠ 0 ∧ 1 < ‖scale z w 0 n‖
  output : ∃ v a r t z, Q z ∧ Zone z ∧ mass z v 0 n = 0 ∧
    (∀ i<n, 0 < v i ∧ v i ≤ 2) ∧ 0 < a ∧ Cut (center a (2^r*3^t)) w v n

theorem Swap.gain (s : Swap Q w n) (h : Train w n e c p) (hx : Marks x e)
    (u : HasUnboundedOrbit (x 0)) :
    ¬ (menu Q).holds e ∧ Available (menu Q).holds := by
  constructor
  · rintro ⟨z,o,q,g⟩
    obtain ⟨a,b⟩ := s.input z o q
    exact h.expand hx u q.nz q.sm a b g.1
  obtain ⟨v,a,r,t,z,o,q,m,pv,l,k⟩ := s.output
  obtain ⟨y,f,hy,yu,g⟩ := h.available hx u k l pv q.nz q.sm m
  exact ⟨y,f,hy,yu,z,o,q,g⟩

theorem Swap.no_kept (s : Swap Q w n) (h : Preferred (menu Q) L m g)
    (mem : menu Q ∈ L) (r : keep (tests L) g e) (hx : Marks x e)
    (u : HasUnboundedOrbit (x 0)) (v : Train w n e c p) : False :=
  h.impossible mem r (s.gain v hx u).1 (s.gain v hx u).2

theorem Swap.no_tail (s : Swap Q w n) (h : Preferred (menu Q) L x e)
    (mem : menu Q ∈ L) (j : ℕ) : ¬ Train w n (drop e j) c p :=
  s.no_kept h mem (keep_tail _ _ j) (HLScopeCommon.shift h.min.marks j)
    (HLScopeCommon.unb_shift h.min.marks h.min.escapes j)

#print axioms menu_stable
#print axioms Swap.gain
#print axioms Swap.no_kept
#print axioms Swap.no_tail

end CollatzConjecture.HLImpulse
