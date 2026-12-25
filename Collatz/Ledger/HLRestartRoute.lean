import Collatz.Ledger.HLRestartSmooth
import Collatz.Ledger.HLHighFollow

/-!
# A primary with separate preferences on bounded and unbounded words

For a bounded word prefer the absence of arbitrarily isolated d
whose centered jump has small part coprime to six. On unbounded
words use the high-follow preference. A bounded path whose odd
scale is sufficiently large cannot end inside the forbidden
isolation class, because of symmetric centered divisibility.
-/

namespace CollatzConjecture.HLRestartRoute

open HLScopeFilter HLScopeRange HLPriority HLRestartPrice HLGridBound HLPrimePacket
open HLForcedReset HLRestartAffine
open HLRestartSpike (Pure)
open HLRestartCenter (core)
open HLHighFollow (Follow)

variable {e f g x y s : Seq} {D : ℕ → ℤ} {M a b r C z d q t : ℕ} {L : List Test}

def absent (M : ℕ) : Test :=
  HLRestartSpike.test (fun d => core.val (2^d-2) ≤ M) (fun _ => False) (fun h _ => h)

theorem unbounded (v : Follow e) : ¬ Bounded e := by
  rintro ⟨B,k⟩
  obtain ⟨i,p,_⟩ := v B
  exact (k i).not_gt p

def test (M : ℕ) : Test where
  holds e := (Bounded e ∧ (absent M).holds e) ∨ Follow e
  tail := by
    rintro e (⟨⟨B,b⟩,v⟩|p) i
    · exact Or.inl ⟨⟨B,fun n => b (i+n)⟩,(absent M).tail v i⟩
    exact Or.inr (p.tail i)
  signed := by
    rintro x e p q d D w z (⟨b,v⟩|h)
    · exact Or.inl ⟨output_bounded z b,(absent M).signed z v⟩
    obtain ⟨i,a⟩ := HLUnboundedGaps.monomial z (unbounded h)
    rw [a]
    exact Or.inr (h.tail i)

theorem stable (M : ℕ) : Prefix (test M) := by
  rintro e (⟨b,h⟩|v) j
  · exact Or.inl ⟨HLScopeAdaptive.bounded_cons b j,fun d t p => h d t p.cons⟩
  exact Or.inr (v.pre _)

theorem accepts (M : ℕ) : Accepts (test M) := by
  apply of_shape
  intro y f b _ _ h
  left
  constructor
  · refine ⟨3,fun i => ?_⟩
    rcases Nat.even_or_odd i with ⟨n,v⟩|⟨n,v⟩
    · rw [show i=2*n by omega,h.first]; decide
    rw [show i=2*n+1 by omega,h.second]
    have := h.bit (n+1)
    omega
  intro k _ v
  obtain ⟨i,_,_,flat⟩ := v.2 5
  have p := flat (2*(i/2)+3) (by omega) (by omega) (by omega)
  have q := flat (2*(i/2)+5) (by omega) (by omega) (by omega)
  let j := i/2+1
  rw [show 2*(i/2)+3=2*j+1 by unfold j; omega,h.second] at p
  rw [show 2*(i/2)+5=2*(j+1)+1 by unfold j; omega,h.second] at q
  have := h.bit j
  omega

theorem outgoing (hx : Marks x e) (hy : Marks y f)
    (p : Path e f s D a b r C)
    (v : ∀ i, At (node a b r s D i) (x i) (y i))
    (lt : M*core.val b < core.val a) : (absent M).holds f := by
  intro d l h
  obtain ⟨w,t⟩ := (HLRestartFlats.contacts p hx hy v).2
  obtain ⟨m,g⟩ := t 0
  have yb : HLRestartCenter.Clears y f (b*2^w) a :=
    ⟨m,fun i q => dvd_trans (dvd_mul_right _ _) (g i q).2⟩
  have bp := p.ob.pos
  have bound := HLRestartCenter.pure_bound hy h HLRestartCenter.core_two
    HLRestartCenter.core_three (b*2^w) a (by positivity) p.oa.pos yb
  rw [core.mul _ _ bp (by positivity),
    HLRestartCenter.trivial_pow HLRestartCenter.core_two (by decide),mul_one] at bound
  exact lt.not_ge (bound.trans (Nat.mul_le_mul_right _ l))

theorem no_bounded (h : Preferred (test M) L x e) (m : test M ∈ L)
    (k : keep (tests L) e f) (hy : Marks y f) (u : HasUnboundedOrbit (y 0))
    (bd : Bounded f) (pure : Pure f d) (size : core.val (2^d-2) ≤ M)
    (lt : M*core.val b < core.val a) (p : Path f g s D a b r C)
    (start : At (node a b r s D 0) (y 0) z) : False := by
  obtain ⟨w,hw,esc,_,v⟩ := p.visitor hy u start
  have bad : ¬ (test M).holds f := by
    rintro (⟨_,no⟩|t)
    · exact no d size pure
    exact unbounded t bd
  have gd : Bounded g := by
    obtain ⟨B,c⟩ := bd
    refine ⟨B+C,fun i => ?_⟩
    have := c i
    have := p.clock i
    have := p.lag (i+1)
    omega
  exact h.impossible m k bad ⟨w,g,hw,esc,Or.inl ⟨gd,outgoing hy hw p v lt⟩⟩

theorem no_unbounded (h : Preferred (test M) L x e) (m : test M ∈ L)
    (k : keep (tests L) e f) (hy : Marks y f) (u : HasUnboundedOrbit (y 0))
    (un : ¬ Bounded f) (diff : ¬ (4:ℤ) ∣ (b:ℤ)-a)
    (p : Path f g s D a b 0 C)
    (start : At (node a b 0 s D 0) (y 0) z) : False := by
  obtain ⟨w,hw,esc,_,v⟩ := p.visitor hy u start
  obtain ⟨bad,out⟩ := HLHighFollow.split p hy hw v diff un
  refine h.impossible m k ?_ ⟨w,g,hw,esc,Or.inr out⟩
  rintro (⟨b,_⟩|t)
  · exact un b
  exact bad (Or.inr t)

/-- An unrestricted upper gap, or sufficiently isolated small jumps. -/
def Active (M : ℕ) (e : Seq) : Prop :=
  ¬ Bounded e ∨ ∃ d, core.val (2^d-2) ≤ M ∧ Pure e d

theorem no_kept (h : Preferred (test M) L x e) (m : test M ∈ L)
    (k : keep (tests L) e f) (hy : Marks y f) (u : HasUnboundedOrbit (y 0))
    (v : Active M f) (lt : M*core.val b < core.val a)
    (diff : ¬ (4:ℤ) ∣ (b:ℤ)-a) (p : Path f g s D a b 0 C)
    (bq : b=q*3^t) (start : (q:ℤ) ∣ (a:ℤ)*2^0*y 0+D 0) : False := by
  obtain ⟨i,z,w⟩ := HLRestartSmooth.opening p hy u bq start
  have hx := HLScopeCommon.shift hy i
  have un := HLScopeCommon.unb_shift hy u i
  have j := k.trans (keep_tail _ _ i)
  have path := HLRestartSmooth.tail p i
  by_cases bd : Bounded f
  · obtain ⟨d,r,l⟩ := v.resolve_left (not_not.mpr bd)
    obtain ⟨B,c⟩ := bd
    exact no_bounded h m j hx un ⟨B,fun n => c (i+n)⟩ (l.tail i) r lt path (z:=z) w
  exact no_unbounded h m j hx un (fun g => bd (HLScopeAdaptive.shift_back g))
    diff path (z:=z) w

#print axioms stable
#print axioms accepts
#print axioms outgoing
#print axioms no_bounded
#print axioms no_unbounded
#print axioms no_kept

end CollatzConjecture.HLRestartRoute
