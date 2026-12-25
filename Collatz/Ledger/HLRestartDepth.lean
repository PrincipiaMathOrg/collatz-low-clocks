import Collatz.Ledger.HLRestartPadic
import Collatz.Ledger.HLRestartSmooth
import Collatz.Ledger.HLJointEscape

/-!
# One preferred scale at deep unit runs

Among bounded escapes aperiodic modulo both 3 and l, maximize the
power of l dividing centered marks in deep flat runs up to M.
Any escape satisfying this stronger priority already satisfies
the joint restart test, so no bounded or unbounded test is lost.
-/

namespace CollatzConjecture.HLRestartDepth

open HLScopeFilter HLScopeRange HLPriority HLRestartPrice HLGridBound
open HLPrimePacket
open HLRestartCenter (Clears)
open HLResidue (Aperiodic)
open HLForcedReset HLRestartAffine

variable {x y e f g s : Seq} {M K k j a b r q t C : ℕ} {D : ℕ → ℤ} {L : List Test}

def Centered (n : ℕ) (e : Seq) : Prop :=
  ∀ i y, Marks y (drop e i) → Clears y (drop e i) 1 n

theorem centered (hx : Marks x e) (c : Clears x e 1 k) : Centered k e := by
  intro i y hy
  rw [HLMarkMinimum.unique hy (HLScopeCommon.shift hx i)]
  exact c.tail i

theorem Centered.tail (c : Centered k e) (j : ℕ) : Centered k (drop e j) := by
  intro i
  rw [drop_add]
  exact c _

theorem Centered.pre (c : Centered k e) (j : ℕ) : Centered k (cons j e) := by
  have t (i : ℕ) : drop (cons j e) (i+1)=drop e i := by
    funext k
    rw [drop,show i+1+k=i+k+1 by omega,cons]
    rfl
  intro i
  rcases i with _|i
  · intro x hx
    apply Clears.pre (j:=1)
    have m : Marks (drop x 1) (drop (drop (cons j e) 0) 1) := HLScopeCommon.shift hx 1
    rw [drop_add,t] at m ⊢
    exact c 0 _ m
  rw [t]
  exact c _

def Full (l k : ℕ) (e : Seq) : Prop :=
  Bounded e ∧ Aperiodic 3 e ∧ Aperiodic l e ∧ Centered (l^k) e

variable {l : ℕ}

theorem Full.mono (h : Full l k e) (b : j ≤ k) : Full l j e := by
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro i y hy
  obtain ⟨B,w⟩ := h.2.2.2 i _ hy
  exact ⟨B,fun m t => dvd_trans (pow_dvd_pow _ b) (w m t)⟩

theorem Full.joint (h : Full l k e) (K : ℕ) : (HLJointRestart.test K).holds e :=
  ⟨Or.inl h.1,fun _ _ => ⟨h.1,HLRestartDyadic.mono
    (HLRestartDyadic.three.mp h.2.1) (Nat.zero_le _)⟩⟩

variable [Fact l.Prime] (two : (2:ZMod l) ≠ 0) (co : l.Coprime 3)

noncomputable def test (two : (2:ZMod l) ≠ 0) (co : l.Coprime 3) (K M : ℕ) : Test where
  holds e := (HLJointRestart.test K).holds e ∧ ∀ k ≤ M, Available (Full l k) → Full l k e
  tail := by
    intro e h i
    refine ⟨(HLJointRestart.test _).tail h.1 i,?_⟩
    intro k l u
    obtain ⟨⟨B,v⟩,a,b,c⟩ := h.2 k l u
    exact ⟨⟨B,fun j => v (i+j)⟩,HLResidue.tail a i,HLResidue.tail b i,c.tail i⟩
  signed := by
    intro x e p q d D w s h
    refine ⟨(HLJointRestart.test _).signed s h.1,?_⟩
    intro k v u
    obtain ⟨b,a,r,c⟩ := h.2 k v u
    have esc := HLRestartDecode.unbounded s.marks (HLRestartDyadic.three.mp a)
    have adm := s.admissible (HLScopeCommon.pos_shift s.marks 0) esc
    have cl : Clears x e 1 (l^k) := by
      have z : drop e 0=e := by funext i; simp [drop]
      rw [←z]
      exact c 0 x (z.symm ▸ s.marks)
    exact ⟨output_bounded s b,HLResidue.transfer two3 s a,HLResidue.transfer two s r,
      centered adm.output (HLRestartPadic.transfer two co s esc b r cl)⟩

theorem stable (K M : ℕ) : Prefix (test two co K M) := by
  intro e h i
  refine ⟨HLJointRestart.stable _ h.1 i,?_⟩
  intro k v u
  obtain ⟨b,a,t,c⟩ := h.2 k v u
  exact ⟨HLScopeAdaptive.bounded_cons b i,HLResidue.stable two3 a i,
    HLResidue.stable two t i,c.pre i⟩

include two in
theorem shape (hy : Marks y f) (u : HasUnboundedOrbit (y 0)) {b : Seq} (s : Shape f b)
    (k : ℕ) : Full l k f := by
  refine ⟨⟨3,?_⟩,s.prime hy u two3,s.prime hy u two,centered hy ⟨5,?_⟩⟩
  · intro i
    rcases Nat.even_or_odd i with ⟨n,v⟩|⟨n,v⟩
    · rw [show i=2*n by omega,s.first]; decide
    rw [show i=2*n+1 by omega,s.second]
    have := s.bit (n+1)
    omega
  intro i v
  have p := v.2 (2*(i/2)+1) (by omega) (by omega)
  have q := v.2 (2*(i/2)+3) (by omega) (by omega)
  rw [s.second] at p
  rw [show 2*(i/2)+3=2*(i/2+1)+1 by omega,s.second] at q
  have := s.bit (i/2)
  omega

theorem accepts (K M : ℕ) : Accepts (test two co K M) := by
  apply of_shape
  intro y f b hy u s
  exact ⟨(shape two hy u s 0).joint K,fun k _ _ => shape two hy u s k⟩

theorem available (K M : ℕ) (hx : Marks x e) (u : HasUnboundedOrbit (x 0)) :
    Available (test two co K M).holds := by
  classical
  let P (j : ℕ) := ∃ k ≤ M, Available (Full l k) ∧ M-k=j
  by_cases v : ∃ j, P j
  · obtain ⟨k,b,⟨y,f,hy,w,t⟩,a⟩ := Nat.find_spec v
    refine ⟨y,f,hy,w,t.joint K,?_⟩
    intro n z h
    have := Nat.find_min' v (show P (M-n) from ⟨n,z,h,rfl⟩)
    exact t.mono (by omega)
  obtain ⟨y,f,hy,w,t⟩ := HLJointRestart.available K hx u
  exact ⟨y,f,hy,w,t,fun k b h => absurd ⟨M-k,k,b,h,rfl⟩ v⟩

theorem retained (h : Preferred (test two co K M) L x e) (m : test two co K M ∈ L)
    (j : keep (tests L) e f) : (test two co K M).holds f :=
  j _ (by simp [tests,m]) (h.priority (available two co K M h.min.marks h.min.escapes))

#print axioms centered
#print axioms Centered.pre
#print axioms stable
#print axioms accepts
#print axioms available
#print axioms retained

open HLRestartFlats (Reaches contacts)

include two in
theorem gain (ab : l ∣ a) (cb : l.Coprime b) (v : Reaches y f x e b a)
    (h : Clears x e 1 (l^k)) : Clears y f 1 (l^(k+1)) := by
  obtain ⟨i,p⟩ := h
  obtain ⟨r,g⟩ := v
  obtain ⟨m,u⟩ := g i
  refine ⟨m,fun n z => ?_⟩
  obtain ⟨w,d⟩ := u n z
  have cl := p n w
  rw [one_mul] at cl ⊢
  apply ((cb.mul_right ((HLRestartPadic.coprime two).pow_right r)).pow_left _).dvd_of_dvd_mul_left
  rw [pow_succ']
  exact dvd_trans (mul_dvd_mul ab cl) d

theorem force (h : (test two co K M).holds e)
    (hx : Marks x e) (hy : Marks y f) (u : HasUnboundedOrbit (y 0))
    (bd : Bounded f) (a3 : Aperiodic 3 f) (al : Aperiodic l f)
    (ab : l ∣ a) (cb : l.Coprime b) (v : Reaches y f x e b a)
    (le : k ≤ M) : Clears x e 1 (l^k) := by
  induction k with
  | zero => exact ⟨0,fun _ _ => by simp⟩
  | succ k ih =>
    have c := gain two ab cb v (ih (by omega))
    have t := h.2 _ le ⟨y,f,hy,u,bd,a3,al,centered hy c⟩
    have z : drop e 0=e := by funext i; simp [drop]
    rw [←z]
    exact t.2.2.2 0 x (z.symm ▸ hx)

theorem at_path (h : (test two co K M).holds e)
    (hx : Marks x e) (u : HasUnboundedOrbit (x 0))
    (bd : Bounded e) (a3 : Aperiodic 3 f) (al : Aperiodic l f)
    (ab : l ∣ a) (cb : l.Coprime b) (p : Path e f s D a b r C)
    (bq : b=q*3^t) (start : (q:ℤ) ∣ (a:ℤ)*2^r*x 0+D 0) :
    Clears x e 1 (l^M) := by
  obtain ⟨i,z,w⟩ := HLRestartSmooth.opening p hx u bq start
  have hy := HLScopeCommon.shift hx i
  have un := HLScopeCommon.unb_shift hx u i
  have path := HLRestartSmooth.tail p i
  obtain ⟨y,hm,esc,_,v⟩ := path.visitor hy un (z:=z) w
  have gd : Bounded (drop f i) := by
    obtain ⟨B,c⟩ := bd
    refine ⟨B+C,fun n => ?_⟩
    have := c (i+n)
    have := p.clock (i+n)
    have := p.lag (i+n+1)
    unfold drop
    omega
  have j := (test two co K M).tail h i
  exact (force two co j hy hm esc gd (HLResidue.tail a3 i) (HLResidue.tail al i)
    ab cb (contacts path hy hm v).2 le_rfl).pre

#print axioms gain
#print axioms force
#print axioms at_path

/-- Retain the packet, bounded decoder and unbounded precision
conclusions of HLJointEscape on the very same witness. -/
theorem survives (h : Preferred (test two co K M) L x e) (m : test two co K M ∈ L)
    (le : 2 ≤ K) (hy : Marks y f) (u : HasUnboundedOrbit (y 0))
    (w : keep (tests L) e f) : HLJointEscape.Survivor K y f := by
  have v := (retained two co h m w).1
  have o (un : ¬Bounded f) : HLDelayLevels.Optimal (HLDelayLevels.rule K) f :=
    v.1.resolve_left un
  refine ⟨h.no_kept_packet (accepts two co K M) m hy u w,?_,?_,v.2,o,?_⟩
  · intro g
    obtain ⟨q,j,r⟩ := HLRestartMixed.path g
    have a := HLJointRestart.attain (HLRestartMixed.separated.decode r)
      HLRestartMixed.valid r (HLScopeCommon.shift hy 3) (HLScopeCommon.unb_shift hy u 3)
      HLRestartMixed.factor
    have t : HLRestartDyadic.Good 1 (drop f 3) := (((HLJointRestart.test K).tail v 3).2 1 a).2
    have s (i : ℕ) : drop f 3 i=1 ∨ drop f 3 i=5 := HLRestartMixed.inputs _ _ (r i)
    apply Nat.zero_ne_one (t 0 1 ?_)
    intro n
    dsimp only
    rcases s (0+n) with z|z <;> rcases s (1+n) with b|b <;> rw [z,b] <;> decide
  · intro un g
    obtain ⟨j,s,D,t,r,p⟩ := HLHighLanguage.path (a:=11) (b:=1) g
      (by decide) (by decide) (fun _ => HLHighEleven.read)
    refine HLDelayLevels.no_path (o un) un hy u t (z:=y 0*11) ?_ (.inl ?_)
    · simp [At,node,r,p,mul_comm]
    exact fun z => (by unfold HLClippedClock.Same; decide : ¬ HLClippedClock.Same 2 1 11)
      (HLDelayLevels.Same_smaller z le)
  intro un r s D a b C z t q
  constructor
  · by_contra bad
    exact HLDelayLevels.no_path (o un) un hy u t q (.inl bad)
  intro v
  by_contra bad
  exact HLDelayLevels.no_path (o un) un hy u t q (.inr ⟨v,bad⟩)

#print axioms survives

end CollatzConjecture.HLRestartDepth
