import Collatz.Ledger.HLOscillation

/-!
# Giving the prime tests priority over the gap-pair preference

The visitor from an escaping H,K word has mean duration three per
pair, up to the difference of two bits. Its dates at even marks
therefore reveal those bits over every odd prime field.
-/

namespace CollatzConjecture.HLPrimePacket

open HLScopeFilter HLScopeLift HLPriority HLRestartPrice HLResidue HLAllPrimes

variable {y f b x e : Seq} {l : ℕ} {L : List Test}

structure Shape (f b : Seq) : Prop where
  bit : ∀ i, b i=0 ∨ b i=1
  first : ∀ i, f (2*i)=1
  second : ∀ i, f (2*i+1)=2+b (i+1)-b i

theorem Shape.dates (s : Shape f b) (i : ℕ) :
    date f (2*i)+b 0=3*i+b i := by
  induction i with
  | zero => simp [date]
  | succ i ih =>
    rw [show 2*i.succ=2*i+1+1 by omega,date,date,s.first,s.second]
    have := s.bit i
    omega

theorem Shape.distinct (s : Shape f b) (hy : Marks y f)
    (u : HasUnboundedOrbit (y 0)) : Free b := by
  intro i j eq
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
  apply HLScopeLift.distinct hy u
  intro n
  rcases Nat.even_or_odd n with ⟨k,h⟩|⟨k,h⟩
  · rw [show n=2*k by omega,← Nat.mul_add,← Nat.mul_add,s.first,s.first]
  rw [show n=2*k+1 by omega,← Nat.add_assoc,← Nat.add_assoc (2*j),← Nat.mul_add,
    ← Nat.mul_add,s.second,s.second,Nat.add_assoc i k 1,Nat.add_assoc j k 1,eq,eq]

theorem Shape.prime (s : Shape f b) (hy : Marks y f)
    (u : HasUnboundedOrbit (y 0)) [Fact l.Prime] (two : (2:ZMod l) ≠ 0) :
    Aperiodic l f := by
  let X (n : ℕ) := (2:ZMod l)^date f n
  have no {i j : ℕ} (ij : i<j) (v : ∀ n, X (i+n)=X (j+n)) : False := by
    let d := j-i
    have dp : 0<d := by unfold d; omega
    have rep (a n : ℕ) : X (i+n) = X (i+a*d+n) := by
      induction a with
      | zero => simp
      | succ a ih =>
        rw [Nat.succ_mul]
        have r := v (a*d+n)
        rw [← Nat.add_assoc i (a*d) n] at r
        exact ih.trans (by rwa [show i+(a*d+d)+n=j+(a*d+n) by unfold d; omega])
    let r (a : ℕ) := i+a*d
    obtain ⟨a,c,ne,same⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun a => (2:ZMod l)^(3*r a))
    apply ne
    apply Nat.eq_of_mul_eq_mul_right dp
    apply Nat.add_left_cancel (n:=i)
    apply s.distinct hy u (r a) (r c)
    intro n
    have t (k : ℕ) : X (2*(r k+n)) = X (i+(i+2*n)) := by
      rw [show 2*(r k+n)=i+2*k*d+(i+2*n) by unfold r; ring]
      exact (rep (2*k) _).symm
    have q := congrArg (fun z => z*(2:ZMod l)^b 0) ((t a).trans (t c).symm)
    dsimp only [X] at q
    rw [← pow_add,← pow_add,s.dates,s.dates,pow_add,pow_add _ (3*(r c+n)),
      Nat.mul_add 3 (r a),Nat.mul_add 3 (r c),pow_add _ (3*r a),
      pow_add _ (3*r c),same] at q
    have z := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ two) (pow_ne_zero _ two)) q
    have diff : (2:ZMod l)≠1 := by
      intro h
      have w := add_left_cancel (show (1:ZMod l)+1=1+0 by rw [add_zero,one_add_one_eq_two,h])
      exact one_ne_zero w
    rcases s.bit (r a+n) with a'|a' <;> rcases s.bit (r c+n) with c'|c' <;>
      rw [a',c'] at z ⊢ <;> simp only [pow_zero,pow_one] at z <;>
      first | exact (diff z).elim | exact (diff z.symm).elim
  intro i j v
  exact le_antisymm (le_of_not_gt (fun z => no z (fun n => (v n).symm)))
    (le_of_not_gt (fun z => no z v))

#print axioms Shape.dates
#print axioms Shape.distinct
#print axioms Shape.prime

/-- When an escaping H,K source already passes T, it is enough to
find some escape meeting T and the −2 test together. -/
def Accepts (T : Test) : Prop :=
  ∀ {x e}, Marks x e → HasUnboundedOrbit (x 0) → Packet e → T.holds e →
    Available (fun g => T.holds g ∧ HLScopeRange.Light (-2) g)

def Universal (f : Seq) : Prop :=
  ∀ l : ℕ, l.Prime → (2:ZMod l) ≠ 0 → Aperiodic l f

def allTest : Test where
  holds := Universal
  tail := by
    intro e h i p hp two
    let : Fact p.Prime := ⟨hp⟩
    exact HLResidue.tail (h p hp two) i
  signed := by
    intro x e a c d D w s h p hp two
    let : Fact p.Prime := ⟨hp⟩
    exact HLResidue.transfer two s (h p hp two)

theorem all_stable : Prefix allTest := by
  intro f h k p hp two
  let : Fact p.Prime := ⟨hp⟩
  exact HLResidue.stable two (h p hp two) k

variable {T : Test}

theorem of_shape
    (p : ∀ {y f b}, Marks y f → HasUnboundedOrbit (y 0) → Shape f b → T.holds f) :
    Accepts T := by
  intro x e hx u g _
  obtain ⟨y,f,hy,v,l,b,s,t,w⟩ := HLMinusTwo.visitor_shape hx u g
  exact ⟨y,f,hy,v,p hy v (b:=b) ⟨s,t,w⟩,l⟩

theorem accepts_prime [Fact l.Prime] (two : (2:ZMod l) ≠ 0) :
    Accepts (HLResidue.test two) :=
  of_shape (fun hy u q => q.prime hy u two)

theorem accepts_all : Accepts allTest := by
  apply of_shape
  intro y f b hy u q l hp two
  let : Fact l.Prime := ⟨hp⟩
  exact q.prime hy u two

/-- Give T priority. On that class retain the original first preference.
All comparisons still apply when T belongs to the list. -/
def Eligible (T : Test) (e : Seq) : Prop := Available T.holds → T.holds e

structure Preferred (T : Test) (L : List Test) (x e : Seq) : Prop where
  min : Compared L x e
  priority : Eligible T e
  joint : Available (fun g => Eligible T g ∧ HLScopeRange.Light (-2) g) →
    HLScopeRange.Light (-2) e

theorem choose (m : T ∈ L) {n : ℕ} (hp : 0<n) (hu : HasUnboundedOrbit n) :
    ∃ x e, Preferred T L x e := by
  let B (g : Seq) := Eligible T g ∧ HLScopeRange.Light (-2) g
  let A (g : Seq) := Eligible T g ∧ (Available B → HLScopeRange.Light (-2) g)
  have a : Available A := by
    by_cases p : Available B
    · obtain ⟨x,e,hx,u,c,d⟩ := p
      exact ⟨x,e,hx,u,c,fun _ => d⟩
    by_cases q : Available T.holds
    · obtain ⟨x,e,hx,u,t⟩ := q
      exact ⟨x,e,hx,u,fun _ => t,fun w => (p w).elim⟩
    obtain ⟨x,e,h⟩ := choose_first L hp hu
    exact ⟨x,e,h.marks,h.escapes,fun w => (q w).elim,fun w => (p w).elim⟩
  obtain ⟨x,e,hx,u,c,k⟩ := choose_from (tests L) a
  refine ⟨x,e,⟨hx,u,?_⟩,c.1,c.2⟩
  intro y f hy v r
  apply k hy v _ r
  exact ⟨fun a => r T (by simp [tests,m]) (c.1 a),
    fun b => r (spectral (-2)) List.mem_cons_self (c.2 b)⟩

theorem Preferred.no_kept_packet (h : Preferred T L x e) (a : Accepts T) (m : T ∈ L)
    (hy : Marks y f) (u : HasUnboundedOrbit (y 0))
    (k : keep (tests L) e f) (g : Packet f) : False := by
  have l : HLScopeRange.Light (-2) e := by
    apply h.joint
    by_cases z : Available T.holds
    · obtain ⟨w,p,hw,v,s,t⟩ := a hy u g (k T (by simp [tests,m]) (h.priority z))
      exact ⟨w,p,hw,v,fun _ => s,t⟩
    obtain ⟨w,p,hw,v,t⟩ := HLMinusTwo.visitor_light hy u g
    exact ⟨w,p,hw,v,fun q => (z q).elim,t⟩
  exact HLMinusTwo.packet_heavy hy u g (k (spectral (-2)) List.mem_cons_self l)

theorem Preferred.no_packet (h : Preferred T L x e) (a : Accepts T) (m : T ∈ L)
    (i : ℕ) : ¬ Packet (fun n => e (i+n)) :=
  h.no_kept_packet a m (HLScopeCommon.shift h.min.marks i)
    (HLScopeCommon.unb_shift h.min.marks h.min.escapes i) (keep_tail _ _ i)

theorem Preferred.impossible (h : Preferred T L x e)
    (m : T ∈ L) (k : keep (tests L) e f) (bad : ¬ T.holds f)
    (out : Available T.holds) : False :=
  bad (k T (by simp [tests,m]) (h.priority out))

#print axioms all_stable
#print axioms accepts_prime
#print axioms accepts_all
#print axioms choose
#print axioms Preferred.no_kept_packet
#print axioms Preferred.no_packet
#print axioms Preferred.impossible

/-- Aperiodicity of the date powers is equivalent to aperiodicity
of the successive multiplicative increments. -/
theorem increments [Fact l.Prime] (two : (2:ZMod l) ≠ 0) :
    Aperiodic l f ↔ Free (fun i => (2:ZMod l)^f i) := by
  constructor
  · intro h
    let V (i : ℕ) := (2:ZMod l)^f i
    have no {i j : ℕ} (ij : i<j) (v : ∀ n, V (i+n)=V (j+n)) : False := by
      let d := j-i
      have dp : 0<d := by unfold d; omega
      have rep (a n : ℕ) : V (i+n) = V (i+a*d+n) := by
        induction a with
        | zero => simp
        | succ a ih =>
          rw [Nat.succ_mul]
          have r := v (a*d+n)
          rw [← Nat.add_assoc i (a*d) n] at r
          exact ih.trans (by rwa [show i+(a*d+d)+n=j+(a*d+n) by unfold d; omega])
      obtain ⟨a,b,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite
        (fun a => (2:ZMod l)^date f (i+a*d))
      apply ne
      apply Nat.eq_of_mul_eq_mul_right dp
      apply Nat.add_left_cancel (n:=i)
      apply h
      intro n
      induction n with
      | zero => exact eq
      | succ n ih =>
        dsimp only at ih ⊢
        rw [← Nat.add_assoc,← Nat.add_assoc (i+b*d),date,date,pow_add,pow_add,ih]
        exact congrArg _ ((rep a n).symm.trans (rep b n))
    intro i j v
    exact le_antisymm (le_of_not_gt (fun z => no z (fun n => (v n).symm)))
      (le_of_not_gt (fun z => no z v))
  intro h i j v
  apply h
  intro n
  have a := v n
  have b := v (n+1)
  dsimp only at a b
  rw [← Nat.add_assoc i n 1,← Nat.add_assoc j n 1,date,date,pow_add,pow_add,a] at b
  exact mul_left_cancel₀ (pow_ne_zero _ two) b

theorem two3 : (2:ZMod 3) ≠ 0 := by decide

theorem odd_bad (p : ∀ i, Odd (f i)) : ¬ Aperiodic 3 f := by
  have a (i : ℕ) : (2:ZMod 3)^f i=2 := by
    obtain ⟨k,t⟩ := p i
    rw [t,pow_succ,pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow,one_mul]
  intro h
  exact Nat.zero_ne_one ((increments two3).mp h 0 1 (fun n => (a _).trans (a _).symm))

theorem odd_excluded (h : Preferred (HLResidue.test two3) L x e)
    (m : HLResidue.test two3 ∈ L) (k : keep (tests L) e f)
    (p : ∀ i, Odd (f i)) (out : Available (Aperiodic 3)) : False :=
  h.impossible m k (odd_bad p) out

#print axioms increments
#print axioms odd_bad
#print axioms odd_excluded

end CollatzConjecture.HLPrimePacket
