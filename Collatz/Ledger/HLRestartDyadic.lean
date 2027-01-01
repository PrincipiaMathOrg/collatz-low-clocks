import Collatz.Ledger.HLPrimePacket

/-!
# A single primary test for all powers of two

Use nonperiodicity of gap residues modulo 2^(k+1), for every k at
which some escape has this property. These conditions are nested.
The least available one guarantees their simultaneous consistency.
Each is a prime test because any prime factor of 2^(2^k)+1 gives
exactly that order to 2. The simultaneous primary is stable and
accepted by the H,K transfer.
-/

namespace CollatzConjecture.HLRestartDyadic

open HLScopeFilter HLPriority HLPrimePacket HLResidue HLRestartPrice

variable {k j p : ℕ} {x e f : Seq} {L : List Test}

def Good (k : ℕ) (e : Seq) : Prop :=
  Free (fun i => e i % 2^(k+1))

theorem mono (h : Good k e) (b : k ≤ j) : Good j e := by
  intro a c eq
  apply h
  intro n
  have d := Nat.pow_dvd_pow 2 (Nat.succ_le_succ b)
  have r := congrArg (fun z => z % 2^(k+1)) (eq n)
  simpa only [Nat.mod_mod_of_dvd _ d] using r

theorem via_order [Fact p.Prime] (two : (2:ZMod p) ≠ 0)
    (ord : orderOf (2:ZMod p) = 2^(k+1)) : Aperiodic p e ↔ Good k e := by
  have pos : 0 < orderOf (2:ZMod p) := by rw [ord]; positivity
  have fin : IsOfFinOrder (2:ZMod p) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨_,pos,pow_orderOf_eq_one _⟩
  rw [increments two]
  simp only [Free,Good,fin.pow_inj_mod,ord]

theorem level (k : ℕ) :
    ∃ p : ℕ, p.Prime ∧ (2:ZMod p) ≠ 0 ∧ ∀ e, Aperiodic p e ↔ Good k e := by
  have b : 0 < (2:ℕ)^(2^k) := by positivity
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd
    (show (2:ℕ)^(2^k)+1 ≠ 1 by omega)
  let : Fact p.Prime := ⟨hp⟩
  have a : (((2^(2^k)+1:ℕ):ℤ):ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (by exact_mod_cast d)
  push_cast at a
  have m : (2:ZMod p)^(2^k:ℕ) = -1 := eq_neg_of_add_eq_zero_left a
  have two : (2:ZMod p) ≠ 0 := by
    intro z
    rw [z,zero_pow (by positivity : 2^k ≠ (0:ℕ))] at m
    exact neg_ne_zero.mpr one_ne_zero m.symm
  have ord : orderOf (2:ZMod p) = 2^(k+1) := by
    apply orderOf_eq_prime_pow
    · rw [m]
      intro h
      apply two
      calc
        (2:ZMod p) = 1+1 := by ring
        _ = 0 := by nth_rw 1 [← h]; ring
    rw [pow_succ, pow_mul, m]
    ring
  exact ⟨p,hp,two,fun _ => via_order two ord⟩

def chain : Test where
  holds e := ∀ k, Available (Good k) → Good k e
  tail := by
    intro e h i k a
    obtain ⟨p,hp,two,r⟩ := level k
    let : Fact p.Prime := ⟨hp⟩
    exact (r _).mp (HLResidue.tail ((r _).mpr (h k a)) i)
  signed := by
    intro x e u v d D w s h k a
    obtain ⟨p,hp,two,r⟩ := level k
    let : Fact p.Prime := ⟨hp⟩
    exact (r _).mp (HLResidue.transfer two s ((r _).mpr (h k a)))

theorem stable : Prefix chain := by
  intro e h i k a
  obtain ⟨p,hp,two,r⟩ := level k
  let : Fact p.Prime := ⟨hp⟩
  exact (r _).mp (HLResidue.stable two ((r _).mpr (h k a)) i)

theorem accepts : Accepts chain := by
  apply of_shape
  intro y f b hy u s k _
  obtain ⟨p,hp,two,r⟩ := level k
  let : Fact p.Prime := ⟨hp⟩
  exact (r _).mp (s.prime hy u two)

theorem available (a : Available (Good k)) : Available chain.holds := by
  classical
  have r : ∃ j, Available (Good j) := ⟨k,a⟩
  obtain ⟨x,e,hx,u,h⟩ := Nat.find_spec r
  exact ⟨x,e,hx,u,fun _ b => mono h (Nat.find_min' r b)⟩

theorem retained (h : Preferred chain L x e) (m : chain ∈ L)
    (w : keep (tests L) e f) (a : Available (Good k)) : Good k f :=
  w chain (by simp [tests,m]) (h.priority (available a)) k a

theorem three : Aperiodic 3 e ↔ Good 0 e :=
  via_order two3 (orderOf_eq_prime_pow (by decide) (by decide))

theorem five : Aperiodic 5 e ↔ Good 1 e := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact via_order (by decide : (2:ZMod 5) ≠ 0)
    (orderOf_eq_prime_pow (by decide) (by decide))

theorem bounded_entry (hx : Marks x e) (u : HasUnboundedOrbit (x 0))
    (b : ∀ i, e i < 2^(k+1)) : Available (Good k) := by
  refine ⟨x,e,hx,u,?_⟩
  intro i j eq
  apply HLScopeLift.distinct hx u
  intro n
  simpa only [Nat.mod_eq_of_lt (b _)] using eq n

theorem odd_excluded (h : Preferred chain L x e) (m : chain ∈ L)
    (w : keep (tests L) e f) (b : ∀ i, Odd (f i)) (a : Available (Aperiodic 3)) :
    False := by
  obtain ⟨y,g,hy,u,c⟩ := a
  exact odd_bad b (three.mpr (retained h m w ⟨y,g,hy,u,three.mp c⟩))

theorem five_excluded (h : Preferred chain L x e) (m : chain ∈ L)
    (w : keep (tests L) e f) (b : ∀ i, f i = 1 ∨ f i = 5)
    (a : Available (Aperiodic 5)) : False := by
  obtain ⟨y,g,hy,u,c⟩ := a
  have q := retained h m w ⟨y,g,hy,u,five.mp c⟩
  apply Nat.zero_ne_one (q 0 1 ?_)
  intro n
  dsimp only
  rcases b (0+n) with z|z <;> rcases b (1+n) with v|v <;> rw [z,v] <;> decide

#print axioms mono
#print axioms via_order
#print axioms level
#print axioms stable
#print axioms accepts
#print axioms available
#print axioms retained
#print axioms three
#print axioms five
#print axioms bounded_entry
#print axioms odd_excluded
#print axioms five_excluded

end CollatzConjecture.HLRestartDyadic
