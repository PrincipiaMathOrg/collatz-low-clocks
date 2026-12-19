import Collatz.Ledger.PowerGapWords

/-!
# Descent at arbitrary pairs of horizons

The test involves only gaps of the given input, identities of natural numbers,
and the price of one smaller candidate. No assumption on that candidate's
dynamics appears in the test.
-/

namespace CollatzConjecture.PowerGapWords
open Function PowerGapClocks PowerGapMass
open CatalanDimerPartner (Bad Least price)
set_option maxHeartbeats 4600000
set_option maxRecDepth 60000

variable {A B m n x y u v : ℕ} {w z t s : List ℕ} {K : Prop → Prop}

def Long (A B m : ℕ) :=
  ∀ N : ℕ, ∃ (w z : List ℕ) (u : ℕ), N ≤ w.length ∧ Walk m w u ∧ Pair A B w z ∧
    Extended A B m z

theorem Pair.append (p : Pair A B w z) (q : Pair (A*2^w.sum) (B*2^z.sum) s t) :
    Pair A B (w++s) (z++t) := by
  refine ⟨by simp only [List.length_append,p.1,q.1],?_,?_⟩
  · intro e l
    exact (List.mem_append.mp l).elim (p.2.1 e) (q.2.1 e)
  rw [num_append,num_append,List.sum_append,List.sum_append,pow_add,pow_add,q.1]
  have h := q.2.2
  unfold num at h
  rw [q.1] at h
  linarith only [h,congrArg (3^t.length * ·) p.2.2]

theorem Pair.scale (p : Pair A B w z) (a : ℕ) : Pair (A*a) (B*a) w z :=
  ⟨p.1,p.2.1,by linarith only [congrArg (a * ·) p.2.2]⟩

theorem Pair.comp (p : Pair A B w z) (q : Pair x y s t)
    (h : A*2^w.sum*y=B*2^z.sum*x) (hx : 0 < x) :
    Pair A B (w++s) (z++t) := by
  apply p.append
  refine ⟨q.1,q.2.1,?_⟩
  apply Nat.eq_of_mul_eq_mul_left hx
  linarith only [congrArg (A*2^w.sum * ·) q.2.2,
    congrArg (2^t.sum * ·) h,congrArg (num t 1 * ·) h]

theorem grows (ha : 0 < A) (hu : 1 < u)
    (l : A * mass w u + B * 2^z.sum = B * mass z v + A * 2^w.sum) :
    1 < v ∧ mass w u ≤ 2*B*mass z v := by
  have h : 2^w.sum * 2 ≤ mass w u := Nat.mul_le_mul_left _ hu
  have q := Nat.mul_le_mul_left A h
  have b := Nat.le_mul_of_pos_left (mass w u) ha
  have i : A * 2^w.sum > 0 := by positivity
  constructor
  · by_contra! hv
    have j : mass z v ≤ 2^z.sum := by
      simpa only [mass,mul_one] using Nat.mul_le_mul_left (2^z.sum) hv
    linarith only [Nat.mul_le_mul_left B j,l,q,i]
  linarith only [b,q,l, Nat.zero_le (B*2^z.sum)]

theorem comparable (a : Bad K m) (ha : 0 < A) (hb : 0 < B)
    (h : A*m+B=B*n+A) (co : Nat.Coprime 2 B) (l : Long A B m) :
    Comparable m n (2*(A+B)) := by
  intro N
  obtain ⟨w,z,u,g,d,p,r⟩ := l N
  obtain ⟨v,k,f⟩ := read_long h co r
  have e := p.shift h d
  rw [num_walk k] at e
  have hu : 1 < u := by
    obtain ⟨i,_,j⟩ := original d
    have hp : 0 < u := j ▸ iterate_collatzStep_pos a.1 i
    by_contra! ht
    exact a.2.1 ⟨i,j.trans (by omega)⟩
  have y := grows ha hu e
  have x := grows hb y.1 (w:=z) (z:=w) (u:=v) (v:=u) (B:=A) (by linarith only [e])
  exact ⟨w,z,u,v,g,d,k,p.1, y.2.trans (Nat.mul_le_mul_right _ (by omega)),
    x.2.trans (Nat.mul_le_mul_right _ (by omega)), f,y.1⟩

theorem down (a : Bad K m) (ha : 0 < A) (hb : 0 < B)
    (h : A*m+B=B*n+A) (co : Nat.Coprime 2 B) (l : Long A B m) : Bad K n := by
  have hp : 0 < n := by
    by_contra! hn
    rw [show n=0 from by omega,mul_zero] at h
    have := Nat.le_mul_of_pos_right A a.1
    omega
  exact PowerGapMass.transfer a hp (comparable a ha hb h co l)

theorem excludes (a : Least K m) (ha : 0 < A) (hb : 0 < B)
    (h : A*m+B=B*n+A) (co : Nat.Coprime 2 B) (g : price n < price m) :
    ¬ Long A B m := fun l => g.not_ge (a.2 n (down a.1 ha hb h co l))

theorem seven (a : Least K m) (h : m % 9 = 1) : ¬ Long 7 9 m := by
  have p := a.1.1
  have b : 1 < m := by
    by_contra! t
    exact a.1.2.1 ⟨0,show m=1 by omega⟩
  apply excludes (n:=(7*m+2)/9) a (by decide) (by decide) (by omega) (by decide)
  unfold price
  split_ifs <;> omega

#print axioms Pair.append
#print axioms Pair.comp
#print axioms comparable
#print axioms down
#print axioms excludes
#print axioms seven

end CollatzConjecture.PowerGapWords
