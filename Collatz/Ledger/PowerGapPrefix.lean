import Collatz.Ledger.PowerGapPair

/-!
# Buying the smaller orbit after an output prefix

The denominator B can clear at a later output time. In particular no
congruence on the input modulo any power of three is imposed by this lemma.
-/

namespace CollatzConjecture.PowerGapWords
open Function PowerGapClocks PowerGapMass
open CatalanDimerPartner (Bad Least price)
set_option maxHeartbeats 4400000
set_option maxRecDepth 60000

def Ready (A B m : ℕ) (q : List ℕ) (R : ℕ) :=
  ∃ V, A*m+B=V+A ∧ 3^q.length * V + B*C q = B*R

def After (A B m : ℕ) (p q : List ℕ) :=
  p.length = q.length ∧ ∃ x, Walk m p x ∧
  ∀ N : ℕ, ∃ (w z : List ℕ) (u : ℕ), N ≤ w.length ∧ Walk x w u ∧
    Pair A B (p++w) (q++z) ∧ Extended A B m (q++z)

variable {A B m n x u v R : ℕ} {p q w z t : List ℕ} {K : Prop → Prop}

theorem Ready.shift (h : Ready A B m q R) (r : Pair A B w (q++z)) (d : Walk m w u) :
    A * mass w u + B * 2^(q++z).sum =
    B * (3^z.length*R + 2^q.sum*C z) + A * 2^w.sum := by
  obtain ⟨V,a,b⟩ := h
  have l := r.2.2
  rw [num_append] at l
  rw [← num_walk d]
  unfold num at l ⊢
  rw [r.1,List.length_append,pow_add] at l ⊢
  linarith only [l,congrArg (3^q.length * 3^z.length * ·) a,congrArg (3^z.length * ·) b]

theorem Ready.ext (h : Ready A B m q R) (co : Nat.Coprime 2 B)
    (l : Extended A B m (q++z)) :
    ∃ t, Valid (z++t) ∧ t ≠ [] ∧
      2^(q.sum+(z.sum+1)) ∣ 3^(z++t).length * R + 2^q.sum * C (z++t) := by
  obtain ⟨w,t,u,i,d,r⟩ := l
  rw [List.append_assoc] at r
  have g : t ≠ [] := by
    rintro rfl
    have k := r.2.1.length_le
    have j := r.1
    simp only [List.append_nil] at k j
    omega
  refine ⟨t, fun a f => r.2.1 a (List.mem_append.mpr (Or.inr f)), g, ?_⟩
  have j : q.sum + (z.sum+1) ≤ w.length := by rw [List.sum_append] at i; omega
  have e := h.shift r d
  have a := pow_dvd_pow (2:ℕ) (j.trans (valid d).length_le)
  have b := pow_dvd_pow (2:ℕ) ((j.trans_eq r.1).trans r.2.1.length_le)
  apply (co.pow_left _).dvd_of_dvd_mul_left
  apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right a A)).mpr
  rw [← e]
  exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left a u) A) (dvd_mul_of_dvd_right b B)

theorem Ready.integral (h : Ready A B m q R) (co : Nat.Coprime 2 B)
    (l : Extended A B m (q++z)) : 2^q.sum ∣ R := by
  obtain ⟨t,_,_,d⟩ := h.ext co l
  rw [pow_add] at d
  have k := dvd_trans (dvd_mul_right _ _) d
  have a : Nat.Coprime (2^q.sum) (3^(z++t).length) :=
    ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  exact a.dvd_of_dvd_mul_left ((Nat.dvd_add_iff_left (dvd_mul_right _ _)).mpr k)

theorem Ready.walk (h : Ready A B m q R) (co : Nat.Coprime 2 B)
    (l : Extended A B m (q++z)) (e : R=2^q.sum*n) : ∃ v, Walk n z v ∧ v%2=1 := by
  obtain ⟨t,b,g,d⟩ := h.ext co l
  rw [e,pow_add,show 3^(z++t).length * (2^q.sum*n) + 2^q.sum*C (z++t) =
    2^q.sum * num (z++t) n by unfold num; ring] at d
  exact read b g (Nat.dvd_of_mul_dvd_mul_left (by positivity) d)

theorem after_bad (a : Bad K m) (d : Walk m p x) : Bad K x := by
  obtain ⟨i,_,e⟩ := original d
  subst x
  exact ⟨iterate_collatzStep_pos a.1 i,
    fun h => a.2.1 ((reachesOne_iff_iterate i m).mp h),
    by rw [hasBoundedOrbit_iterate_iff]; exact a.2.2⟩

theorem Ready.down (a : Bad K m) (ha : 0 < A) (hb : 0 < B)
    (h : Ready A B m q R) (co : Nat.Coprime 2 B) (hr : 0 < R) (k : After A B m p q) :
    ∃ n, R = 2^q.sum * n ∧ Bad K n := by
  obtain ⟨j,x,b,s⟩ := k
  obtain ⟨_,_,_,_,_,_,d⟩ := s 0
  obtain ⟨n,e⟩ := h.integral co d
  have np : 0 < n := Nat.pos_of_mul_pos_left (by rw [← e]; exact hr : 0 < 2^q.sum*n)
  have ax := after_bad a b
  refine ⟨n,e,PowerGapMass.transfer ax np (C:=2*(A*2^p.sum+B*2^q.sum)) ?_⟩
  intro N
  obtain ⟨w,z,u,i,g,r,t⟩ := s N
  obtain ⟨v,f,o⟩ := h.walk co t e
  have l := h.shift r (b.append g)
  rw [e,show 3^z.length * (2^q.sum*n) + 2^q.sum * C z = 2^q.sum * num z n by
    unfold num; ring, num_walk f] at l
  simp only [mass,List.sum_append,pow_add] at l
  have ll : A*2^p.sum * mass w u + B*2^q.sum * 2^z.sum =
      B*2^q.sum * mass z v + A*2^p.sum * 2^w.sum := by
    unfold mass
    linarith only [l]
  have hp : 1 < u := by
    have a' := after_bad ax g
    have h' := a'.1
    by_contra! hu
    exact a'.2.1 ⟨0,show u=1 by omega⟩
  have a₁ := grows (by positivity) hp ll
  have a₂ := grows (by positivity : 0 < B*2^q.sum) a₁.1 (w:=z) (z:=w) (v:=u)
    (B:=A*2^p.sum) (by linarith only [ll])
  have kl : w.length=z.length := by
    have := r.1
    rw [List.length_append,List.length_append] at this
    omega
  exact ⟨w,z,u,v,i,g,f,kl,a₁.2.trans (Nat.mul_le_mul_right _ (by omega)),
    a₂.2.trans (Nat.mul_le_mul_right _ (by omega)),o,a₁.1⟩

theorem buy (a : Least K m) (ha : 0 < A) (hb : 0 < B)
    (h : Ready A B m q R) (co : Nat.Coprime 2 B) (hr : 0 < R)
    (c : 13*R < 12*m*2^q.sum) : ¬ After A B m p q := by
  intro k
  obtain ⟨n,e,d⟩ := h.down a.1 ha hb co hr k
  have l : 13*n < 12*m := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (2^q.sum))
    rw [e] at c
    linarith only [c]
  have := a.2 n d
  unfold price at this
  split_ifs at this <;> omega

#print axioms Ready.shift
#print axioms Ready.integral
#print axioms Ready.walk
#print axioms after_bad
#print axioms Ready.down
#print axioms buy

end CollatzConjecture.PowerGapWords
