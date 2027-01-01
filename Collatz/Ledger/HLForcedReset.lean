import Collatz.Ledger.HLPairMinimum
import Collatz.Ledger.HLRestartAffine

/-!
# Forced exact contacts of bounded affine paths

At each odd visit the proposed relation is
  b · 2^(s i) · y i = a · 2^r · x i + D i.
Two local equations, together with the starting value, generate a
genuine integer escape. Long gaps force D to vanish and s to equal r
at the next mark. The proof does not prescribe any packet boundaries.
-/

namespace CollatzConjecture.HLForcedReset

open HLScopeFilter HLScopeRange HLPriority HLRestartPrice HLBlockRestart
open HLGridBound HLPrimePacket HLAlign HLPairMinimum HLRestartAffine

variable {x y e f s : Seq} {D : ℕ → ℤ} {a b r C i j k z : ℕ}

structure Path (e f s : Seq) (D : ℕ → ℤ) (a b r C : ℕ) : Prop where
  oa : Odd a
  ob : Odd b
  out : ∀ i, 0<f i
  lag : ∀ i, s i ≤ C
  small : ∀ i, |D i| ≤ (C:ℤ)
  clock : ∀ i, s (i+1)+e i=s i+f i
  step : ∀ i, (2:ℤ)^e i*D (i+1)=3*D i+(b:ℤ)*2^s i-(a:ℤ)*2^r

def node (a b r : ℕ) (s : Seq) (D : ℕ → ℤ) (i : ℕ) : Chart :=
  ⟨a*2^r,b*2^s i,D i⟩

theorem Path.pos (h : Path e f s D a b r C) (i : ℕ) : 0 < (node a b r s D i).b := by
  have v := h.ob.pos
  simp only [node]
  positivity

theorem Path.total_time (h : Path e f s D a b r C) (i : ℕ) :
    s i+date e i=s 0+date f i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [date,date]
    have := h.clock i
    omega

theorem Path.dom (h : Path e f s D a b r C) : Dominated e f := by
  intro B
  refine ⟨B+C,fun i t => ?_⟩
  have := h.clock i
  have := h.lag i
  omega

theorem Path.edge (h : Path e f s D a b r C) (i : ℕ) :
    Link (node a b r s D i) (node a b r s D (i+1)) (drop e i) (drop f i) 1 1 := by
  have u : (b:ℤ)*2^s (i+1)*2^e i=(b:ℤ)*2^s i*2^f i := by
    rw [mul_assoc,←pow_add,h.clock,pow_add,mul_assoc]
  constructor
  · simp [node,date,drop]
    linear_combination 3*((a:ℤ)*2^r)*u
  simp [node,offset,date,drop]
  linear_combination (3*D i+(b:ℤ)*2^s i)*u - (b:ℤ)*2^s i*2^f i*h.step i

theorem Path.link (h : Path e f s D a b r C) (i : ℕ) :
    Link (node a b r s D 0) (node a b r s D i) e f i i := by
  induction i with
  | zero =>
    constructor
    · simp [date]
    simp [date,offset]
  | succ i ih => exact ih.join (h.edge i) (h.pos i)

theorem Path.covered (h : Path e f s D a b r C) :
    Covered (node a b r s D 0) e f := by
  intro n
  have inc : StrictMono (date f) := strictMono_nat_of_lt_succ fun i => by
    rw [date]
    exact Nat.lt_add_of_pos_right (h.out i)
  let j := C+date f n
  have le : n≤j := (inc.id_le n).trans (Nat.le_add_left _ _)
  refine ⟨j,j,_,le,h.link j,s j,b,Nat.mul_comm _ _,Nat.coprime_two_right.mpr h.ob,?_⟩
  exact (Nat.add_le_add_right (h.lag j) _).trans (inc.id_le j)

theorem Path.growth (h : Path e f s D a b r C) :
    Growth (node a b r s D 0) e f := by
  have p := h.oa.pos
  let M := b*2^C+C
  have u : 0<a*2^r := by positivity
  have v := Nat.le_mul_of_pos_right M u
  refine ⟨M,fun n => ⟨n,n,_,le_rfl,h.link n,u,?_,?_⟩⟩
  · have le := Nat.mul_le_mul_left b (Nat.pow_le_pow_right (by decide : 0<2) (h.lag n))
    exact le.trans ((Nat.le_add_right _ C).trans v)
  have w : (C:ℤ) ≤ (M:ℤ)*(a*2^r:ℕ) := by
    exact_mod_cast (Nat.le_add_left C (b*2^C)).trans v
  exact ((neg_le_abs (D n)).trans (h.small n)).trans w

theorem Path.visitor (h : Path e f s D a b r C)
    (hx : Marks x e) (u : HasUnboundedOrbit (x 0))
    (start : At (node a b r s D 0) (x 0) z) :
    ∃ y, Marks y f ∧ HasUnboundedOrbit (y 0) ∧ y 0=z ∧
      ∀ i, At (node a b r s D i) (x i) (y i) := by
  obtain ⟨y,hy,w,q,t⟩ := h.covered.visitor h.growth hx u h.out (h.pos 0) start
  exact ⟨y,hy,w,q,fun i => t _ _ _ (h.link i)⟩

#print axioms Path.visitor

theorem odd_mark (h : Marks x e) (i : ℕ) : Odd (x i) := by
  obtain ⟨k,d⟩ := Nat.exists_eq_succ_of_ne_zero (h.pos i).ne'
  have v := h.step i
  rw [d,pow_succ',mul_assoc] at v
  rw [Nat.odd_iff]
  omega

private theorem order_le {n m u v : ℕ} (o : Odd v) (t : 2^n*u=2^m*v) : n ≤ m := by
  by_contra! l
  have d : 2^(m+1) ∣ 2^m*v := by
    rw [←t]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ l) _
  rw [pow_succ] at d
  obtain ⟨j,q⟩ := (Nat.mul_dvd_mul_iff_left (by positivity : 0<2^m)).mp d
  rw [Nat.odd_iff] at o
  omega

theorem Path.zero (h : Path e f s D a b r C) {i : ℕ}
    (p : 3*C+b*2^C+a*2^r < 2^e i) : D (i+1)=0 := by
  have u : (b:ℤ)*2^s i ≤ (b:ℤ)*2^C := by
    exact_mod_cast Nat.mul_le_mul_left b (Nat.pow_le_pow_right (by decide : 0<2) (h.lag i))
  have w : (3:ℤ)*C+(b:ℤ)*2^C+(a:ℤ)*2^r < (2:ℤ)^e i := by exact_mod_cast p
  have l := abs_le.mp (h.small i)
  have r₁ : (0:ℤ) ≤ (b:ℤ)*2^s i := by positivity
  have r₂ : (0:ℤ) ≤ (a:ℤ)*2^r := by positivity
  have g := h.step i
  have n : (0:ℤ)<2^e i := by positivity
  by_contra v
  rcases lt_or_gt_of_ne v with q|q
  · have := mul_le_mul_of_nonneg_left (show D (i+1) ≤ -1 by omega) n.le
    linarith
  have := mul_le_mul_of_nonneg_left (show 1 ≤ D (i+1) by omega) n.le
  linarith

theorem Path.reset (h : Path e f s D a b r C) (hx : Marks x e) (hy : Marks y f)
    (t : At (node a b r s D i) (x i) (y i)) (z : D i=0) :
    s i=r ∧ b*y i=a*x i := by
  simp only [At,node,z,add_zero] at t
  have q : 2^s i*(b*y i)=2^r*(a*x i) := by
    rw [←mul_assoc,←mul_assoc,mul_comm _ b,mul_comm _ a]
    exact_mod_cast t
  have d := le_antisymm (order_le (h.oa.mul (odd_mark hx i)) q)
    (order_le (h.ob.mul (odd_mark hy i)) q.symm)
  rw [d] at q
  exact ⟨d,Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^r) q⟩

theorem Path.contacts (h : Path e f s D a b r C)
    (hx : Marks x e) (hy : Marks y f)
    (t : ∀ i, At (node a b r s D i) (x i) (y i)) :
    Contacts x e y f a b := by
  refine ⟨3*C+b*2^C+a*2^r,s 0,r,fun i p => ?_⟩
  have z := h.zero (p.trans (Nat.lt_two_pow_self (n:=e i)))
  obtain ⟨d,q⟩ := h.reset hx hy (t (i+1)) z
  have := h.total_time (i+1)
  exact ⟨by omega,q⟩

theorem no_path (best : Best e) (pair : ∃ d, TallPairs e d)
    (hx : Marks x e) (u : HasUnboundedOrbit (x 0)) (lt : a<b)
    (h : Path e f s D a b r C) (start : At (node a b r s D 0) (x 0) z) : False := by
  obtain ⟨y,hy,w,_,t⟩ := h.visitor hx u start
  exact best.no_contacts pair hx hy w h.dom lt (h.contacts hx hy t)

#print axioms Path.zero
#print axioms Path.reset
#print axioms Path.contacts
#print axioms no_path

end CollatzConjecture.HLForcedReset
