import Collatz.Ledger.PowerLeftAdjacent

/-!
# Paths of earlier grants through arbitrary affine labels

A table assigns at most one positive coefficient to each small intercept.
The index retains that intercept modulo 8192, so a helper determines
the input which requested it. The phase path can have any finite length.
-/

namespace CollatzConjecture.PowerPhaseRoutes
open PowerCofactorJoins (left)
open PowerLeftAdjacent (ask)
open PowerLeftRay (iterate)
open ThreeHeightSixGateCertificates (Form value endpoint)
open Row314CriticalTransfer (Inv)
open ThreeLowPairRank (Q)
open private evaluate check from Collatz.Ledger.PowerLeftAdjacent
open private endpoint_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxHeartbeats 6000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 8192

def Source (R : ℕ → ℕ) (r w u : ℕ) :=
  0<u ∧ u<ask w ∧ u%3=r ∧ 0<R (u%8192) ∧ u=u%8192+R (u%8192)*w

def Good (R : ℕ → ℕ) (r q h j : ℕ) :=
  0<q ∧ q<8192 ∧ 13≤h ∧ 0<j ∧ q%3=r ∧ R q=2^h*3^j ∧
  R q≤2^281 ∧ q+R q<2804+2^281

abbrev Node := ℕ × ℕ

def val (a : Node) (w : ℕ) := a.1+a.2*w

def Check (R : ℕ → ℕ) (r q h j : ℕ) (x y : Node) :=
  Good R r q h j ∧ evaluate h (3^40*q-1) (3^40*3^j)=x ∧
    evaluate h (3^42*q-5) (3^42*3^j)=y

instance (R : ℕ → ℕ) (r q h j : ℕ) (x y : Node) : Decidable (Check R r q h j x y) := by
  unfold Check Good
  infer_instance

variable {R : ℕ → ℕ} {P : ℕ → Prop} {r q h j w u v s : ℕ} {x y z : Node}

theorem decode (a : Source R r w u) (b : Source R s v u) : r=s ∧ w=v := by
  obtain ⟨_,_,c,p,e⟩:=a
  obtain ⟨_,_,d,_,f⟩:=b
  exact ⟨c.symm.trans d,Nat.eq_of_mul_eq_mul_left p (Nat.add_left_cancel (e.symm.trans f))⟩

theorem price (g : Good R r q h j) (p : 0<w) : Source R r w (q+R q*w) := by
  obtain ⟨a,b,c,d,e,f,l,t⟩:=g
  have z : 8192 ∣ R q := by
    rw [f]
    exact dvd_mul_of_dvd_left (show 2^13∣2^h from pow_dvd_pow _ c) _
  have m : 3 ∣ R q := by
    rw [f]
    exact dvd_mul_of_dvd_right (dvd_pow_self 3 d.ne') _
  have g1 : (q+R q*w)%8192=q := by
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left z w),add_zero,Nat.mod_mod,
      Nat.mod_eq_of_lt b]
  have g2 : (q+R q*w)%3=r := by
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left m w),add_zero,Nat.mod_mod,e]
  have o : q+R q*w<ask w := by
    obtain ⟨v,rfl⟩:=Nat.exists_eq_succ_of_ne_zero p.ne'
    have u:=Nat.mul_le_mul_right v l
    unfold ask
    rw [Nat.mul_succ,Nat.mul_succ]
    omega
  refine ⟨by omega,o,g2,?_,?_⟩
  · rw [g1,f];positivity
  rw [g1]

theorem arm {n m : ℕ} (i : Inv P) (w : ℕ) (a : evaluate h n m=x) :
    P (n+2^h*m*w) ↔ P (val x w) := by
  obtain ⟨b,c⟩:=x
  have g:=iterate i h (value ⟨n,2^h*m⟩ w)
  rw [endpoint_value _ _ _ (by exact dvd_mul_right _ _),check h a] at g
  exact g

theorem result (i : Inv P) (w : ℕ) (g : Check R r q h j x y) :
    Q P (left (q+R q*w)) ↔ (P (val x w) ↔ P (val y w)) := by
  obtain ⟨⟨a,_,_,_,_,f,_,_⟩,l,m⟩:=g
  have t : 0<q+R q*w := by omega
  have lo : 3^40*q-1+2^h*(3^40*3^j)*w+1=3^40*(q+R q*w) := by
    rw [f,show 2^h*(3^40*3^j)*w=3^40*(2^h*3^j*w) by ring]
    omega
  have hi : 9*(3^40*q-1+2^h*(3^40*3^j)*w)+4=3^42*q-5+2^h*(3^42*3^j)*w := by
    rw [show 2^h*(3^42*3^j)*w=9*(2^h*(3^40*3^j)*w) by ring]
    omega
  rw [PowerLeftRay.pair i t lo,hi]
  exact iff_congr (arm i w l) (arm i w m)

inductive Path (R : ℕ → ℕ) (r : ℕ) : Node → Node → Prop
  | step {q h j : ℕ} {x y : Node} (a : Check R r q h j x y) : Path R r x y
  | symm {x y : Node} : Path R r x y → Path R r y x
  | trans {x y z : Node} : Path R r x y → Path R r y z → Path R r x z

def Calls (R : ℕ → ℕ) (P : ℕ → Prop) (r w : ℕ) :=
  ∀ u, Source R r w u → Q P (left u)

theorem Path.sound (p : Path R r x y) (i : Inv P) (a : 0<w) (l : Calls R P r w) :
    P (val x w) ↔ P (val y w) := by
  induction p with
  | step g => exact (result i w g).mp (l _ (price g.1 a))
  | symm _ ih => exact ih.symm
  | trans _ _ f g => exact f.trans g

theorem Path.failure (p : Path R r x y) (i : Inv P) (a : 0<w)
    (b : ¬ (P (val x w) ↔ P (val y w))) :
    ∃ u, Source R r w u ∧ ¬Q P (left u) := by
  by_contra! n
  exact b (p.sound i a n)

#print axioms decode
#print axioms price
#print axioms result
#print axioms Path.sound
#print axioms Path.failure
end CollatzConjecture.PowerPhaseRoutes
