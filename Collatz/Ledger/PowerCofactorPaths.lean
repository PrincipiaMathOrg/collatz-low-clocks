import Collatz.Ledger.PowerCofactorJoins

/-!
# A single comparison for arbitrarily long exponent paths

Write A(u)=2^40 u-1, B(u)=2^63 u-5, C(u)=2^67 u-17. The three
joins align these families and allow one factor of 2 to be removed at A.
Use entire signed periods to replace groups of 3's by 2's for free.
Only the size *after* that replacement is charged to the caller.
-/
namespace CollatzConjecture.PowerCofactorPaths
open PowerCofactorJoins (A B C left right turn first second third a_cycle b_cycle c_cycle)
open Row314SmallerTransfers (Meets)
open Row314CriticalTransfer (Inv)
open ThreeLowPairRank (Q)
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 8192

def Door (d : ℕ) := ∃ u, 0<u ∧ (d=left u ∨ d=right u ∨ d=turn u)
def Access (v d : ℕ) := Door d ∧ d<2^45*v
def Supply (v : ℕ) (P : ℕ → Prop) := ∀ d, Access v d → Q P d

variable {P : ℕ → Prop} {u v d k m x : ℕ}

theorem edges (all : Supply v P) (p : 0<u) (h : 2^40*u ≤ v) :
    Q P (left u) ∧ Q P (right u) ∧ Q P (turn u) := by
  refine ⟨all _ ⟨⟨u,p,.inl rfl⟩,?_⟩,all _ ⟨⟨u,p,.inr (.inl rfl)⟩,?_⟩,
    all _ ⟨⟨u,p,.inr (.inr rfl)⟩,?_⟩⟩
  · unfold left
    omega
  · unfold right
    omega
  unfold turn
  omega

theorem same (inv : Inv P) (all : Supply v P) (p : 0<u) (h : 2^40*u ≤ v) :
    (P (B u) ↔ P (A u)) ∧ (P (C u) ↔ P (A u)) := by
  obtain ⟨l,r,_⟩:=edges all p h
  have b:=first inv p l
  exact ⟨b,(second inv p r).trans b⟩

theorem halve (inv : Inv P) (all : Supply v P) (p : 0<u) (h : 2^40*(2*u) ≤ v) :
    P (A (2*u)) ↔ P (A u) := by
  have a:=(same inv all (show 0<2*u by omega) h).1
  have b:=third inv p (edges all p (by omega)).2.2
  exact a.symm.trans b

theorem binary (inv : Inv P) (all : Supply v P) (p : 0<u)
    (h : 2^40*(2^k*u) ≤ v) : P (A (2^k*u)) ↔ P (A u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2^(k+1)*u=2*(2^k*u) by rw [pow_succ',mul_assoc]] at h ⊢
    exact (halve inv all (Nat.mul_pos (Nat.two_pow_pos k) p) h).trans (ih (by omega))

private theorem switch {f : ℕ → ℕ} {a b : ℕ}
    (exchange : ∀ ⦃z⦄, 0<z → (P (f (a*z)) ↔ P (f (b*z))))
    (pa : 0<a) (pb : 0<b) (q : ℕ) (p : 0<u) :
    P (f (a^q*u)) ↔ P (f (b^q*u)) := by
  induction q generalizing u with
  | zero => simp
  | succ q ih =>
    rw [pow_succ',mul_assoc,pow_succ b,mul_assoc]
    have h:=exchange (Nat.mul_pos (pow_pos pa q) p)
    rw [←mul_assoc b, mul_comm b, mul_assoc] at h
    exact h.trans (ih (Nat.mul_pos pb p))

/-- The exponent k+m can be arbitrarily large. Every bought equation
is an actual earlier address at the same budget v. -/
theorem a_path (inv : Inv P) (all : Supply v P) (p : 0<u)
    (h : 2^40*(2^(k+m)*u) ≤ v) :
    P (A (2^k*(3^m*u))) ↔ P (A u) := by
  have s:=switch (P:=P) (f:=A) (a:=3) (b:=2) (fun _ z=>a_cycle inv z)
    (by decide) (by decide) m (Nat.mul_pos (Nat.two_pow_pos k) p)
  rw [show 3^m*(2^k*u)=2^k*(3^m*u) by ring,
      show 2^m*(2^k*u)=2^(k+m)*u by rw [pow_add]; ring] at s
  exact s.trans (binary inv all p h)

private theorem normalize {f : ℕ → ℕ} {l i : ℕ}
    (exchange : ∀ ⦃z⦄, 0<z → (P (f (3^i*z)) ↔ P (f (2^l*z))))
    (p : 0<u) (k m : ℕ) :
    P (f (2^k*(3^m*u))) ↔ P (f (2^(k+l*(m/i))*(3^(m%i)*u))) := by
  have a : 0<2^k*(3^(m%i)*u) := by positivity
  have e:=switch (P:=P) (f:=f) (a:=3^i) (b:=2^l) exchange
    (by positivity) (by positivity) (m/i) a
  have eq : 3^m = 3^(m%i)*(3^i)^(m/i) := by
    rw [←pow_mul,←pow_add,Nat.mod_add_div]
  rw [eq, pow_add]
  rw [show 2^k * (3^(m%i) * (3^i)^(m/i) * u) = (3^i)^(m/i) * (2^k*(3^(m%i)*u)) by ring,
      show 2^k * 2^(l*(m/i)) * (3^(m%i)*u) = (2^l)^(m/i) * (2^k*(3^(m%i)*u)) by
        rw [pow_mul]; ring]
  exact e

private theorem tail (inv : Inv P) (all : Supply v P) (p : 0<u) (r : m≤6)
    (h : 2^63*(2^k*u) ≤ v) :
    (P (B (2^k*(3^m*u))) ↔ P (A u)) ∧ (P (C (2^k*(3^m*u))) ↔ P (A u)) := by
  have t:=Nat.pow_le_pow_right (by decide : 0<3) r
  have h1:=Nat.mul_le_mul_right (2^k*u) t
  have h2:=Nat.mul_le_mul_right (2^k*u) (Nat.pow_le_pow_right (by decide : 0<2) r)
  have a : 2^40*(2^k*(3^m*u))≤v := by
    rw [show 2^k*(3^m*u)=3^m*(2^k*u) by ring]
    omega
  have b : 2^40*(2^(k+m)*u)≤v := by
    rw [show 2^(k+m)*u=2^m*(2^k*u) by rw [pow_add]; ring]
    omega
  have e := a_path inv all p b
  obtain ⟨l,r⟩:=same inv all (by positivity) a
  exact ⟨l.trans e,r.trans e⟩

theorem b_path (inv : Inv P) (all : Supply v P) (p : 0<u)
    (h : 2^63*(2^(k+3*(m/2))*u)≤v) :
    P (B (2^k*(3^m*u))) ↔ P (A u) := by
  have e := normalize (P:=P) (f:=B) (i:=2) (l:=3) (fun _ z => b_cycle inv z) p k m
  exact e.trans (tail inv all p (by omega) h).1

theorem c_path (inv : Inv P) (all : Supply v P) (p : 0<u)
    (h : 2^67*(2^(k+11*(m/7))*u)≤v) :
    P (C (2^k*(3^m*u))) ↔ P (A u) := by
  have e := normalize (P:=P) (f:=C) (i:=7) (l:=11) (fun _ z => c_cycle inv z) p k m
  exact e.trans (tail inv all p (by omega) (by omega)).2

/-- Either direction of an ordinary orbit contact is allowed.
The two sides may use different families, clocks and exponents. -/
def Fits (v u x : ℕ) :=
  ∃ k m : ℕ, (Meets x (A (2^k*(3^m*u))) ∧ 2^40*(2^(k+m)*u)≤v) ∨
    (Meets x (B (2^k*(3^m*u))) ∧ 2^63*(2^(k+3*(m/2))*u)≤v) ∨
    (Meets x (C (2^k*(3^m*u))) ∧ 2^67*(2^(k+11*(m/7))*u)≤v)

theorem fit (inv : Inv P) (all : Supply v P) (p : 0<u) (a : Fits v u x) :
    P x ↔ P (A u) := by
  obtain ⟨k,m,⟨e,h⟩|⟨e,h⟩|⟨e,h⟩⟩:=a
  · exact (meet_labels inv e).trans (a_path inv all p h)
  · exact (meet_labels inv e).trans (b_path inv all p h)
  exact (meet_labels inv e).trans (c_path inv all p h)

def Paired (v : ℕ) := ∃ u, 0<u ∧ Fits v u v ∧ Fits v u (9*v-1)

theorem paired (inv : Inv P) (all : Supply v P) (a : Paired v) : Q P v := by
  obtain ⟨u,p,f,g⟩:=a
  exact (fit inv all p f).trans (fit inv all p g).symm

#print axioms halve
#print axioms binary
#print axioms a_path
#print axioms b_path
#print axioms c_path
#print axioms fit
#print axioms paired
end CollatzConjecture.PowerCofactorPaths
