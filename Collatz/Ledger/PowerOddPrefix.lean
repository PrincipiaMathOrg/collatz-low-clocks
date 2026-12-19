import Collatz.Ledger.PowerSignedClock

/-!
# Positive comparisons from a second odd part

Under the earlier positive comparisons, the two labels at an odd X
with 3X = 1 + 2^(2s+1+j)t reduce to F(t) and P(t).
The last doubling used in the reduction has index strictly below
the buyer, even if the output index of that doubling is larger.
-/
namespace CollatzConjecture.PowerOddPrefix
open PowerPairTransfer (Inv)
open PowerSixShort (turn)
open PowerRayUnit (powers)
open PowerRayUniversal (two transport)
set_option maxRecDepth 55000
set_option maxHeartbeats 6000000

def F (P : ℕ → Prop) (s x : ℕ) := P (1+3^s*x)
def Deal (P : ℕ → Prop) (s x : ℕ) := F P s x ↔ F P s (2*x)
def Before (P : ℕ → Prop) (s V : ℕ) := ∀ x, x < V → Deal P s x
def B (s j : ℕ) := 2^(2*s+1+j)
def Sale (s j t v : ℕ) := B s j*t = 2+3^(s+1)*v
def period (s : ℕ) := 2*3^s
def fee (s : ℕ) := B s (period s)
def High (s v : ℕ) := ∃ j t, period s ≤ j ∧ Sale s j t v

variable {P : ℕ → Prop} {V s t j v u k : ℕ}

theorem four (i : Inv P) (s t : ℕ) : F P s (4*t) ↔ F P s (3*t) := by
  unfold F
  rw [mul_left_comm (3^s) 4 t,mul_left_comm (3^s) 3 t]
  exact two i _

theorem cheaper (i : Inv P) (h : Deal P s (3*t)) : Deal P s (4*t) := by
  unfold Deal
  rw [show 2*(4*t)=4*(2*t) by omega,four i,four i,show 3*(2*t)=2*(3*t) by omega]
  exact h

theorem three (i : Inv P) (l : Before P s V) (b : 2*t < V) :
    F P s (3*t) ↔ F P s t := by
  have g:=l (2*t) b
  rw [Deal,show 2*(2*t)=4*t by omega,four i] at g
  exact (Iff.trans (l t (by omega)) g).symm

theorem slide (l : Before P s V) (b : 2^j*t < 2*V) :
    F P s (2^j*t) ↔ F P s t := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',mul_assoc] at b ⊢
    exact (l (2^j*t) (by omega)).symm.trans (ih (by omega))

theorem factor (s j t : ℕ) : B s j*t=2*4^s*(2^j*t) := by
  unfold B
  rw [pow_add,pow_succ,pow_mul]
  ring

theorem ratio (a : 1 ≤ s) : 2+3^(s+1)<4*4^s := by
  induction s, a using Nat.le_induction with
  | base => decide
  | succ s _ ih =>
    rw [pow_succ 3 (s+1),pow_succ 4 s]
    omega

theorem Sale.cheaper (h : Sale s j t v) (a : 1 ≤ s) (p : 0 < v) :
    2^j*t < 2*v := by
  have r:=Nat.mul_lt_mul_of_pos_right (ratio a) p
  apply Nat.lt_of_mul_lt_mul_left (a:=2*4^s)
  rw [←factor,h,show 2*4^s*(2*v)=4*4^s*v by ring]
  rw [add_mul] at r
  omega

theorem Sale.labels (h : Sale s j t v) (i : Inv P) :
    (F P s v ↔ F P s (2^j*t)) ∧ (F P s (2*v) ↔ P t) := by
  have e : 3*(1+3^s*v)=1+2*(4^s*(2^j*t)) := by
    unfold Sale at h
    rw [factor,pow_succ' 3 s,mul_assoc 3,mul_assoc 2 (4^s)] at h
    rw [mul_add,mul_one]
    omega
  have o : (1+3^s*v)%2=1 := by omega
  constructor
  · exact (turn i o (y:=1+4^s*(2^j*t)) (by omega)).trans (transport i s _)
  have e' : 3*(1+3^s*(2*v))+1=2*(2^(2*s+1+j)*t) := by
    change _=2*(B s j*t)
    rw [factor,mul_assoc 2 (4^s),mul_left_comm (3^s) 2 v]
    omega
  exact (turn i (by rw [mul_left_comm (3^s) 2 v];omega) e').trans (powers i _ _)

theorem Sale.reduce (h : Sale s j t v) (i : Inv P) (a : 1 ≤ s)
    (p : 0 < v) (l : Before P s v) : Deal P s v ↔ (F P s t ↔ P t) := by
  obtain ⟨w,r⟩:=h.labels i
  exact iff_congr (w.trans (slide l (h.cheaper a p))) r

theorem clock (s k : ℕ) : B s (k+period s) ≡ B s k [MOD 3^(s+1)] := by
  have q : (2:ℕ)^period s ≡ 1 [MOD 3^(s+1)] := by
    rw [period,pow_mul]
    exact PowerSignedClock.period s
  unfold B
  rw [←Nat.add_assoc,pow_add 2 (2*s+1+k) (period s)]
  simpa only [mul_one] using q.mul_left ((2:ℕ)^(2*s+1+k))

theorem extract (a : 1 ≤ s) (p : 0 < t)
    (g : B s j*t ≡ 2 [MOD 3^(s+1)]) : ∃ v, 0 < v ∧ Sale s j t v := by
  have h : 2 < B s j*t := by
    have m : 2^2 ≤ B s j := Nat.pow_le_pow_right (by decide) (by omega)
    have w:=Nat.le_mul_of_pos_right (B s j) p
    omega
  obtain ⟨v,e⟩:=(Nat.modEq_iff_dvd' h.le).mp g.symm
  refine ⟨v,?_,by unfold Sale;omega⟩
  by_contra! z
  rw [show v=0 by omega,mul_zero] at e
  omega

theorem Sale.smaller (h : Sale s (k+period s) t v) (a : 1 ≤ s) :
    ∃ u, 0 < u ∧ u < v ∧ Sale s k t u := by
  have q : B s k*t ≡ 2 [MOD 3^(s+1)] := by
    refine ((clock s k).symm.mul_right t).trans ?_
    rw [h]
    exact Nat.add_mul_mod_self_left _ _ _
  have p : 0 < t := by
    by_contra! z
    unfold Sale at h
    rw [show t=0 by omega,mul_zero] at h
    omega
  obtain ⟨u,f,e⟩:=extract a p q
  refine ⟨u,f,?_,e⟩
  have r : 0 < period s := by unfold period;positivity
  have b : B s k < B s (k+period s) :=
    Nat.pow_lt_pow_right (by decide : 1<2) (by omega)
  have z:=Nat.mul_lt_mul_of_pos_right b p
  rw [e,h] at z
  exact Nat.lt_of_mul_lt_mul_left (by omega : 3^(s+1)*u < 3^(s+1)*v)

theorem high (i : Inv P) (a : 1 ≤ s) (l : Before P s v) (g : High s v) :
    Deal P s v := by
  obtain ⟨j,t,b,h⟩:=g
  obtain ⟨k,e⟩:=Nat.exists_eq_add_of_le b
  rw [e,add_comm (period s)] at h
  obtain ⟨u,f,m,c⟩:=h.smaller a
  apply (h.reduce i a (by omega) l).mpr
  exact (c.reduce i a f (fun x r => l x (r.trans m))).mp (l u m)

#print axioms four
#print axioms cheaper
#print axioms three
#print axioms slide
#print axioms factor
#print axioms ratio
#print axioms Sale.cheaper
#print axioms Sale.labels
#print axioms Sale.reduce
#print axioms clock
#print axioms extract
#print axioms Sale.smaller
#print axioms high
end CollatzConjecture.PowerOddPrefix
