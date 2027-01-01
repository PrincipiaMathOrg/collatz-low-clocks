import Collatz.Ledger.PowerHeightBand

/-!
# At most one remaining index per odd ternary unit

Factor x=262+729t as 2^i*u. A surviving call has i<64 and the
residue of u fixes i uniquely. For i even the two labels are at
u and a pure multiple of u. For i odd the upper input has a
constant term of two. The physical buyer stays fixed throughout.
-/
namespace CollatzConjecture.PowerHeightUnit
open PowerHeightBand (col index Live Need Remaining normalize laps)
open PowerPairTransfer (Inv)
open PowerOneHeight (After)
open PowerOddTower (strip halves)
open OneFamilyRetainedSource (step_odd)
set_option maxHeartbeats 115000000
set_option maxRecDepth 97000
set_option exponentiation.threshold 8192

variable {i j t u v m B : ℕ} {S : ℕ → Prop} {P : ℕ → Prop}

def Address (t i u : ℕ) :=
  i < 64 ∧ 0 < u ∧ u%2=1 ∧ u%3≠0 ∧ col t=2^i*u

def upper (i u : ℕ) :=
  if i%2=0 then 3^(2+i/2)*u else 2+3^(4+i/2)*u

def Task (P : ℕ → Prop) (i u : ℕ) := P u ↔ P (upper i u)

theorem locate (h : Live B S t) : ∃ i u, Address t i u := by
  obtain ⟨k,w,f,p,o⟩:=strip (show 0 < col t by unfold col;omega)
  have d : k < 64 := by
    by_contra! bad
    apply h.2.2.2
    unfold PowerHeightBand.High
    rw [f,show (4:ℕ)^32=2^64 by decide]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ bad) _
  have r : w%3≠0 := by
    intro e
    have hit : 3 ∣ col t := by rw [f];exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero e) _
    unfold col at hit
    omega
  exact ⟨_,_,d,p,o,r,f⟩

theorem gap : ∀ i : Fin 64, i.val ≠ 0 → (2^i.val*262)%729 ≠ 262 := by decide +kernel

theorem order (a : Address t i u) (b : Address m j u) : j ≤ i := by
  by_contra! h
  let d:=j-i
  have e : j=d+i := by unfold d;omega
  have c : col m=2^d*col t := by
    rw [b.2.2.2.2,e,pow_add,Nat.mul_assoc,←a.2.2.2.2]
  have r : (2^d*262)%729=262 := by
    have z : col m%729=262 := by unfold col;omega
    rw [c,Nat.mul_mod,show col t%729=262 by unfold col;omega] at z
    rwa [Nat.mul_mod]
  have hd : d < 64 := by have hj:=b.1;unfold d;omega
  exact gap ⟨d,hd⟩ (by change d≠0;unfold d;omega) r

theorem unique (a : Address t i u) (b : Address m j u) : i=j ∧ t=m := by
  have e:=le_antisymm (order b a) (order a b)
  have r : col t=col m := by rw [a.2.2.2.2,b.2.2.2.2,e]
  unfold col at r
  exact ⟨e,by omega⟩

theorem odd_move (inv : Inv P) (o : u%2=1) : P u ↔ P (1+3*u) := by
  have h:=inv u
  rw [step_odd o] at h
  have b:=halves inv ((3*u+1)/2)
  rw [show 2*((3*u+1)/2)=1+3*u by omega] at b
  exact h.trans b.symm

theorem pure (inv : Inv P) (o : u%2=1) (k : ℕ) :
    PowerHeightBand.Edge P (4^k*u) ↔ (P u ↔ P (3^(2+k)*u)) := by
  have a : Odd (3^(2+k)*u) := Odd.mul (Odd.pow (show Odd (3:ℕ) by decide)) (Nat.odd_iff.mpr o)
  have b:=odd_move inv (Nat.odd_iff.mp a)
  rw [show 3*(3^(2+k)*u)=3^k*(27*u) by rw [pow_add];ring] at b
  rw [laps inv,b]

theorem shifted (inv : Inv P) (k u : ℕ) :
    PowerHeightBand.Edge P (4^k*(2*u)) ↔ (P u ↔ P (2+3^(4+k)*u)) := by
  have a:=PowerCycleBudget.toEven inv (3^k*(27*u))
  rw [show 2*(3^k*(27*u))=3^k*(27*(2*u)) by ring,
      show 3*(3^k*(27*u))=3^(4+k)*u by rw [pow_add];ring] at a
  rw [laps inv,halves inv,a]

theorem normalize_unit (inv : Inv P) (a : Address t i u) : After P (index t) ↔ Task P i u := by
  rw [normalize inv,a.2.2.2.2]
  unfold Task upper
  split
  · have e : 2^i*u=4^(i/2)*u := by
      rw [show (4:ℕ)=2^2 by decide,←pow_mul,show 2*(i/2)=i by omega]
    rw [e,pure inv a.2.2.1]
  · have e : 2^i*u=4^(i/2)*(2*u) := by
      rw [show (4:ℕ)=2^2 by decide,←pow_mul,←Nat.mul_assoc,←pow_succ,show 2*(i/2)+1=i by omega]
    rw [e,shifted inv]

def Work (B : ℕ) (S : ℕ → Prop) (P : ℕ → Prop) :=
  ∀ t i u, Live B S t → Address t i u →
    (∀ j, Need S j → j < t → After P (index j)) → Task P i u

theorem work_iff (inv : Inv P) : Work B S P ↔ Remaining B S P := by
  constructor
  · intro h t live earlier
    obtain ⟨i,u,a⟩:=locate live
    exact (normalize_unit inv a).mpr (h t i u live a earlier)
  intro h t i u live a earlier
  exact (normalize_unit inv a).mp (h t live earlier)

#print axioms locate
#print axioms gap
#print axioms order
#print axioms unique
#print axioms odd_move
#print axioms pure
#print axioms shifted
#print axioms normalize_unit
#print axioms work_iff
end CollatzConjecture.PowerHeightUnit
