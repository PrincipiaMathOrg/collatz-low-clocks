import Collatz.Community.Ledger.Row314PhaseUnit
import Collatz.Community.Ledger.Row314Ray29Window

namespace CollatzConjecture.Row314PhaseCut
open Row314CriticalTransfer (Inv Active)
open Row314CriticalOriginal (L old original_buyer)
open Row314CostedPointed (K)
open Row314OrbitRank (Origin)
open Row314BasinMinimum (Along)
open Row314JointUnit (near_bound)
open Row314UnitContacts (near29 near40 price29)
open Row314Ray29Transfer (B)
open Row314Ray40Price (buyer)
open Row314CertifiedBudgetRank (Supports)
set_option maxRecDepth 72000
set_option maxHeartbeats 42000000
set_option exponentiation.threshold 8192

variable {b n x w j : ℕ}

/-- One member of the paid component of n lies in the three consecutive
positions around x. The path has no restriction on its length. -/
def Touch (b n x : ℕ) :=
  Along old b n (x-1) ∨ Along old b n x ∨ Along old b n (1+x)

theorem barrier (q : Origin old b n) (wp : 0 < w) (lo : 17 ≤ j)
    (fit : K*(2^856*w) ≤ old b) (room : L*(3^(j+1)*w) ≤ old b)
    (hit : Touch b n (3^j*w)) : n ≤ w := by
  obtain ⟨P,inv,low,_,first⟩ := q.obstruction
  obtain ⟨v,_,p,u,le,_,l,m,r⟩ := Row314PhaseUnit.reduce inv low wp fit lo room
  by_contra! short
  apply first.differs
  have last := first.prior v p u (le.trans_lt short)
  rcases hit with e|e|e
  · exact (e P inv low).trans (l.trans last)
  · exact (e P inv low).trans (m.trans last)
  exact (e P inv low).trans (r.trans last)

theorem triple (q : Origin old b n) (xp : 0 < x) (dvd : 3^521 ∣ x)
    (room : L*(3*x) ≤ old b) (hit : Touch b n x) : 3^521*n ≤ x := by
  obtain ⟨w,rfl⟩ := dvd
  have wp : 0 < w := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at xp;omega)
  rw [←Nat.mul_assoc 3,←pow_succ'] at room
  have fit : K*(2^856*w) ≤ old b := by
    rw [←Nat.mul_assoc]
    rw [←Nat.mul_assoc L] at room
    exact (Nat.mul_le_mul_right w (by decide +kernel : K*2^856 ≤ L*3^(521+1))).trans room
  exact Nat.mul_le_mul_left _ (barrier q wp (by decide : 17 ≤ 521) fit room hit)

def Clear (b n r : ℕ) : Prop :=
  ∀ x, 0<x → x≤r*n → 3^521 ∣ x → ¬Touch b n x

theorem clean (q : Origin old b n) {r : ℕ} (cap : r < 3^521)
    (budget : L*(3*(r*n)) ≤ old b) : Clear b n r := by
  intro x xp le dvd hit
  have room := (Nat.mul_le_mul_left L (Nat.mul_le_mul_left 3 le)).trans budget
  have np : 0 < n := by have := q.root.1;omega
  exact (Nat.mul_lt_mul_of_pos_right cap np).not_ge ((triple q xp dvd room hit).trans le)

theorem ray29 (q : Origin old (B b) n) : Clear (B b) n 45 := by
  apply clean q (by decide +kernel)
  rw [price29]
  have := near_bound q (near29 b)
  exact Nat.mul_le_mul_left _ (by omega)

theorem ray40 (q : Origin old (buyer b) n) : Clear (buyer b) n 505 := by
  apply clean q (by decide +kernel)
  rw [original_buyer]
  have := near_bound q (near40 b)
  exact Nat.mul_le_mul_left _ (by omega)

theorem avoid {r i : ℕ} (ok : Clear b n r)
    (pos : 0 < x) (le : x ≤ r*n) (dv : 3^521 ∣ x)
    (a : Along old b n w) :
    shortcutStep^[i] w ≠ x-1 ∧ shortcutStep^[i] w ≠ x ∧ shortcutStep^[i] w ≠ 1+x := by
  have h : Along old b n (shortcutStep^[i] w) :=
    fun P inv low => (a P inv low).trans (Row314PositiveFloor.line inv i w)
  have bad := ok x pos le dv
  exact ⟨fun e => bad (.inl (e ▸ h)),fun e => bad (.inr (.inl (e ▸ h))),
    fun e => bad (.inr (.inr (e ▸ h)))⟩

theorem support (v : Row314CriticalTransfer.Valid b) {r : ℕ}
    (free : ∀ n, Origin old b n → Clear b n r)
    (meet : ∀ n, Origin old b n → ∃ x, 0<x ∧ x≤r*n ∧ 3^521 ∣ x ∧ Touch b n x) :
    Supports old b (old b) := by
  intro P i l
  by_contra no
  obtain ⟨n,q,_⟩ := Row314OrbitRank.assigned
    (show Active old b from ⟨v,P,i,l,no⟩)
  obtain ⟨x,p,h,d,t⟩ := meet n q
  exact free n q x p h d t

#print axioms barrier
#print axioms triple
#print axioms clean
#print axioms ray29
#print axioms ray40
#print axioms avoid
#print axioms support
end CollatzConjecture.Row314PhaseCut
