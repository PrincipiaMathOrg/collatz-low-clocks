import Collatz.Ledger.PowerPairedFivePanel

/-!
# First failed panel at the least odd base

Smaller odd bases are available up to their own budget even when their
height exceeds the selected one. The first base has no factor of three.
-/
namespace CollatzConjecture.PowerPairedPropagation
open PowerPairedGaps (Data U Reverse Pinned)
open PowerCofactorJoins (A B left)
open PowerPairedLists (Earlier)
open PowerPairedHeight (odd_three)
open PowerShortWitness (Missing)
open PowerPairedColumn (Exit)
open PowerLeftRay (iterate)
open Row314CriticalTransfer (Inv)
open PowerPairedThird (inv early minfail)
open PowerBoundaryQuartet (halves)
open Row314TowerZero (minus_line zero_line)
open PowerSixShort (turn)
open PowerPairedSlide (half)

set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

variable {s : Data} {P : ℕ → Prop} {q t u v l w a b j i k r x y h z n e X M : ℕ}

structure FiveFirst (s : Data) (r n : ℕ) : Prop where
  odd : r%2=1
  floor : 24≤n
  money : 2^n*r ≤ s.m
  bad : ¬FivePanel s.P (3^n*r)
  before : ∀ i, 1 ≤ i → i < n → FivePanel s.P (3^i*r)

structure FiveLeast (s : Data) (r n : ℕ) : Prop extends FiveFirst s r n where
  unit : r%3≠0
  smaller : ∀ v i, v%2=1 → v < r → 1 ≤ i → 2^i*v ≤ s.m → FivePanel s.P (3^i*v)

def FiveFails (s : Data) (r i : ℕ) :=
  1 ≤ i ∧ 2^i*r ≤ s.m ∧ ¬FivePanel s.P (3^i*r)

theorem five_first (d : U s) (o : r%2=1) (b : 2^40*r ≤ s.m)
    (u : FiveFails s r i) : ∃ n, n ≤ i ∧ FiveFirst s r n := by
  classical
  have a : ∃ j, FiveFails s r j := ⟨_,u⟩
  obtain ⟨p,h,g⟩ := Nat.find_spec a
  refine ⟨_,Nat.find_min' a u,⟨o,?_,h,g,?_⟩⟩
  · by_contra! x
    exact g (pay_small_panel d (by omega) p (by omega) b)
  intro j pos lt
  by_contra no
  exact Nat.find_min a lt ⟨pos,le_trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) lt.le)) h,no⟩

theorem panel_start (d : U s) (o : u%2=1) (b : 2^40*(2^e*u) ≤ s.m)
    (g : ¬s.P (B (2^e*u))) :
    ∃ n, n≤40+e ∧ 3*n≤122+2*e ∧ FiveFirst s u n := by
  obtain ⟨i,p,a,v,r⟩ := panel_of_bad d.frame.inv (by omega) g
  have c : 2^i*u ≤ s.m := by
    rw [←mul_assoc,←pow_add] at b
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) a)).trans b
  have small : 2^40*u ≤ s.m :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) p)).trans c
  obtain ⟨n,h,w⟩ := five_first d o small (i:=i) ⟨by omega,c,r⟩
  exact ⟨n,by omega,by omega,w⟩

theorem five_least (d : U s) (o : u%2=1) (b : 2^40*u ≤ s.m) (h : FiveFirst s u k) :
    ∃ r n, r≤u ∧ (r=u → n≤k) ∧ FiveLeast s r n := by
  classical
  have a : ∃ r, r%2=1 ∧ ∃ i, FiveFails s r i :=
    ⟨u,o,k,by have := h.floor;omega,h.money,h.bad⟩
  let r := Nat.find a
  obtain ⟨po,i,c⟩ : r%2=1 ∧ ∃ i, FiveFails s r i := Nat.find_spec a
  have le : r≤u := Nat.find_min' a ⟨o,k,by have := h.floor;omega,h.money,h.bad⟩
  have lower : ∀ v j, v%2=1 → v < r → 1 ≤ j → 2^j*v ≤ s.m → FivePanel s.P (3^j*v) := by
    intro v j hv vl jp paid
    by_contra no
    exact Nat.find_min a vl ⟨hv,j,jp,paid,no⟩
  obtain ⟨n,_,f⟩ := five_first d po ((Nat.mul_le_mul_left _ le).trans b) c
  have fl := f.floor
  refine ⟨r,n,le,?_,⟨f,?_,lower⟩⟩
  · intro eq
    by_contra! wrong
    exact h.bad (eq ▸ f.before k (by have := h.floor;omega) wrong)
  intro div
  obtain ⟨v,hv⟩ := Nat.dvd_of_mod_eq_zero div
  have c₀ : 2^(n+1)*v ≤ s.m := by
    have z₀:=f.money
    rw [hv] at z₀
    rw [pow_succ,mul_assoc]
    exact (Nat.mul_le_mul_left _ (by omega)).trans z₀
  have g := lower v (n+1) (by omega) (by omega) (by omega) c₀
  rw [pow_succ,mul_assoc,←hv] at g
  exact f.bad g

theorem ReversePanel (d : U s) (w : Reverse s q) :
    ∃ e u k r n, q=2^e*u ∧ u%2=1 ∧ k≤40+e ∧ 3*k≤122+2*e ∧
      FiveFirst s u k ∧ r≤u ∧ (r=u → n≤k) ∧ FiveLeast s r n := by
  have p := w.price.pos
  obtain ⟨e,u,o,eq⟩ := Nat.exists_eq_two_pow_mul_odd p.ne'
  have b := w.price.small
  have g := (d.pin w).located.bad
  rw [eq] at b g
  obtain ⟨k,a,c,f⟩ := panel_start d (Nat.odd_iff.mp o) b g
  have small : 2^40*u ≤ s.m :=
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))).trans b
  obtain ⟨r,n,l,y,z⟩ := five_least d f.odd small f
  exact ⟨e,u,k,r,n,eq,f.odd,a,c,f,l,y,z⟩

#print axioms five_first
#print axioms panel_start
#print axioms five_least
#print axioms ReversePanel
end CollatzConjecture.PowerPairedPropagation
