import Collatz.Ledger.PowerPairedFivePrice

/-!
# Two minima in the same predicate

The second minimum has no budget cap on height. A missing B is used
only to bound the base. At a tie, test a panel at height k before
testing the transition from 3^k r-1 to 3^(k+1) r-1.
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

structure FirstFive (s : Data) (r n : ℕ) : Prop where
  odd : r%2=1
  unit : r%3≠0
  small : 2^40*r ≤ s.m
  floor : 24≤n
  bad : ¬FivePanel s.P (3^n*r)
  before : ∀ i, 1 ≤ i → i < n → FivePanel s.P (3^i*r)
  lower : ∀ v i, v%2=1 → v < r → 1 ≤ i → FivePanel s.P (3^i*v)

theorem first_five (d : U s) (b : 2^40*u ≤ s.m) (g : FiveFirst s u k) :
    ∃ r n, r≤u ∧ (r=u → n≤k) ∧ FirstFive s r n := by
  classical
  have a : ∃ r, r%2=1 ∧ ∃ i, 1 ≤ i ∧ ¬FivePanel s.P (3^i*r) :=
    ⟨u,g.odd,k,by have := g.floor;omega,g.bad⟩
  let r := Nat.find a
  obtain ⟨po,c⟩ : r%2=1 ∧ ∃ i, 1 ≤ i ∧ ¬FivePanel s.P (3^i*r) := Nat.find_spec a
  have le : r≤u := Nat.find_min' a ⟨g.odd,k,by have := g.floor;omega,g.bad⟩
  have small := (Nat.mul_le_mul_left _ le).trans b
  have lower : ∀ v j, v%2=1 → v < r → 1 ≤ j → FivePanel s.P (3^j*v) := by
    intro v j hv vl jp
    by_contra no
    exact Nat.find_min a vl ⟨hv,j,jp,no⟩
  let n := Nat.find c
  obtain ⟨p,f⟩ : 1≤n ∧ ¬FivePanel s.P (3^n*r) := Nat.find_spec c
  have hi : 24≤n := by
    by_contra! z₀
    exact f (pay_small_panel d (by omega) p (by omega) small)
  refine ⟨r,n,le,?_,⟨po,?_,small,hi,f,?_,lower⟩⟩
  · intro eq
    exact Nat.find_min' c ⟨by have := g.floor;omega,by rw [eq];exact g.bad⟩
  · intro div
    obtain ⟨v,hv⟩ := Nat.dvd_of_mod_eq_zero div
    have l := lower v (n+1) (by omega) (by omega) (by omega)
    rw [pow_succ,mul_assoc,←hv] at l
    exact f l
  intro i pos lt
  by_contra no
  exact Nat.find_min c lt ⟨pos,no⟩

theorem joint_minima (d : U s) (g : Reverse s q) :
    ∃ t k r n, FirstColumn s t k ∧ FirstFive s r n ∧ r≤q := by
  obtain ⟨t,k,f⟩:=first_column d
  obtain ⟨e,u,j,_,_,eq,_,_,_,w,_⟩:=ReversePanel d g
  have v : u≤q := by rw [eq];exact Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨r,n,c,_,m⟩:=first_five d ((Nat.mul_le_mul_left _ v).trans g.price.small) w
  exact ⟨t,k,r,n,f,m,c.trans v⟩

theorem FirstColumn.line (f : FirstColumn s t k) (d : U s) (p : 0<r)
    (before : r < toll t ∨ (r=toll t ∧ n≤k)) (o : 1≤n) :
    s.P (3^n*r-1) := by
  have up : 2≤2^n*r := (show 2≤2^n by
    simpa using Nat.pow_le_pow_right (by decide : 0<2) o).trans
      (Nat.le_mul_of_pos_right _ p)
  apply (minus_line d.frame.inv n r p).mp
  by_contra no
  have a : 2^n*r-1+1=2^n*r := by omega
  rcases before with lt|⟨eq,b⟩
  · exact Nat.not_le_of_lt lt (f.toLowest.twos d (by omega) no a)
  rw [eq] at a no up
  have c := f.first _ n (by omega) no a
  omega

theorem FirstFive.row (g : FirstFive s r n) (d : U s) (f : FirstColumn s t k)
    (a : r < toll t ∨ (r=toll t ∧ n≤k)) : FiveRow s.P (3^n*r) := by
  have o:=g.odd
  have p : 0<r := by omega
  have l:=g.floor
  have paid := f.line d p a (by omega)
  obtain ⟨i,rfl⟩ : ∃ i, n=i+2 := ⟨n-2,by omega⟩
  have low : 3≤3^i*r := (show 3≤3^i by
    simpa using Nat.pow_le_pow_right (by decide : 0<3) (by omega : 1 ≤ i)).trans
      (Nat.le_mul_of_pos_right _ p)
  have hl : 3^(i+2)*r=9*(3^i*r) := by ring
  have hu : 3^(i+2)*r=3*(3^(i+1)*r) := by ring
  have h₁ : 3^(i+2)*r/3=3^(i+1)*r := by omega
  have h₂ : 3^(i+2)*r/9=3^i*r := by omega
  have prev:=g.before (i+1) (by omega) (by omega)
  refine ⟨odd_three o _,⟨_,hl⟩,by omega,?_,?_,paid,?_,by rwa [h₁],g.bad⟩
  · rw [h₂]
    rw [hl] at paid
    exact (minus_line d.frame.inv 2 (3^i*r) (by omega)).mpr paid
  · rw [h₁]
    rw [hu] at paid
    exact (minus_line d.frame.inv 1 (3^(i+1)*r) (by positivity)).mpr paid
  rw [hu]
  exact (five_clock d.frame.inv (odd_three o (i+1))).mpr prev.2.2

theorem FirstColumn.deep (f : FirstColumn s t k) (d : U s)
    (c : 2^40*toll t ≤ s.m) : 40≤k := by
  have p := toll_pos t
  have a : 2 ≤ 2^(k+1)*toll t := by
    have h : 0<2^k*toll t := by positivity
    rw [pow_succ',mul_assoc]
    omega
  by_contra! l
  have b := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : k+1≤40))).trans c
  exact f.physical.2.1 (d.frame.first.earlier _ (by omega) (by omega))

theorem FirstFive.column (g : FirstFive s r n) (d : U s) (f : FirstColumn s t k)
    (a : toll t < r ∨ (r=toll t ∧ k<n)) :
    40≤k ∧ ∀ i, 1 ≤ i → i ≤ k → FivePanel s.P (3^i*toll t) := by
  have u := toll_odd t
  refine ⟨f.deep d ((Nat.mul_le_mul_left _ (show toll t≤r by omega)).trans g.small),?_⟩
  intro i p b
  rcases a with lt|⟨eq,h⟩
  · exact g.lower _ _ u lt p
  rw [←eq]
  exact g.before _ p (by omega)

#print axioms first_five
#print axioms joint_minima
#print axioms FirstColumn.line
#print axioms FirstFive.row
#print axioms FirstColumn.deep
#print axioms FirstFive.column
end CollatzConjecture.PowerPairedPropagation
