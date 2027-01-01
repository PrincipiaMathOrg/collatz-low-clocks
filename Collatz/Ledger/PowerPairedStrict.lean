import Collatz.Ledger.PowerPairedMixData

/-!
# The crossing at every strict trit height on 15 modulo 24

For an odd cofactor u and h ≥ 0 put a=3^h u. A missing witness with
9w+1 in {128,256}·4^h u forces x ≤ a. In particular no call uses the
strict trit edge at x itself.
-/
namespace CollatzConjecture.PowerPairedStrict
open PowerPairTransfer (Inv)
open PowerBoundaryQuartet (halves)
open PowerSixShort (turn)
open PowerSixBand (First)
open PowerShortWitness (Missing)
open PowerPairedHeight (Early Index odd_three missing_iff)
open PowerPairedMix (trit Grant base nine)
open PowerTritFirst (Prior)
set_option maxHeartbeats 5600000
set_option maxRecDepth 65000

structure Room (P : ℕ → Prop) (m w x : ℕ) : Prop where
  inv : Inv P
  first : First P m
  early : Early P w
  prior : Prior P x

variable {P : ℕ → Prop} {m w x h u q a : ℕ}

theorem cost (r : Room P m w x) (c : m%24=15) : x ≤ m ∨ w ≤ 17*m := by
  by_contra! bad
  have f : Grant base P m := by
    constructor
    · intro a pos e
      change a+1 ≤ 1*m at e
      exact r.first.earlier _ pos (by omega)
    · intro a e
      change a ≤ 1*m at e
      exact trit r.inv r.prior (by omega)
    intro a o e
    change 1*a+0 ≤ 17*m at e
    exact r.early _ o (by omega)
  have g:=PowerPairedMix.fifteen (m/24) P r.inv
  rw [show PowerShortTree.val 24 15 (m/24)=m by unfold PowerShortTree.val;omega] at g
  exact r.first.missing (g f)

theorem fork (i : Inv P) (o : q%2=1) (l : P (q-1)) (g : P (2*q+1)) : P q := by
  rcases PowerSixTriple.triple i o with e|e
  · apply e.mpr
    apply (halves i _).mp
    rwa [show 2*(q/2)=q-1 by omega]
  exact e.mpr g

theorem together (i : Inv P) (e : q%8=1) : P q ↔ P (2*q+1) := by
  obtain ⟨a,rfl⟩ : ∃ a, q=8*a+1 := ⟨q/8,by omega⟩
  have l : P (8*a+1) ↔ P (9*a+2) := by
    rw [turn i (x:=8*a+1) (y:=2*(6*a+1)) (by omega) (by omega),halves i]
    exact turn i (by omega) (by omega)
  have b : P (2*(8*a+1)+1) ↔ P (9*a+2) := by
    rw [turn i (x:=2*(8*a+1)+1) (y:=24*a+5) (by omega) (by omega),
        turn i (x:=24*a+5) (y:=2*(2*(9*a+2))) (by omega) (by omega),halves i,halves i]
  exact l.trans b.symm

theorem first_height (r : Room P m w x) (c : x ≤ m ∨ w ≤ 17*m)
    (o : u%2=1) (e : 9*w+1=128*u) (p : u<x) (g : P (2*(9*u)+1)) : P (9*u) := by
  have bound : 3*u < 4*m := by omega
  by_cases h : u%8=1
  · exact (together r.inv (by omega)).mpr g
  have low : P (2*u-1) := by
    by_cases b : u%4=3
    · apply (PowerSixTriple.lift r.inv (by omega)).mpr
      apply (PowerSixTriple.hit r.inv b).mp
      rw [show u-1=2*(u/2) by omega]
      exact (halves r.inv _).mpr (r.first.earlier _ (by omega) (by omega))
    apply (turn r.inv (x:=2*u-1) (y:=2*(6*(u/4)+1)) (by omega) (by omega)).mpr
    apply (halves r.inv _).mpr
    exact r.early _ (by omega) (by omega)
      (r.first.earlier _ (by omega) (by omega)) (r.first.earlier _ (by omega) (by omega))
  have mid : P (4*u-1) := by
    have a:=r.early ((2*u-1)/3) (by omega) (by omega)
      (r.first.earlier _ (by omega) (by omega))
    rw [show 3*((2*u-1)/3)=2*u-1 by omega,show 6*((2*u-1)/3)+1=4*u-1 by omega] at a
    exact a low
  exact fork r.inv (by omega) ((Row314TowerZero.minus_line r.inv 2 u (by omega)).mp mid) g

theorem middle_height (r : Room P m w x) (c : x ≤ m ∨ w ≤ 17*m)
    (o : u%2=1) (e : 9*w+1=512*u) (p : 3*u<x) (g : P (2*(27*u)+1)) : P (27*u) := by
  have bound : 3*u ≤ m := by omega
  by_cases a : 3*u=m
  · apply r.prior u (by omega) o
    rw [show 9*u=3*m by omega]
    exact (PowerTriplingBand.at_first r.inv r.first).paid
  have f : Grant nine P u := by
    constructor
    · intro b pos l
      change b+0 ≤ 3*u at l
      exact r.first.earlier _ pos (by omega)
    · intro b l
      change b ≤ 3*u at l
      exact trit r.inv r.prior (by omega)
    intro b y l
    change 9*b+2 ≤ 512*u at l
    exact r.early _ y (by omega)
  have v:=PowerPairedMix.seventeen (u/18) P r.inv
  rw [show PowerShortTree.val 18 17 (u/18)=u by unfold PowerShortTree.val;omega] at v
  rcases v f with ans|l
  · exact ans
  exact fork r.inv (by omega) ((Row314TowerZero.minus_line r.inv 3 u (by omega)).mp l) g

theorem climb (r : Room P m w x) (o : u%2=1) (c : 9*u ≤ m)
    (pos : 1 ≤ h) (p : 3^h*u<x) : P (9*(3^h*u)) := by
  induction h with
  | zero => omega
  | succ h ih =>
    rw [pow_succ',Nat.mul_assoc] at p ⊢
    rw [show 9*(3*(3^h*u))=27*(3^h*u) by omega]
    by_cases z : h=0
    · subst h
      simp only [pow_zero,one_mul] at p ⊢
      rcases c.eq_or_lt with e|e
      · rw [show 27*u=3*m by omega]
        exact (PowerTriplingBand.at_first r.inv r.first).paid
      exact r.prior u (by omega) o (r.first.earlier _ (by omega) e)
    exact r.prior _ (by omega) (odd_three o h) (ih (by omega) (by omega))

theorem pay_q (r : Room P m w x) (c : x ≤ m ∨ w ≤ 17*m) (o : u%2=1)
    (e : 9*w+1=128*(4^h*u)) (p : 3^h*u<x)
    (g : P (2*(9*(3^h*u))+1)) : P (9*(3^h*u)) := by
  by_cases z : h=0
  · subst h
    simp only [pow_zero,one_mul] at g p e ⊢
    exact first_height r c o e p g
  by_cases y : h=1
  · subst h
    simp only [pow_one] at g p e ⊢
    rw [show 9*(3*u)=27*u by omega] at g ⊢
    exact middle_height r c o (by omega) p g
  have a:=Nat.mul_le_mul_right u (Nat.pow_le_pow_right (show 0<3 by decide) (show 2≤h by omega))
  have b:=Nat.mul_le_mul_right u (Nat.pow_le_pow_right (show 0<4 by decide) (show 2≤h by omega))
  norm_num at a b
  exact climb r o (by omega) (by omega) p

theorem price (o : u%2=1) (e : 9*w+1=128*(4^h*u)) : 9*(3^h*u)<w := by
  have l:=Nat.mul_le_mul_right u (Nat.pow_le_pow_left (show 3 ≤ 4 by decide) h)
  have a:=Nat.le_mul_of_pos_left u (show 0<3^h by positivity)
  omega

theorem false_branch (r : Room P m w x) (c : x ≤ m ∨ w ≤ 17*m)
    (s : Missing P w) (o : u%2=1) (e : 9*w+1=128*(4^h*u)) : x ≤ 3^h*u := by
  by_contra! p
  have ix : Index false (h+2) u w := by
    change 9*w+1=4^(h+2+1)*(2*u)
    rw [e,pow_succ,pow_add]
    ring
  obtain ⟨_,g,bad⟩:=(missing_iff r.inv o ix).mp s
  change P (2*(3^(h+2)*u)+1) at g
  change ¬P (2*(3^(h+2+1)*u)+1) at bad
  rw [show 3^(h+2)*u=9*(3^h*u) by rw [pow_add];ring] at g
  rw [show 2*(3^(h+2+1)*u)=6*(9*(3^h*u)) by rw [pow_succ,pow_add];ring] at bad
  have q:=pay_q r c o e p g
  apply bad
  apply r.early _ (by have a:=odd_three o h;omega) (price o e) q
  rw [show 3*(9*(3^h*u))=27*(3^h*u) by omega]
  exact r.prior _ p (odd_three o h) q

theorem true_branch (r : Room P m w x)
    (s : Missing P w) (o : u%2=1) (e : 9*w+1=256*(4^h*u)) : x ≤ 3^h*u := by
  by_contra! p
  have ix : Index true (h+2) u w := by
    change 9*w+1=4^(h+2+1)*(4*u)
    rw [e,pow_succ,pow_add]
    ring
  obtain ⟨_,g,bad⟩:=(missing_iff r.inv o ix).mp s
  change P (3^(h+2)*u) at g
  change ¬P (3^(h+2+1)*u) at bad
  rw [show 3^(h+2)*u=9*(3^h*u) by rw [pow_add];ring] at g
  rw [show 3^(h+2+1)*u=27*(3^h*u) by rw [pow_succ,pow_add];ring] at bad
  exact bad (r.prior _ p (odd_three o h) g)

#print axioms cost
#print axioms fork
#print axioms together
#print axioms first_height
#print axioms middle_height
#print axioms climb
#print axioms pay_q
#print axioms price
#print axioms false_branch
#print axioms true_branch
end CollatzConjecture.PowerPairedStrict
