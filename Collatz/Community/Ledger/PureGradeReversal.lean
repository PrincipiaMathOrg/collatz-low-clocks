import Collatz.Community.Ledger.Original54HeightOneBook
import Collatz.Community.Ledger.Zero81HeightThreeCells
import Mathlib.Data.Nat.ModEq
namespace CollatzConjecture.PureGradeReversal
open Function
open Zero81HeightThreeCells (Cell b db B C donorRow physical height)
open Original54HeightOneBook (pair)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option maxHeartbeats 1500000
set_option maxRecDepth 24000
def good (w : Cell) : Bool := decide (w.k<w.stride ∧ 0<w.c ∧ w.c<b w ∧ w.dc≤db w ∧
  (w.c%1152=91 ∨ w.c%1152=667) ∧ w.dc%1152=0 ∧ w.period=w.stride ∧ 0<w.period ∧ w.first<w.period ∧
  Nat.powMod 2 (812+66*w.first) (db w)=b w+12 ∧
  ( (b w+12)*Nat.powMod 2 (66*w.period) (db w))%(db w)=b w+12 ∧
  pair w.l w.lp w.c (if w.flipped then 9*b w-1 else b w) w.dc (if w.flipped then 9*db w else db w) ∧
  pair w.h w.hp (9*w.c-1) (if w.flipped then b w else 9*b w-1) (9*w.dc) (if w.flipped then db w else 9*db w))

theorem values {w : Cell} (ok : good w=true) (n : ℕ) : 0<C w n ∧ C w n<B w n ∧
    (C w n)%9=1 ∧ MersenneFiveWords.normal (C w n) ∧ MersenneFiveWords.normal (B w n) := by
  obtain ⟨_,p,lt,le,addr,step,_⟩:=of_decide_eq_true ok
  have ds : (w.dc*n)%1152=0 := by rw [Nat.mul_mod,step];simp
  have rr : (C w n)%1152=w.c%1152 := by unfold C;rw [Nat.add_mod,ds];simp
  obtain ⟨row,unit⟩:=donorRow _ (rr ▸ addr)
  exact ⟨Nat.add_pos_left p _,Nat.add_lt_add_of_lt_of_le lt (Nat.mul_le_mul_right n le),unit,row,physical w n ▸ (height _).1⟩

private theorem nine (x y n : ℕ) (pos : 0<x) : 9*x-1+9*y*n=9*(x+y*n)-1 := by
  rw [Nat.mul_add,←Nat.mul_assoc];omega

theorem contacts {w : Cell} (ok : good w=true) (n : ℕ) :
    shortcutStep^[w.l] (C w n)=shortcutStep^[w.lp] (if w.flipped then 9*B w n-1 else B w n) ∧
    shortcutStep^[w.h] (9*C w n-1)=shortcutStep^[w.hp] (if w.flipped then B w n else 9*B w n-1) := by
  obtain ⟨_,pos,_,_,_,_,_,_,_,_,_,lo,hi⟩:=of_decide_eq_true ok
  have p : 0<b w := by unfold b;omega
  have l:=lift lo n
  have h:=lift hi n
  cases tag:w.flipped <;> simp only [tag,Bool.false_eq_true,ite_false,ite_true] at l h ⊢ <;>
    unfold C B <;> rw [←nine w.c w.dc n pos,←nine (b w) (db w) n p] <;> exact ⟨l,h⟩

private theorem ordinary {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (k x : ℕ) :
    P x↔P (shortcutStep^[k] x) := by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [iterate_succ_apply'];exact ih.trans (inv _)

theorem transfer {w : Cell} (ok : good w=true) {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (n : ℕ) (donor : P (C w n)↔P (9*C w n-1)) : P (B w n)↔P (9*B w n-1) := by
  obtain ⟨l,h⟩:=contacts ok n
  have eqof {i j x y : ℕ} (meet : shortcutStep^[i] x=shortcutStep^[j] y) : P x↔P y := by
    have eq:=ordinary inv i x;rw [meet] at eq;exact eq.trans (ordinary inv j y).symm
  cases tag:w.flipped <;> simp only [tag,Bool.false_eq_true,ite_false,ite_true] at l h
  · exact (eqof l).symm.trans (donor.trans (eqof h))
  · exact (eqof h).symm.trans (donor.symm.trans (eqof l))

theorem power {w : Cell} (ok : good w=true) (u : ℕ) :
    ∃ n,2^(812+66*(w.first+w.period*u))=B w n+12 := by
  obtain ⟨bound,_,_,_,_,_,_,_,_,init,step,_⟩:=of_decide_eq_true ok
  let x:=b w+12
  let m:=db w
  have sm : x < m := by unfold x m b db;omega
  have base : 2^(812+66*w.first) ≡ x [MOD m] := by
    change _%m=x%m
    rw [Nat.mod_eq_of_lt sm]
    exact (Nat.powMod_def ..).symm.trans init
  have jump : x*2^(66*w.period) ≡ x [MOD m] := by
    have modpow : 2^(66*w.period) ≡ Nat.powMod 2 (66*w.period) m [MOD m] :=
      by rw [Nat.powMod_def];exact (Nat.mod_modEq ..).symm
    have hh : (x*Nat.powMod 2 (66*w.period) m)%m=x%m := step.trans (Nat.mod_eq_of_lt sm).symm
    exact (modpow.mul_left x).trans hh
  have phase : 2^(812+66*(w.first+w.period*u)) ≡ x [MOD m] := by
    induction u with
    | zero=>simpa using base
    | succ u ih=>
      rw [show 812+66*(w.first+w.period*(u+1))=(812+66*(w.first+w.period*u))+66*w.period by ring,pow_add]
      exact (ih.mul_right _).trans jump
  let y:=2^(812+66*(w.first+w.period*u))
  have hr : y%m=x := Eq.trans phase (Nat.mod_eq_of_lt sm)
  have split:=Nat.mod_add_div y m
  rw [hr] at split
  use y/m
  change y=b w+db w*(y/m)+12
  change b w+12+db w*(y/m)=y at split
  omega
#print axioms values
#print axioms contacts
#print axioms power
#print axioms transfer
end CollatzConjecture.PureGradeReversal
