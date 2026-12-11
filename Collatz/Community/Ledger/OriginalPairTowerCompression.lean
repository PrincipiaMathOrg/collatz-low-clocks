import Collatz.Community.Ledger.OriginalPairDoublingTransfer

/-! # Three-step compression of power-of-two comparisons

For an odd crest, three ordinary shortcut steps turn the entire family
of upper towers into iterates of one map, either nine times the input
plus one or nine times the input minus one. The resulting meeting is
equivalent to coupling the original pair to its power-of-two dilation.
-/
namespace CollatzConjecture.OriginalPairTowerCompression

open Function
open TriplingProfile214ThickOriginalS (T)
open OriginalSinglePairReduction (Coupled upper)
open OriginalParentReturnWords (Meet)
open OriginalPairDoublingTransfer (crest scale_iff)
open private tails from Collatz.Community.Ledger.OriginalPairDoublingTransfer

/-- The third ordinary iterate of the lower tower at an odd crest. -/
def base (h : ℕ) : ℕ :=
  if h%8=1 then (h-1)/8 else if h%8=3 then (3*h-1)/8 else
  if h%8=5 then (3*h+1)/8 else (9*h+1)/8

/-- The signed affine map selected by the crest. -/
def step (h x : ℕ) : ℕ := if h%8<4 then 9*x+1 else 9*x-1

/-- The number of affine steps remaining from an upper power of three. -/
def index (h r : ℕ) : ℕ := if h%4=1 then (r+1)/2 else r/2

private theorem phases {h : ℕ} (odd : Odd h) :
    h%8=1 ∨ h%8=3 ∨ h%8=5 ∨ h%8=7 := by
  have := Nat.odd_iff.mp odd
  omega

/-- The lower endpoint is already the chart's base at the third clock. -/
theorem head {h : ℕ} (odd : Odd h) : T^[3] (h-1)=base h := by
  have oh := Nat.odd_iff.mp odd
  rw [show h-1=(h%8-1)+2^3*(h/8) by omega,shortcutIterate_add_pow]
  rcases phases odd with a|a|a|a
  · rw [a]
    change 0+1*(h/8)=base h
    simp [base,a]
    omega
  · rw [a]
    change 1+3*(h/8)=base h
    simp [base,a]
    omega
  · rw [a]
    change 2+3*(h/8)=base h
    simp [base,a]
    omega
  · rw [a]
    change 8+9*(h/8)=base h
    simp [base,a]
    omega

private theorem triple_base {h : ℕ} (odd : Odd h) :
    base (3*h)=(step h)^[index h 1] (base h) := by
  rcases phases odd with a|a|a|a
  · have b : (3*h)%8=3 := by omega
    simp [base,step,index,a,b,show h%4=1 by omega]
    omega
  · have b : (3*h)%8=1 := by omega
    simp [base,index,a,b,show h%4≠1 by omega]
  · have b : (3*h)%8=7 := by omega
    simp [base,step,index,a,b,show h%4=1 by omega]
    omega
  · have b : (3*h)%8=5 := by omega
    simp [base,index,a,b,show h%4≠1 by omega]
    omega

private theorem nine_base {h : ℕ} (odd : Odd h) : base (9*h)=step h (base h) := by
  have same : (9*h)%8=h%8 := by omega
  rcases phases odd with a|a|a|a <;> simp [base,step,same,a] <;> omega

/-- For every upper power, three *synchronous ordinary steps* yield
the indicated affine iterate. Both the affine map and its base depend
only on the original crest. -/
theorem tower (r : ℕ) {h : ℕ} (odd : Odd h) :
    T^[3] (3^r*h-1)=(step h)^[index h r] (base h) := by
  induction r using Nat.twoStepInduction generalizing h with
  | zero =>
    simpa [index] using head odd
  | one =>
    simpa only [pow_one] using (head ((by decide : Odd (3:ℕ)).mul odd)).trans (triple_base odd)
  | more r ih _ =>
    rw [show 3^(r+2)*h=3^r*(9*h) by rw [pow_add];ring,
      ih ((by decide : Odd (9:ℕ)).mul odd),nine_base odd]
    have s : step (9*h)=step h := by
      funext x
      simp only [step,show (9*h)%8=h%8 by omega]
    have i : index (9*h) r=index h r := by
      simp only [index,show (9*h)%4=h%4 by omega]
    have p : index h (r+2)=index h r+1 := by unfold index;split <;> omega
    rw [s,i,p,iterate_succ_apply]

/-- The two signs have respective multiplicative coordinates 8x+1 and 8x−1. -/
def coordinate (h x : ℕ) : ℕ := if h%8<4 then 8*x+1 else 8*x-1

/-- An arbitrary affine clock multiplies its signed coordinate by the exact
power of nine. -/
theorem coordinate_iterate (h x j : ℕ) :
    coordinate h ((step h)^[j] x)=9^j*coordinate h x := by
  have one (z : ℕ) : coordinate h (step h z)=9*coordinate h z := by
    unfold coordinate step
    split <;> omega
  induction j with
  | zero => simp
  | succ j ih => rw [iterate_succ_apply',one,ih,pow_succ];ring

/-- Exact comparison with the genuine original-pair dilation for any
power of two and any odd cofactor in the parent. -/
theorem coupled_iff (r : ℕ) {B d u : ℕ} (form : B=2^d*u) (odd : Odd u) :
    Coupled B (2^r*B) ↔
      Meet (base (crest d u)) ((step (crest d u))^[index (crest d u) r] (base (crest d u))) := by
  have ho : Odd (crest d u) := ((by decide : Odd (3:ℕ)).pow).mul ((by decide : Odd (9:ℕ)).mul odd)
  exact (scale_iff r form odd.pos).trans (tails (head ho) (tower r ho))

/-- At a ternary-multiple crest the entire signed affine orbit keeps one
ternary residue, including its initial value. -/
theorem same_residue (j : ℕ) {h : ℕ} (odd : Odd h) (ternary : h%9=0) :
    ((step h)^[j] (base h))%9=if h%8<4 then 1 else 8 := by
  have start : (base h)%9=if h%8<4 then 1 else 8 := by
    rcases phases odd with a|a|a|a <;> simp [base,a] <;> omega
  induction j with
  | zero => exact start
  | succ j ih =>
    rw [iterate_succ_apply']
    let x:=(step h)^[j] (base h)
    change step h x%9=_
    change x%9=_ at ih
    by_cases plus : h%8<4
    · have eqn : step h x=9*x+1 := ite_eq_left plus
      rw [eqn,ite_eq_left plus]
      omega
    · have eqn : step h x=9*x-1 := ite_eq_right plus
      rw [eqn,ite_eq_right plus]
      rw [ite_eq_right plus] at ih
      omega

/-- An admitted original pair has residues one and eight modulo nine.
The endpoints produced by compression at a genuine crest have the same
residue, so a literal identification in either orientation is impossible. -/
theorem no_literal_pair (j : ℕ) {h c : ℕ} (odd : Odd h) (ternary : h%9=0)
    (admitted : c%9=1) :
    ¬((base h=c ∧ (step h)^[j] (base h)=upper c) ∨
      (base h=upper c ∧ (step h)^[j] (base h)=c)) := by
  have first := same_residue 0 odd ternary
  have last := same_residue j odd ternary
  change base h%9=_ at first
  have incompatible : upper c%9=8 := by unfold upper;omega
  rintro (⟨l,r⟩|⟨l,r⟩) <;> rw [l] at first <;> rw [r] at last <;> omega

#print axioms tower
#print axioms coordinate_iterate
#print axioms coupled_iff
#print axioms no_literal_pair
end CollatzConjecture.OriginalPairTowerCompression
