import Collatz.Ledger.Row314PrepaidFrontier

namespace CollatzConjecture.Row314PrepaidRay12

open Row314BatchRationalReturns (Returns arm)
open Row314PrepaidFrontier (old rank buyer helper NewPurchase)
open Row314PrepaidRank (Certificate)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank

set_option exponentiation.threshold 22000
set_option maxRecDepth 30000

/-- Exact integer test for a proposed number of two-step laps on ray 12.
    The fee of the constant term is included, so the first positive parameter
    is already covered. -/
def fits (n : ℕ) : Bool := decide
  ((2:ℕ)^4096*64900246699+2^4096*(2^162*3^n)<2^(162+2*n))

theorem selected : fits 10000=true := by decide +kernel

private theorem scaled {K a s q small large : ℕ}
    (room : K*a+K*small<large) (sp : 0<s) (qp : 0<q) :
    K*(a+s*(small*q))<a+s*(large*q) := by
  have pos := Nat.mul_pos sp qp
  have gap := Nat.mul_lt_mul_of_pos_right room pos
  rw [Nat.add_mul] at gap
  have head := Nat.le_mul_of_pos_right (K*a) pos
  rw [show K*(a+s*(small*q))=K*a+(K*small)*(s*q) by ring,
    show a+s*(large*q)=a+large*(s*q) by ac_rfl]
  omega

private theorem certify {a s j n q : ℕ} {W : ℕ → ℕ}
    (ap : 0<a) (sp : 0<s) (qp : 0<q)
    (unit : ∀ u,(a+s*u)%9=1) (fee : ∀ u,W (a+s*u)≤2^4096*(a+s*u))
    (budget : 2^4096*a+2^4096*(2^j*3^n)<2^(j+2*n))
    (lo : Returns 1 (a:ℤ) j 2 1) (hi : Returns 1 (9*(a:ℤ)-1) j 2 1) :
    Certificate W (a+s*(2^(j+2*n)*q)) := by
  let x := a+s*(2^(j+2*n)*q)
  let c := a+s*((2^j*3^n)*q)
  have cp : 0<c := Nat.add_pos_left ap _
  have xp : 0<x := Nat.add_pos_left ap _
  have pay : W c<x := (fee _).trans_lt (scaled budget sp qp)
  have lo' : Returns 1 (a:ℤ) j (2*n) n := by
    simpa only [one_mul] using Row314RationalLoopPowers.repeated lo n
  have hi' : Returns 1 (9*(a:ℤ)-1) j (2*n) n := by
    simpa only [one_mul] using Row314RationalLoopPowers.repeated hi n
  have low := arm (b:=x) (c:=c) (t:=(s:ℤ)*q) (by decide : (1:ℤ)%2=1) lo'
    (by dsimp only [x]; push_cast; ring) (by dsimp only [c]; push_cast; ring)
  have high := arm (b:=9*x-1) (c:=9*c-1) (t:=9*(s:ℤ)*q) (by decide : (1:ℤ)%2=1) hi'
    (by rw [Nat.cast_sub (by omega)]; dsimp only [x]; push_cast; ring)
    (by rw [Nat.cast_sub (by omega)]; dsimp only [c]; push_cast; ring)
  intro P inv below
  exact (meet_labels inv low).trans ((below c cp (unit _) pay).trans (meet_labels inv high).symm)

/-- Every lap count accepted by the executable test makes the side-row
    helper provable at an absolute budget equal to its physical value. -/
theorem helper_certificate {n : ℕ} (ok : fits n=true) (z : ℕ) :
    Certificate old (helper (2^(162+2*n)*(z+1))) := by
  obtain ⟨lo,hi⟩ := Row314SideRowLinearPrice.centers
  exact certify (a:=64900246699) (s:=36691771392) (by decide) (by decide) (Nat.succ_pos z)
    (fun u => by omega) (fun u => Row314SideRowLinearPrice.crossed_price (by omega))
    (of_decide_eq_true ok) lo hi

private theorem purchase {t : ℕ} (cert : Certificate old (helper t)) :
    ¬old (helper t)<old (buyer t) ∧ rank (helper t)=helper t ∧
      rank (helper t)<rank (buyer t) ∧ NewPurchase (buyer t) := by
  have denied : ¬old (helper t)<old (buyer t) := (Row314BatchSideRowBudget.ray12 Extra t).1
  have floorB : buyer t≤old (buyer t) := Row314BatchMixedPrice.physical Extra (by unfold buyer; omega)
  have smaller : helper t<buyer t := by unfold helper buyer; omega
  have floorC := smaller.le.trans (floorB.trans (Nat.le_of_not_gt denied))
  have paid := Row314PrepaidRank.purchase floorC floorB cert smaller
  refine ⟨denied,Row314PrepaidRank.at_prepaid floorC cert,paid,helper t,by unfold helper; omega,
    by unfold helper; omega,denied,paid,?_⟩
  intro P inv hc
  let r : Row314Ray12UnitReentry.Receipt := ⟨⟨64900246699,36691771392⟩,24,true⟩
  have mem : r ∈ Row314Ray12UnitReentry.gates := .tail _ (.tail _ (.head _))
  exact (Row314Ray12UnitReentry.reentry mem t inv).2.2.2.mpr hc

/-- On this explicit infinite parameter class, the same formerly unaffordable
    side-row edge buys the actual ray-12 comparison at the successor rank. -/
theorem paid (z : ℕ) :
    let t := 2^20162*(z+1)
    ¬old (helper t)<old (buyer t) ∧ rank (helper t)=helper t ∧
      rank (helper t)<rank (buyer t) ∧ NewPurchase (buyer t) :=
  purchase (helper_certificate selected z)

#print axioms selected
#print axioms helper_certificate
#print axioms paid
end CollatzConjecture.Row314PrepaidRay12
