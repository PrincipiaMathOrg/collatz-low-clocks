import Collatz.Community.Ledger.PureFixedSignedHalvingContact
import Collatz.Community.Ledger.PureSignedOffsetFiniteArrival
import Collatz.Community.Ledger.PureSignedOffsetUpperMagnitude
import Collatz.Community.Ledger.PureSynchronizedOffsetContact

namespace CollatzConjecture.PureSynchronizedHalvingExclusion
open Function ScaledSignedPeriodicPump PureSignedOffsetShape PureSignedOffsetBudget

private theorem relativeBound (p q s d D m : ℤ) (hp : 0 < p)
    (hq : 0 ≤ q) (hs : 0 ≤ s) (half : 2*d ≤ p)
    (rounding : D ≤ s*d+1) (large : 10 ≤ s*p)
    (mag : p*m ≤ q*D) : 5*m ≤ 3*(s*q) := by
  have h := mul_le_mul_of_nonneg_left half hs
  have dBound : 5*D ≤ 3*(s*p) := by linarith [show s*(2*d)=2*(s*d) by ring]
  have prod : p*(5*m) ≤ p*(3*(s*q)) := by
    calc
      _ = 5*(p*m) := by ring
      _ ≤ 5*(q*D) := mul_le_mul_of_nonneg_left mag (by decide)
      _ = q*(5*D) := by ring
      _ ≤ q*(3*(s*p)) := mul_le_mul_of_nonneg_left dBound hq
      _ = _ := by ring
  exact le_of_mul_le_mul_left prod hp

private theorem arrive (A r e f m : ℕ) (x : ℤ)
    (negative : x < 0) (time : 7*r+32 ≤ A)
    (evens : evenClocks A x ≤ r+6) (eh : r+2 ≤ e) (fh : r+2 ≤ f)
    (positive : 0 < m) (small : 5*m ≤ 3*(3:ℕ)^f)
    (magEq : -((step 1)^[A] x) = m)
    (hit : shortcutStep^[r] (3^e-1) = shortcutStep^[r] (3^f-m)) :
    (step 1)^[A] x = -1 := by
  have h := (PureSynchronizedOffsetContact.contact r e f m eh fh positive small hit).2
  have near : m ≤ (2:ℕ)^r := h.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  apply PureSignedOffsetFiniteArrival.reachesFixed A r x negative time evens
  rw [magEq]
  exact_mod_cast near

private theorem subExit (f m y : ℕ) (small : 5*m ≤ 3*(3:ℕ)^f)
    (formula : (y:ℤ) = 3^f-(m:ℤ)) : y = 3^f-m := by
  have le : m ≤ (3:ℕ)^f := by omega
  have cast : (y:ℤ) = ((3^f-m:ℕ):ℤ) := by
    rw [Nat.cast_sub le]
    push_cast
    exact formula
  exact_mod_cast cast

theorem direct (A d δ r : ℕ) (delta : 2 ≤ δ) (normalOffset : 12 ≤ d)
    (fit : d < 2^A) (half : 2*d ≤ 2^A) (size : 8*r+38 ≤ A+δ)
    (halves : 2^r ∣ (3^(A+δ-4)-1)) :
    shortcutStep^[r] (3^(A+δ-4)-1) ≠
      shortcutStep^[r] (shortcutStep^[A] (2^A-d)) := by
  intro hit
  let x := -(d:ℤ)
  let j := evenClocks A x
  let f := A-j
  have budget : δ+j ≤ r+4 :=
    directBudget A d δ r r r (by omega) fit (by omega) le_rfl le_rfl hit
  have time : 7*r+32 ≤ A := by omega
  have neg : x < 0 := by unfold x; omega
  let m := (-((step 1)^[A] x)).toNat
  have negEnd := negative_iter A x neg
  have castM : (m:ℤ) = -((step 1)^[A] x) := Int.toNat_of_nonneg (by omega)
  have mpos : 0 < m := by omega
  have mag : (2:ℤ)^A*(m:ℤ) ≤ 3^f*(d:ℤ) := by
    rw [castM]
    simpa only [f, j, x, neg_neg] using PureSignedOffsetUpperMagnitude.magnitude A x
  have wide : (16:ℤ) ≤ 2^A := by
    exact_mod_cast (Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) (show 4 ≤ A by omega))
  have halfZ : 2*(d:ℤ) ≤ 2^A := by exact_mod_cast half
  have smallZ := relativeBound (2^A) (3^f) 1 d d m (by positivity) (by positivity)
    (by decide) halfZ (by omega) (by omega) mag
  have small : 5*m ≤ 3*(3:ℕ)^f := by
    simp only [one_mul] at smallZ
    exact_mod_cast smallZ
  obtain ⟨formula, _⟩ := fixedOffsetExits A d fit
  rw [slope_eq] at formula
  have yFormula : (shortcutStep^[A] (2^A-d):ℤ) = 3^f-(m:ℤ) := by
    change (shortcutStep^[A] (2^A-d):ℤ) = _ at formula
    rw [castM]
    change _ = (3:ℤ)^(A-evenClocks A (-(d:ℤ))) - -((step 1)^[A] (-(d:ℤ)))
    rw [formula]
    ring
  have exitEq := subExit f m _ small yFormula
  have fh : r+2 ≤ f := by unfold f; omega
  have fixed := arrive A r (A+δ-4) f m x neg time (by omega)
    (by omega) fh mpos small castM.symm (by simpa only [exitEq] using hit)
  exact PureFixedSignedHalvingContact.direct A d δ r delta normalOffset fit
    (by omega) halves fixed hit

theorem crossed (A d δ r : ℕ) (delta : 2 ≤ δ) (normalOffset : 12 ≤ d)
    (fit : d < 2^A) (half : 2*d ≤ 2^A) (size : 8*r+38 ≤ A+δ)
    (halves : 2^r ∣ (3^(A+δ-4)-1)) :
    shortcutStep^[r] (3^(A+δ-4)-1) ≠
      shortcutStep^[r] (shortcutStep^[A] (9*(2^A-d)-1)) := by
  intro hit
  let x := -((9*d+1:ℕ):ℤ)
  let j := evenClocks A x
  let f := 2+(A-j)
  have budget : δ+j ≤ r+6 :=
    crossedBudget A d δ r r r fit (by omega) le_rfl le_rfl hit
  have time : 7*r+32 ≤ A := by omega
  have neg : x < 0 := by unfold x; omega
  let m := (-((step 1)^[A] x)).toNat
  have negEnd := negative_iter A x neg
  have castM : (m:ℤ) = -((step 1)^[A] x) := Int.toNat_of_nonneg (by omega)
  have mpos : 0 < m := by omega
  have mag : (2:ℤ)^A*(m:ℤ) ≤ 3^(A-j)*(9*(d:ℤ)+1) := by
    rw [castM]
    simpa only [j, x, neg_neg, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      using PureSignedOffsetUpperMagnitude.magnitude A x
  have wide : (16:ℤ) ≤ 2^A := by
    exact_mod_cast (Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) (show 4 ≤ A by omega))
  have halfZ : 2*(d:ℤ) ≤ 2^A := by exact_mod_cast half
  have smallZ := relativeBound (2^A) (3^(A-j)) 9 d (9*(d:ℤ)+1) m
    (by positivity) (by positivity) (by decide) halfZ le_rfl (by omega) mag
  have leading : (3:ℤ)^f = 9*3^(A-j) := by unfold f; rw [pow_add]; norm_num
  rw [←leading] at smallZ
  have small : 5*m ≤ 3*(3:ℕ)^f := by exact_mod_cast smallZ
  obtain ⟨_, formula⟩ := fixedOffsetExits A d fit
  rw [slope_eq] at formula
  have yFormula : (shortcutStep^[A] (9*(2^A-d)-1):ℤ) = 3^f-(m:ℤ) := by
    rw [castM, leading]
    change _ = 9*(3:ℤ)^(A-evenClocks A (-(↑(9*d+1):ℤ))) - -((step 1)^[A] (-(↑(9*d+1):ℤ)))
    rw [formula]
    ring
  have exitEq := subExit f m _ small yFormula
  have fh : r+2 ≤ f := by unfold f; omega
  have fixed := arrive A r (A+δ-4) f m x neg time (by omega)
    (by omega) fh mpos small castM.symm (by simpa only [exitEq] using hit)
  exact PureFixedSignedHalvingContact.crossed A d δ r delta normalOffset fit
    (by omega) halves fixed hit

#print axioms direct
#print axioms crossed

end CollatzConjecture.PureSynchronizedHalvingExclusion
