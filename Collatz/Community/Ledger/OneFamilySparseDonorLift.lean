import Collatz.Community.Ledger.OneFamilySparsePhysicalLift

namespace CollatzConjecture.OneFamilySparseDonorLift
open private affine label from Collatz.Community.Ledger.OneFamilySparseTwoSiblings
open OneFamilySparsePhysicalLift (iter iter_spec)
open OneFamilyChainEndToEnd (V)
open TriplingOneFamilySparseRequests (Q)
open HeightOneSparseJacobiOriginal (Accepts)

def contact (x s h y d k : ℕ) : Bool :=
  s % 2^h == 0 && d % 2^k == 0 &&
  iter h x == iter k y && iter h (x+s) == iter k (y+d)

private theorem transfer {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {x s h y d k : ℕ} (ok : contact x s h y d k = true) (t : ℕ) :
    P (x+s*t) ↔ P (y+d*t) := by
  simp only [contact, Bool.and_eq_true, beq_iff_eq, iter_spec] at ok
  have dx : 2^h ∣ s := Nat.dvd_of_mod_eq_zero ok.1.1.1
  have dy : 2^k ∣ d := Nat.dvd_of_mod_eq_zero ok.1.1.2
  have z1 := affine x s h 0 dx
  have z2 := affine y d k 0 dy
  have o1 := affine x s h 1 dx
  have o2 := affine y d k 1 dy
  simp only [Nat.mul_zero,Nat.add_zero] at z1 z2
  simp only [Nat.mul_one] at o1 o2
  have b := z1.symm.trans (ok.1.2.trans z2)
  have slope := o1.symm.trans (ok.2.trans o2)
  rw [b] at slope
  have same := Nat.add_left_cancel slope
  have eqn : shortcutStep^[h] (x+s*t) = shortcutStep^[k] (y+d*t) := by
    rw [affine _ _ _ t dx,affine _ _ _ t dy,b,same]
  exact (label inv h _).trans ((Iff.of_eq (congrArg P eqn)).trans (label inv k _).symm)

private theorem upper_progression {b : ℕ} (hb : 0 < b) (s t : ℕ) :
    9*(b+s*t)-1 = (9*b-1)+(9*s)*t := by
  rw [Nat.mul_add, ←Nat.mul_assoc]; omega

/-- One actual charge and two independently timed contacts transfer the original comparison. -/
theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B b w d s h k i j : ℕ} (hit : Accepts B b (2^w))
    (below : TriplingAgreementBelowWith V P B)
    (pos : 0 < d) (adm : d % 9 = 1) (stride : s % 9 = 0)
    (basePrice : 1769481*d < b) (stridePrice : 1769481*s ≤ 2^w)
    (lo : contact b (2^w) h d s k = true)
    (hi : contact (9*b-1) (9*2^w) i (9*d-1) (9*s) j = true) : Q P B := by
  have member := HeightOneSparseJacobiOriginal.actual_membership B b w 0
  simp only [pow_zero,Nat.mul_one] at member
  obtain ⟨t,rfl⟩ := member.mp hit
  have price : 1769481*(d+s*t) < b+2^w*t := by
    rw [Nat.mul_add, ←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le basePrice (Nat.mul_le_mul_right t stridePrice)
  have paidRank : V (d+s*t) < V (b+2^w*t) := by
    unfold OneFamilyChainEndToEnd.V TriplingOneFamilySparseRequests.rank
    split <;> split <;> omega
  have mod9 : (d+s*t)%9 = 1 := by
    rw [Nat.add_mod, Nat.mul_mod, stride, Nat.zero_mul, Nat.zero_mod, adm]
  have donor := below (d+s*t) (by omega) mod9 paidRank
  have h1 := transfer inv lo t
  have h2 := transfer inv hi t
  rw [←upper_progression (by omega : 0 < b), ←upper_progression pos] at h2
  exact h1.trans (donor.trans h2.symm)

theorem first_example {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (hit : Accepts B 61937722 (2^88))
    (below : TriplingAgreementBelowWith V P B) : Q P B := by
  exact paid (d:=10) (s:=151628202826291740672) (h:=72) (k:=13) (i:=88) (j:=29)
    inv hit below (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)

#print axioms paid
#print axioms first_example
end CollatzConjecture.OneFamilySparseDonorLift
