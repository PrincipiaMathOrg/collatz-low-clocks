import Collatz.Community.Ledger.NegativeCentreTwoRows

namespace CollatzConjecture.NegativeCentreClockSquares
open Function NegativeCentreTwoRows

private def start (b j : ℕ) := shortcutStep^[j] b
private def coeff (m b j q : ℕ) := shortcutSlope j b*2^(m-j)*q
private theorem affine {m j : ℕ} (le : j ≤ m) (b q w : ℕ) :
    shortcutStep^[j] (b+2^m*(q*w))=start b j+coeff m b j q*w := by
  have pw : 2^m=2^j*2^(m-j) := by rw [←pow_add,Nat.add_sub_of_le le]
  have shape : b+2^m*(q*w)=b+2^j*(2^(m-j)*(q*w)) := by rw [pw];ring
  rw [shape,shortcutIterate_add_pow];unfold start coeff;ring

private def order (m b i j : ℕ) : Prop :=
    (i=m ∧ j=m) ∨
    (start b i < start (9*b-1) j ∧ coeff m b i 1 ≤ coeff m (9*b-1) j 9) ∨
    (start (9*b-1) j < start b i ∧ coeff m (9*b-1) j 9 ≤ coeff m b i 1)
private instance (m b i j : ℕ) : Decidable (order m b i j) := by unfold order;infer_instance

private theorem corner {m b : ℕ} (bp : 0 < b)
    (check : ∀ i j : Fin (m+1), order m b i.val j.val) (w : ℕ)
    {i j : ℕ} (li : i ≤ m) (lj : j ≤ m)
    (hit : shortcutStep^[i] (b+2^m*w)=shortcutStep^[j] (9*(b+2^m*w)-1)) :
    i=m ∧ j=m := by
  have r:=check ⟨i,by omega⟩ ⟨j,by omega⟩
  change order m b i j at r
  have orig : 9*(b+2^m*w)-1=9*b-1+2^m*(9*w) := by
    have e : 9*(b+2^m*w)=9*b+2^m*(9*w) := by ring
    omega
  have lo:=affine li b 1 w
  rw [one_mul] at lo
  rw [orig,lo,affine lj (9*b-1) 9 w] at hit
  rcases r with e|⟨x,y⟩|⟨x,y⟩
  · exact e
  · have y':=Nat.mul_le_mul_right w y
    omega
  · have y':=Nat.mul_le_mul_right w y
    omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem checked303 : ∀ i j : Fin 11, order 10 651 i.val j.val := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem checked314 : ∀ i j : Fin 23, order 22 4192018 i.val j.val := by decide +kernel

/-- Even when the two clocks are chosen independently, the only possible contact in the entire closed square is its upper corner. -/
theorem square303 (w : ℕ) {i j : ℕ} (li : i ≤ 10) (lj : j ≤ 10) :
    let B:=651+2^10*w
    shortcutStep^[i] B=shortcutStep^[j] (9*B-1) ↔ i=10 ∧ j=10 := by
  dsimp only
  refine ⟨corner (by decide) checked303 w li lj,?_⟩
  rintro ⟨rfl,rfl⟩
  exact (ray303 w).1

theorem square314 (w : ℕ) {i j : ℕ} (li : i ≤ 22) (lj : j ≤ 22) :
    let B:=4192018+2^22*w
    shortcutStep^[i] B=shortcutStep^[j] (9*B-1) ↔ i=22 ∧ j=22 := by
  dsimp only
  refine ⟨corner (by decide) checked314 w li lj,?_⟩
  rintro ⟨rfl,rfl⟩
  exact (ray314 w).1

end CollatzConjecture.NegativeCentreClockSquares
