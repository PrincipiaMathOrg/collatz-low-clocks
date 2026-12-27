import Collatz.Community.Ledger.PhysicalRectangleTransfer
import Collatz.Community.Ledger.Lower16AdjacentProgressions
namespace CollatzConjecture.PhysicalAdjacentRays
open Lower16DutyEndpoints (b)
open Lower16PhysicalAdjacent (First)
set_option maxHeartbeats 2000000
def Clear (q N : ℕ) := ∀ i<N,∀ k<N,shortcutStep^[i] q≠shortcutStep^[k] (9*q-1)
theorem slope (t k m n : ℕ) :
    b (t+2^k*m*n)=b t+2^(50+k)*(4782969*m)*n :=by
  dsimp [b,Lower16DutyEndpoints.z,NativeUpperPathAPI.value,Lower16SiblingPaths.B]
  rw [pow_add];ring
theorem rect {t k m n : ℕ} (om : Odd m) (large : 2^(50+k)*(10*b t+1)<n)
    (same : First (b (t+2^k*m*n)) (9*b (t+2^k*m*n)-1) (50+k)) :
    Clear (b (t+2^k*m*n)) (50+k) :=by
  let a:=b t
  let s:=4782969*m
  have os : Odd s :=(show Odd (4782969:ℕ) by decide).mul om
  have ou : Odd (9*s):=(show Odd (9:ℕ) by decide).mul os
  have left : b (t+2^k*m*n)=a+2^(50+k)*s*n :=slope _ _ _ _
  have right : 9*b (t+2^k*m*n)-1=(9*a-1)+2^(50+k)*(9*s)*n :=by
    rw [left,Nat.mul_add]
    have pos : 1≤9*a :=by dsimp [a,b,Lower16DutyEndpoints.z,NativeUpperPathAPI.value,Lower16SiblingPaths.B];omega
    rw [show 2^(50+k)*(9*s)*n=9*(2^(50+k)*s*n) by ring]
    omega
  have budget : 2^(50+k)*(a+(9*a-1)+1)<n :=by
    exact (Nat.mul_le_mul_left _ (by omega : a+(9*a-1)+1≤10*a+1)).trans_lt large
  unfold Clear
  rw [right,left] at same ⊢
  exact PhysicalRectangleTransfer.rectangular os ou budget same

theorem family {j seed m period : ℕ} (om : Odd m) (h : period=2^j)
    (pay : ∃ off,∀ n,let q:=b (seed+m*(off+period*n));First q (9*q-1) (50+j)) :
    ∃ off C,∀ n,C<n → let q:=b (seed+m*(off+period*n));First q (9*q-1) (50+j) ∧ Clear q (50+j) :=by
  obtain ⟨off,all⟩:=pay
  let t:=seed+m*off
  refine ⟨off,2^(50+j)*(10*b t+1),?_⟩
  intro n large
  have source : seed+m*(off+period*n)=t+2^j*m*n :=by dsimp [t];rw [h];ring
  have same:=all n
  dsimp only at same ⊢
  rw [source] at same ⊢
  exact ⟨same,rect om large same⟩

theorem coarse (j seed m : ℕ) (odd : Odd m) :
    ∃ off C,∀ n,C<n → let q:=b (seed+m*(off+Lower16AdjacentProgressions.stride j*n))
      First q (9*q-1) (64+2*j) ∧ Clear q (64+2*j) :=by
  have exponent : Lower16AdjacentProgressions.stride j=2^(14+2*j) :=by
    unfold Lower16AdjacentProgressions.stride;rw [pow_add,pow_mul];ring
  rw [show 64+2*j=50+(14+2*j) by omega]
  apply family odd exponent
  rw [show 50+(14+2*j)=64+2*j by omega]
  exact Lower16AdjacentProgressions.every j seed m odd
#print axioms coarse
#print axioms family
end CollatzConjecture.PhysicalAdjacentRays
