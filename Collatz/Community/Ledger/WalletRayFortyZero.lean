import Collatz.Community.Ledger.WalletRayFortyHalves
namespace CollatzConjecture.WalletRayFortyZero
open WalletRayFortyTwoForms (B n)
open WalletSuffixKernel (M)
set_option exponentiation.threshold 8500
set_option maxRecDepth 7000
set_option maxHeartbeats 550000
private theorem generic_cell (k seed m : ℕ) (odd : Odd m) :
    ∃ r<2^k,∀ j,2^k∣9*n (seed+m*(r+2^k*j))+20 :=by
  have os : Odd (282429536481*m):=(show Odd (282429536481:ℕ) by decide +kernel).mul odd
  obtain ⟨r,hr,w,ok⟩:=WalletSuffixKernel.residue (9*n seed+20) (282429536481*m) k os
  refine ⟨r,hr,?_⟩;intro j;refine ⟨w+282429536481*m*j,?_⟩
  rw [←ok j];dsimp [n];ring
theorem cell (seed m : ℕ) (odd : Odd m) :
    ∃ r<2^2125,∀ j,Hit (seed+m*(r+2^2125*j)) :=generic_cell 2125 seed m odd
private theorem universal (R g u : ℕ) (eq : 9*n R+20=2^(g+6)*u) (cheap : M<73*2^(g+6)) :
    0<u ∧ M*u<B R ∧ shortcutStep^[g+36] (B R)=u ∧ shortcutStep^[g+36] (9*B R-1)=u :=by
  have room : 73*(9*n R+20) ≤ B R:=by dsimp [B,n];omega
  obtain ⟨up,l,h⟩:=descend R g u eq
  have pay := Nat.mul_lt_mul_of_pos_right cheap up
  have cast : 73*2^(g+6)*u=73*(9*n R+20):=(Nat.mul_assoc ..).trans (congrArg (73*·) eq.symm)
  exact ⟨up,pay.trans_le (cast.le.trans room),l,h⟩
theorem values {R : ℕ} (hit : Hit R) : ∃ u,0<u ∧ M*u<B R ∧ shortcutStep^[2155] (B R)=u ∧ shortcutStep^[2155] (9*B R-1)=u :=by
  obtain ⟨u,eq⟩:=hit
  have h:=universal R 2119 u eq (by decide +kernel)
  rw [show 2119+36=2155 by decide] at h
  exact ⟨u,h⟩
#print axioms values
#print axioms mandatory
end CollatzConjecture.WalletRayFortyZero
