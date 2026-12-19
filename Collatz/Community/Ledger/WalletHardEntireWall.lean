import Collatz.Community.Ledger.WalletHardEntireValues
import Collatz.Community.Ledger.Lower16DoublePurchase
import Collatz.Community.Ledger.WalletSuffixLower
namespace CollatzConjecture.WalletHardEntireWall
open WalletHardSharpSpine (Head a hi)
open Lower16DutyEndpoints (b)
open WalletSuffixKernel (M)
open private odd_rise floor_power from Collatz.Community.Ledger.WalletSuffixLower
set_option maxHeartbeats 250000
theorem small_wall {t H w : ℕ} (head : Head (H+2) t w) : ∀ i≤H+52,b t≤2^50*shortcutStep^[i] (9*b t-1) :=by
  have wp : 0<w :=by
    have pos : 0<a t :=by dsimp [a,Lower16DutyEndpoints.X];omega
    unfold Head at head;rw [head] at pos;exact Nat.pos_of_mul_pos_left pos
  let L :=2^H*(9*w)-1
  have wp' : 0<2^H*(9*w) :=Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  have sh : hi t=4*L :=by
    have r:=(WalletHardSharpSpine.arms t).2
    rw [head,pow_add,show 9*(2^H*2^2*w)=4*(2^H*(9*w)) by ring] at r
    dsimp [L];omega
  have lv : b t≤hi t :=by dsimp [b,hi,Lower16DutyEndpoints.X,Lower16DutyEndpoints.z,Lower16SiblingPaths.B,NativeUpperPathAPI.value];omega
  have four : b t≤4*L:=sh ▸ lv
  have dv : 2^H∣L+1 :=⟨9*w,by dsimp [L];omega⟩
  have enough : (2:ℕ)^50≤2^50:=le_rfl
  have fourle : 4≤(2:ℕ)^50:=(by decide +kernel : 4≤(2:ℕ)^50).trans enough
  intro i lim
  by_cases pre : i≤50
  · have up : b t≤9*b t-1 :=by omega
    exact (up.trans (floor_power i _)).trans (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by decide) pre).trans enough))
  obtain ⟨j,p⟩:=Nat.exists_eq_add_of_le (show 50 ≤ i by omega)
  rw [show i=j+50 by omega,Function.iterate_add_apply,Lower16DutyEndpoints.upper]
  change b t≤2^50*shortcutStep^[j] (hi t)
  by_cases early : j≤2
  · exact (lv.trans (floor_power j _)).trans (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by decide) early).trans fourle))
  obtain ⟨g,gg⟩:=Nat.exists_eq_add_of_le (show 2≤j by omega)
  have d : shortcutStep^[2] (hi t)=L :=by rw [sh];exact Lower16DoublePurchase.halves 2 L
  rw [show j=g+2 by omega,Function.iterate_add_apply,d]
  have run:=odd_rise ((pow_dvd_pow 2 (show g≤H by omega)).trans dv)
  exact four.trans ((Nat.mul_le_mul_left 4 run).trans (Nat.mul_le_mul_right _ fourle))
theorem wall {t H w : ℕ} (head : Head (H+2) t w) : ∀ i≤H+52,b t≤M*shortcutStep^[i] (9*b t-1) :=by
  intro i bound
  have large : (2:ℕ)^50≤M:=(by decide +kernel : (2:ℕ)^50≤2^2130).trans OriginalEvenIntervalPrice.magnitude.2.2.1
  exact (small_wall head i bound).trans (Nat.mul_le_mul_right _ large)
theorem obstruction (seed m H D : ℕ) (odd : Odd m) :
    ∃ r<2^(max D (H+2)),∀ n,let t:=seed+m*(r+2^(max D (H+2))*n)
       2^D∣a t ∧ ∀ i≤H+52,b t≤M*shortcutStep^[i] (9*b t-1) :=by
  have os : Odd (3^44*m):=(show Odd (3^44:ℕ) by decide +kernel).mul odd
  obtain ⟨r,rb,u,all⟩:=WalletSuffixKernel.residue (a seed) (3^44*m) (max D (H+2)) os
  refine ⟨r,rb,?_⟩
  intro n
  have deep : 2^(max D (H+2))∣a (seed+m*(r+2^(max D (H+2))*n)) :=by
    refine ⟨u+3^44*m*n,?_⟩;rw [WalletHardSharpSpine.affine,←all n];ring
  obtain ⟨w,head⟩:=(pow_dvd_pow 2 (le_max_right D (H+2))).trans deep
  exact ⟨(pow_dvd_pow 2 (le_max_left D (H+2))).trans deep,wall (w:=w) head⟩
#print axioms wall
#print axioms obstruction
end CollatzConjecture.WalletHardEntireWall
