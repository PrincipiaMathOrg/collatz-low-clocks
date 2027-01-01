import Collatz.Community.Ledger.WalletCashSlope
import Collatz.Community.Ledger.OriginalWholeSpineExit
namespace CollatzConjecture.WalletCashTail
open WalletWholePairBook (arm start coeff)
open WalletWholeH1 (b low high)
open WalletCashSlope (tube speed Pass)
open WalletSixArmThreshold (last)
open OriginalEvenIntervalPrice (actualRate)
open private floor_power from Collatz.Community.Ledger.WalletSuffixLower
open private pos_iter from Collatz.Community.Ledger.WalletSixArmMiddle
open private baseSix from Collatz.Community.Ledger.WalletWholeH1
set_option maxHeartbeats 800000
set_option maxRecDepth 6500
theorem start_pos (a : Bool) (q : ℕ) : 0<start a q:=by cases a <;> dsimp [start,high,low] <;> omega
theorem start_six (a : Bool) (q : ℕ) : shortcutStep^[6] (arm a q)=start a q:=by cases a;exact (baseSix q).1;exact (baseSix q).2
private theorem slope_odd (j x : ℕ) : Odd (shortcutSlope j x) :=by
  induction j generalizing x with
  | zero=>exact ⟨0,rfl⟩
  | succ j ih=>rw [shortcutSlope];apply Odd.mul _ (ih _);split <;> decide
private theorem not_before (a : Bool) (q j : ℕ) (early : j≤6) :
    b q≤actualRate*last (shortcutStep^[j] (arm a q)) :=by
  have bp : 0<b q:=by dsimp [b];omega
  have base : b q≤arm a q :=by cases a <;> dsimp [arm] <;> omega
  have pos : 0<arm a q:=bp.trans_le base
  have low : 2^j≤WalletSixArmBarrier.floorRate:=(Nat.pow_le_pow_right (by decide) early).trans (by decide +kernel : 2^6≤WalletSixArmBarrier.floorRate)
  exact base.trans ((floor_power j (arm a q)).trans ((Nat.mul_le_mul_right _ low).trans (WalletSixArmThreshold.price_lower (pos_iter pos j))))
private theorem increasing {H j x : ℕ} (head : 2^H∣x+1) (lim : j≤H) : x ≤ shortcutStep^[j] x :=by
  obtain ⟨u,eq⟩:=(pow_dvd_pow 2 lim).trans head
  have pos : 0<u:=by by_contra! no;rw [show u=0 by omega,Nat.mul_zero] at eq;omega
  have val : x=2^j*u-1:=by omega
  have tail : shortcutStep^[j] x=3^j*u-1 :=(congrArg (shortcutStep^[j]) val).trans (OriginalWholeSpineExit.odd_run j u pos)
  have cmp:=Nat.mul_le_mul_right u (Nat.pow_le_pow_left (by decide : 2≤3) j)
  rw [tail];omega
theorem obstruction (a : Bool) (seed d m H K : ℕ) (odd : Odd m) (fail : ∀ j≤d,¬Pass a seed j) :
    ∃ n,K≤n ∧ ∀ j≤H,b (tube seed d m n)≤actualRate*last (shortcutStep^[j] (arm a (tube seed d m n))) :=by
  let w:=shortcutStep^[d] (start a seed)
  have o : Odd (speed a seed d d*m):=by
    simp only [speed,Nat.sub_self,pow_zero,Nat.mul_one]
    exact ((slope_odd _ _).mul (by cases a <;> decide +kernel)).mul odd
  obtain ⟨r,_,z,aligned⟩:=WalletSuffixKernel.residue (w+1) (speed a seed d d*m) H o
  let N:=K+b seed+actualRate*288
  let n:=r+2^H*N
  have big : N≤n:=by dsimp only [n];have:=Nat.le_mul_of_pos_left N (Nat.two_pow_pos H);omega
  have mn : n ≤ m*n:=Nat.le_mul_of_pos_left _ (Odd.pos odd)
  have data : b seed+actualRate*288 ≤ m*n:=by dsimp only [N] at big;omega
  let q:=tube seed d m n
  let x:=shortcutStep^[d] (start a q)
  have lock : 2^H∣x+1:=by
    refine ⟨z+speed a seed d d*m*N,?_⟩
    dsimp only [x,q];rw [WalletCashSlope.affine _ _ _ _ _ _ le_rfl,←aligned N]
    dsimp only [w,n];ring
  refine ⟨n,by dsimp only [N] at big;omega,?_⟩
  intro j lim
  by_cases pre : j≤6
  · exact not_before a q j pre
  obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le (show 6≤j by omega)
  rw [show j=k+6 by omega,Function.iterate_add_apply,start_six]
  by_cases first : k≤d
  · exact WalletCashSlope.bad first (fail k first) data
  obtain ⟨i,hi⟩:=Nat.exists_eq_add_of_le (show d≤k by omega)
  rw [show k=i+d by omega,Function.iterate_add_apply]
  have back:=WalletCashSlope.bad (a:=a) (seed:=seed) (d:=d) (m:=m) (n:=n) le_rfl (fail d le_rfl) data
  exact back.trans (Nat.mul_le_mul_left _ (WalletCashSlope.last_mono (increasing lock (by omega : i≤H))))
#print axioms obstruction
end CollatzConjecture.WalletCashTail
