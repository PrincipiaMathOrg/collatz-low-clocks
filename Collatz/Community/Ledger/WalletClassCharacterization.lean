import Collatz.Community.Ledger.WalletCashTail
import Collatz.Community.Ledger.WalletWholePairDepth
namespace CollatzConjecture.WalletClassCharacterization
open WalletWholePairBook (arm start)
open WalletWholeH1 (b)
open WalletCashSlope (Pass tube)
open WalletWholePairDepth (Both)
open WalletSixArmThreshold (last)
open WalletSuffixKernel (M)
open OriginalEvenIntervalPrice (actualRate)
open private pos_iter from Collatz.Community.Ledger.WalletSixArmMiddle
def Uniform (a : Bool) (seed d m : ℕ) :=
  ∃ K H,∀ n,K≤n → ∃ k≤H,actualRate*last (shortcutStep^[k] (arm a (tube seed d m n)))<b (tube seed d m n)
theorem purchase {a : Bool} {seed d m j : ℕ} (mp : 0 < m) (lim : j≤d) (pass : Pass a seed j) :
    ∃ K,∀ n,K≤n → actualRate*last (shortcutStep^[j+6] (arm a (tube seed d m n))) < b (tube seed d m n) :=by
  let K:=M*shortcutStep^[j] (start a seed)+1
  refine ⟨K,?_⟩
  intro n large
  have ample : M*shortcutStep^[j] (start a seed) < m*n:=(by dsimp [K] at large;omega : M*shortcutStep^[j] (start a seed)<n).trans_le (Nat.le_mul_of_pos_left n mp)
  rw [Function.iterate_add_apply,WalletCashTail.start_six]
  exact (WalletSixArmThreshold.price_upper (pos_iter (WalletCashTail.start_pos _ _) _)).trans_lt (WalletCashSlope.good lim pass ample)
theorem arm_iff (a : Bool) (seed d m : ℕ) (odd : Odd m) : Uniform a seed d m ↔ ∃ j≤d,Pass a seed j :=by
  constructor
  · rintro ⟨K,H,ok⟩
    by_contra! fail
    obtain ⟨n,ln,bad⟩:=WalletCashTail.obstruction a seed d m H K odd fail
    obtain ⟨j,lim,cheap⟩:=ok n ln
    exact (not_lt_of_ge (bad j lim)) cheap
  rintro ⟨j,lj,pass⟩
  obtain ⟨K,run⟩:=purchase (m:=m) (Odd.pos odd) lj pass
  exact ⟨K,j+6,fun n hi=>⟨j+6,le_rfl,run n hi⟩⟩
theorem pair_iff (seed d m : ℕ) (odd : Odd m) :
    (∃ K H,∀ n,K≤n → Both (tube seed d m n) H) ↔
    ((∃ i≤d,Pass false seed i) ∧ (∃ j≤d,Pass true seed j)) :=by
  constructor
  · rintro ⟨K,H,run⟩
    exact ⟨(arm_iff false seed d m odd).mp ⟨K,H,fun n hi=>run n hi false⟩,
      (arm_iff true seed d m odd).mp ⟨K,H,fun n hi=>run n hi true⟩⟩
  rintro ⟨⟨i,li,goodL⟩,⟨j,lj,goodU⟩⟩
  obtain ⟨L,left⟩:=purchase (m:=m) (Odd.pos odd) li goodL
  obtain ⟨U,right⟩:=purchase (m:=m) (Odd.pos odd) lj goodU
  exact ⟨max L U,d+6,fun n hi a=>by
    cases a
    · exact ⟨i+6,by omega,left n ((le_max_left ..).trans hi)⟩
    · exact ⟨j+6,by omega,right n ((le_max_right ..).trans hi)⟩⟩
theorem fixed_clocks (seed d m : ℕ) (odd : Odd m) :
    (∃ K H,∀ n,K≤n → Both (tube seed d m n) H) ↔
    ∃ i≤d,∃ j≤d,∃ K,∀ n,K≤n →
      actualRate*last (shortcutStep^[i+6] (b (tube seed d m n)))<b (tube seed d m n) ∧
      actualRate*last (shortcutStep^[j+6] (9*b (tube seed d m n)-1))<b (tube seed d m n) :=by
  constructor
  · intro h
    obtain ⟨⟨i,li,l⟩,⟨j,lj,r⟩⟩:=(pair_iff seed d m odd).mp h
    obtain ⟨L,left⟩:=purchase (m:=m) (Odd.pos odd) li l
    obtain ⟨U,right⟩:=purchase (m:=m) (Odd.pos odd) lj r
    exact ⟨i,li,j,lj,max L U,fun n hi=>⟨left n ((le_max_left ..).trans hi),right n ((le_max_right ..).trans hi)⟩⟩
  rintro ⟨i,li,j,lj,K,run⟩
  exact ⟨K,d+6,fun n hi a=>by
    cases a
    · exact ⟨i+6,by omega,(run n hi).1⟩
    · exact ⟨j+6,by omega,(run n hi).2⟩⟩
#print axioms pair_iff
#print axioms fixed_clocks
end CollatzConjecture.WalletClassCharacterization
