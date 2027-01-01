import Collatz.Community.Ledger.WalletFaultNoDescent
import Collatz.Community.Ledger.WalletChartSignedReplay
import Collatz.Community.Ledger.WalletChartSurplus
namespace CollatzConjecture.WalletFaultOrbitFloor
local notation "T" => shortcutStep
local notation "O" => shortcutOddCount
theorem mass (j n:ℕ):3^(O j n)*n≤2^j*(T^[j] n):=by
  have p:=WalletChartSurplus.plain (WalletChartSignedReplay.actual j n)
  simp only [add_sub_cancel_right] at p
  exact_mod_cast p
theorem charged {C i s:ℕ} (e:Odd (T^[i] C)):
    (3*(T^[i] C)+1)*3^(O (i+1+s) C)*C ≤ (3*(T^[i] C))*2^(i+1+s)*(T^[i+1+s] C):=by
  let z:=T^[i] C
  have eq:2*T z=3*z+1:=by
    simp only [shortcutStep,Nat.even_iff];rw [Nat.odd_iff] at e;dsimp [z];split <;> omega
  have ext:T^[i+1] C=T z:=by rw [Function.iterate_succ_apply']
  have last:T^[i+1+s] C=T^[s] (T z):=by rw [Nat.add_comm (i+1) s,Function.iterate_add_apply,ext]
  have H:O (i+1+s) C=O i C+1+O s (T z):=by
    rw [shortcutOddCount_add,shortcutOddCount_add,ext]
    change O i C+O 1 z+_=_
    have eo:¬Even z:=by exact Nat.not_even_iff_odd.mpr e
    simp [shortcutOddCount,eo]
  rw [H,last]
  have after:=mass s (T z)
  have twice:=Nat.mul_le_mul_left 2 after
  have w:3^(O s (T z))*(3*z+1)≤2^(s+1)*(T^[s] (T z)):=by
    rw [←eq,pow_succ];linear_combination twice
  exact WalletFaultNoDescent.odd_charge (mass i C) w
theorem first_odd {v N c E:ℕ} (last:E≤c*(T^[N] v))
    (odd:∀i<N,Odd (T^[i] v)→E≤c*(T^[i] v)):E≤c*v:=by
  induction N generalizing v with
  | zero=>exact last
  | succ N ih=>
    by_cases ev:Even v
    · have lo:E≤c*T v:=by
        apply ih
        · simpa only [Function.iterate_succ_apply] using last
        · intro i lt
          exact fun hi=>by simpa only [Function.iterate_succ_apply] using odd (i+1) (by omega) (by simpa only [Function.iterate_succ_apply] using hi)
      exact lo.trans (Nat.mul_le_mul_left _ (by simp [shortcutStep,ev];omega))
    · exact odd 0 (by omega) (by simpa using Nat.not_even_iff_odd.mp ev)
#print axioms charged
#print axioms first_odd
end CollatzConjecture.WalletFaultOrbitFloor
