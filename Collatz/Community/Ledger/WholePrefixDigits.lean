import Collatz.Community.Ledger.WalletWholeH1
import Collatz.Community.Ledger.WalletPrefixDigits
namespace CollatzConjecture.WholePrefixDigits
open WalletSuffixKernel (M next)
open WalletWholeH1 (first depth Paid)
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 18000
theorem cylinder (h r : ℕ) (bound : r<2^h) : ∃ s<2^(depth h),s%2^h=r ∧
    ∀ t,t%2^(depth h)=s → Paid t h :=by
  obtain ⟨off,small,all⟩:=WalletWholeH1.every h r 1 (by decide)
  have le:=(WalletWholeH1.times h).1.trans (WalletWholeH1.times h).2
  have mul : 2^(depth h)=2^h*2^(depth h-h) :=by rw [←pow_add];congr 1;omega
  refine ⟨r+2^h*off,?_,?_,?_⟩
  · rw [mul]
    have z:=Nat.mul_le_mul_left (2^h) (show off+1≤2^(depth h-h) by omega)
    rw [Nat.mul_add,Nat.mul_one] at z;omega
  · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt bound]
  intro t eq
  have val : t=r+2^h*(off+2^(depth h-h)*(t/2^(depth h))) :=by
    calc
      _ = t%2^(depth h)+2^(depth h)*(t/2^(depth h)) :=(Nat.mod_add_div _ _).symm
      _ = _ :=by rw [eq];nth_rw 1 [mul];ring
  have done:=all (t/2^(depth h));simp only [Nat.mul_one] at done
  exact val ▸ done

theorem linear_depth (h : ℕ) : 93636*depth h≤235225*h+516564235 :=by
  have a:=WalletPrefixDigits.clock_bound (p:=1750) (by decide +kernel) h
  have b:=WalletPrefixDigits.clock_bound (p:=15159) (by decide +kernel) (first h)
  rw [show next 1750 0=2132 by decide +kernel] at a
  rw [show next 15159 0=2135 by decide +kernel] at b
  change 306*first h≤_ at a
  change 306*depth h≤_ at b
  omega
#print axioms cylinder
#print axioms linear_depth
end CollatzConjecture.WholePrefixDigits
