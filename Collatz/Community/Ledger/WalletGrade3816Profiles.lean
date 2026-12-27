import Collatz.Community.Ledger.WalletGrade3816Words
import Collatz.Community.Ledger.Wallet286TwoArms
namespace CollatzConjecture.WalletGrade3816Profiles
open WalletGrade3816Words (seed)
open private same from Collatz.Community.Ledger.Wallet286TwoArms
local notation "T" => shortcutStep
set_option exponentiation.threshold 12000
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

theorem lower {X : ℕ} (phase : X%2^3474=seed) :
    T^[3474] (1+3^1872*X)=T^[3474] (1+X) :=by
  let a:=X/2^3474
  have eq:X=seed+2^3474*a:=calc
    X = X%2^3474+2^3474*a := (Nat.mod_add_div X (2^3474)).symm
    _ = _ := congrArg (fun z=>z+2^3474*a) phase
  have small : WalletMatchedCycles.follow 1 3474 ((1+seed:ℕ):ℤ)=(0x28951e3bfff022b66bca67ad34a58e3045fff46c76bf3d5780591f25f9157692c8ba49c17d57977aa0266d0b7c86aef78c17c7ce26b7c723acef025269bb2b7a527861eeea56061842ae266f15b67f8df00a46f5d68ea5ffbbaf6852f6797917f62bf9a548e88ac9d73ce07028c461b183d6b8bb22cf44bdab4d326c19363982fcffcd95782ddf5dcd06dfe3f4b8dfda84f7e15b2ee157bab63d27b4612baa9331768430930540f74a49d536368a3a7cf452b2530252d1f6fbebaa43780758d7abd9f4a65ef25917297d967528ec1ad8b4b7a880efa16003abcf8e949228ed09df429ece96e71bc2f680e7bdf56e51a54fd175ed03e61a8fa81f85115f4ab7e933c7cf150e5c7dcb8e80a834e33c3b6cfa46b2b5423a3f4cf3338e9de82366bfbf019a8663e073043ac90dde061c145ed5b60654045b23c69bba2e3bd2e7cc087eac43aa000eb0c49b9ef83c0b8e82c02a975ba59b8b69fdca2d80e4a320ce66afc313ba2ff4f56d543c364fd568c235dde298fe2adfab4ca0b76ffdf68a5b777df3819f18858ffb731f1281391eaee78dbb84b16f3e54cb2784103f7781bb2f1b80b282d8f3a84da63bf4580dfbbc9a3d,2184) :=by
    simpa only [Nat.cast_add,Nat.cast_one] using WalletGrade3816Words.small
  have large : WalletMatchedCycles.follow 1 3474 ((1+3^1872*seed:ℕ):ℤ)=(0x28951e3bfff022b66bca67ad34a58e3045fff46c76bf3d5780591f25f9157692c8ba49c17d57977aa0266d0b7c86aef78c17c7ce26b7c723acef025269bb2b7a527861eeea56061842ae266f15b67f8df00a46f5d68ea5ffbbaf6852f6797917f62bf9a548e88ac9d73ce07028c461b183d6b8bb22cf44bdab4d326c19363982fcffcd95782ddf5dcd06dfe3f4b8dfda84f7e15b2ee157bab63d27b4612baa9331768430930540f74a49d536368a3a7cf452b2530252d1f6fbebaa43780758d7abd9f4a65ef25917297d967528ec1ad8b4b7a880efa16003abcf8e949228ed09df429ece96e71bc2f680e7bdf56e51a54fd175ed03e61a8fa81f85115f4ab7e933c7cf150e5c7dcb8e80a834e33c3b6cfa46b2b5423a3f4cf3338e9de82366bfbf019a8663e073043ac90dde061c145ed5b60654045b23c69bba2e3bd2e7cc087eac43aa000eb0c49b9ef83c0b8e82c02a975ba59b8b69fdca2d80e4a320ce66afc313ba2ff4f56d543c364fd568c235dde298fe2adfab4ca0b76ffdf68a5b777df3819f18858ffb731f1281391eaee78dbb84b16f3e54cb2784103f7781bb2f1b80b282d8f3a84da63bf4580dfbbc9a3d,312) :=by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] using WalletGrade3816Words.large
  have e:=same small large (by decide : 2184=312+1872) a
  have sm : 1+X=(1+seed)+2^3474*a:=by
    calc 1+X=1+(seed+2^3474*a):=congrArg (fun u=>1+u) eq
         _=_:=by ring
  have lg : 1+3^1872*X=(1+3^1872*seed)+2^3474*(3^1872*a):=by
    calc
      _ = 1+3^1872*(seed+2^3474*a) := congrArg (fun u=>1+3^1872*u) eq
      _ = _ :=by ring
  rw [sm,lg];exact e.symm

theorem after_even (t n : ℕ) : T^[t] (2^t*n)=n :=by
  induction t with
  | zero=>simp
  | succ t ih=>
    rw [Function.iterate_succ_apply,pow_succ]
    have eq:2^t*2*n=2*(2^t*n):=by ring
    rw [eq,show T (2*(2^t*n))=2^t*n from by
      unfold shortcutStep;rw [if_pos (even_two_mul _)];omega,ih]

private theorem close3 (u : ℕ) : T^[3] (4+8*u)=T^[3] (5+8*u) :=by
  simpa only [pow_zero,one_mul,show (2:ℕ)^3=8 by decide] using same (by decide +kernel : WalletMatchedCycles.follow 1 3 4=(2,1))
    (by decide +kernel : WalletMatchedCycles.follow 1 3 5=(2,1)) (d:=0) rfl u

theorem upper {Z p : ℕ} (phase : 3^3816*Z=1+2^7679*(4+8*p)) :
    T^[7682] (3^3816*Z-1)=T^[7682] (Z-1) :=by
  let v:=4+8*p
  have hz:0<Z:=by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero,mul_zero,Nat.one_add] at phase
    exact Nat.succ_ne_zero _ phase.symm
  have lift : (3:ℤ)^3816*((Z-1:ℕ):ℤ)=1-3^3816+2^7679*(v:ℤ) :=by
    have h:(3:ℤ)^3816*(Z:ℤ)=1+2^7679*(v:ℤ):=by exact_mod_cast phase
    rw [Nat.cast_sub (show 1≤Z from hz),Nat.cast_one];linear_combination h
  have f:=WalletScaledSignedLift.physical (q:=3^3816) (n:=Z-1) (x:=1-3^3816) (Odd.pow (by decide : Odd 3)) (j:=7679) (u:=(v:ℤ))
    (by push_cast;exact lift)
  change (3:ℤ)^3816*(T^[7679] (Z-1))=
    (WalletMatchedCycles.follow (3^3816) 7679 (1-3^3816)).1+
    3^(WalletMatchedCycles.follow (3^3816) 7679 (1-3^3816)).2*(v:ℤ) at f
  rw [WalletGrade3816Words.cleared] at f
  have eq : (3:ℤ)^3816*(T^[7679] (Z-1))=(3:ℤ)^3816*(1+(v:ℤ)) :=by
    change (3:ℤ)^3816*(T^[7679] (Z-1))=3^3816+3^3816*(v:ℤ) at f
    rw [f,mul_add,mul_one]
  have result : T^[7679] (Z-1)=1+v:=by exact_mod_cast mul_left_cancel₀ (by positivity : (3:ℤ)^3816≠0) eq
  have top:3^3816*Z-1=2^7679*v:=by change 3^3816*Z=1+2^7679*v at phase;rw [phase,Nat.add_comm 1 _,Nat.add_sub_cancel]
  rw [show 7682=3+7679 by decide,Function.iterate_add_apply,Function.iterate_add_apply,top,after_even,result]
  change T^[3] (4+8*p)=T^[3] (1+(4+8*p))
  rw [show 1+(4+8*p)=5+8*p by ring];exact close3 p
#print axioms lower
#print axioms upper
end CollatzConjecture.WalletGrade3816Profiles
