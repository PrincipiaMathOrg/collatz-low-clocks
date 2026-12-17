import Collatz.Community.Ledger.WalletCommonHalving
import Collatz.Community.Ledger.WalletHardSixForms
namespace CollatzConjecture.WalletSixAligned
open WalletPairedWords (Arm val)
open WalletPairedAll (Compatible)
open Lower16DutyEndpoints (b X)
open WalletHardDonorBase (donor)
open WalletHardChainBase (other)
open WalletHardSixForms (middle)
set_option maxHeartbeats 400000
set_option exponentiation.threshold 5000
def arm (v g : ℕ) : Arm:=⟨v,3^g,(by decide : Odd (3:ℕ)).pow⟩
def source:=arm 806432473172910080 41
def top:=arm 195963090981017149364 46
def mid:=arm 1106217384324983 35
def tail:=arm 89603608130323343 39
private theorem compatible (v g w j : ℕ) : Compatible (arm v g) (arm w j):=⟨j,g,Nat.mul_comm ..⟩
theorem shape (t : ℕ) : shortcutStep^[50] (b t)=val source t ∧ shortcutStep^[50] (9*b t-1)=val top t ∧
    shortcutStep^[69] (donor t)=val top t ∧ shortcutStep^[69] (9*donor t-1)=val mid t ∧
    shortcutStep^[66] (other t)=val mid t ∧ shortcutStep^[66] (9*other t-1)=val tail t :=by
  have l : 9*X t-7=val source t:=by dsimp [X,val,source,arm];omega
  have h : 2187*X t-1777=val top t:=by dsimp [X,val,top,arm];omega
  have m : middle t=val mid t:=by dsimp [middle,X,val,mid,arm];omega
  exact ⟨(Lower16DutyEndpoints.lower t).trans l,(Lower16DutyEndpoints.upper t).trans h,
    (WalletHardSixForms.dl t).trans h,(WalletHardSixForms.du t).trans m,(WalletHardSixForms.fl t).trans m,
    WalletHardSixForms.fu t⟩
theorem every (s step C : ℕ) (pos : 0<step) :
    ∃ k r J : ℕ,r<2^k ∧ ∀ n,let t:=s+step*(r+2^k*n)
      ∃ u, C*u<b t ∧ shortcutStep^[J+50] (b t)=u ∧ shortcutStep^[J+50] (9*b t-1)=u ∧
        shortcutStep^[J+69] (donor t)=u ∧ shortcutStep^[J+69] (9*donor t-1)=u ∧
        shortcutStep^[J+66] (other t)=u ∧ shortcutStep^[J+66] (9*other t-1)=u :=by
  obtain ⟨h,m,odd,eq⟩:=Nat.exists_eq_two_pow_mul_odd pos.ne'
  have all : ∀ q∈[top,mid,tail],Compatible source q:=by
    intro q item;simp only [List.mem_cons,List.not_mem_nil,or_false] at item
    rcases item with rfl|rfl|rfl <;> apply compatible
  obtain ⟨k,r,rb,win⟩:=WalletCommonHalving.finite source [top,mid,tail] all h s m 119067685936454094994 5385144351531158470656 C odd (by decide) (by decide)
  refine ⟨k,r,k+h,rb,?_⟩;intro n
  let t:=s+step*(r+2^k*n)
  have words:=win n;dsimp only at words;rw [←eq] at words
  obtain ⟨u,fee,src,others⟩:=words
  have H:=others top (by simp)
  have M:=others mid (by simp)
  have F:=others tail (by simp)
  obtain ⟨bl,bh,dl,dh,fl,fh⟩:=shape t
  have price : b t=119067685936454094994+5385144351531158470656*t:=by
    dsimp [b,Lower16DutyEndpoints.z,Lower16SiblingPaths.B,NativeUpperPathAPI.value];omega
  have join {x y a : ℕ} (l : shortcutStep^[a] x=y) (r : shortcutStep^[k+h] y=u) : shortcutStep^[k+h+a] x=u:=
    (Function.iterate_add_apply ..).trans ((congrArg (shortcutStep^[k+h]) l).trans r)
  exact ⟨u,price ▸ fee,join bl src,join bh H,join dl H,join dh M,join fl M,join fh F⟩
#print axioms every
end CollatzConjecture.WalletSixAligned
