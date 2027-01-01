import Collatz.Community.Ledger.WalletFarClockGap
namespace CollatzConjecture.WalletClockSeparation
open WalletFarClockGap (href)
local notation "A" => Real.log 3
local notation "D" => Real.log 2
theorem nat_free {k l:ℕ} (eq:(k:ℝ)*A=(l:ℝ)*D):k=0 ∧ l=0:=by
  have hs:Real.log ((3:ℝ)^k)=Real.log ((2:ℝ)^l):=by simpa only [Real.log_pow] using eq
  have nr:(3:ℝ)^k=(2:ℝ)^l:=Real.log_injOn_pos (show 0<(3:ℝ)^k by positivity) (show 0<(2:ℝ)^l by positivity) hs
  have nums:(3:ℕ)^k=2^l:=by exact_mod_cast nr
  have zl:l=0:=by
    by_contra ne
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero ne
    have h:Odd ((3:ℕ)^k):=(show Odd (3:ℕ) by decide).pow
    rw [nums,pow_succ] at h
    exact (Nat.not_odd_iff_even.mpr (Even.mul_left (by decide:Even (2:ℕ)) _)) h
  refine ⟨?_,zl⟩
  rw [zl] at eq
  have a:0<A:=Real.log_pos (by norm_num)
  norm_num at eq
  exact eq

private theorem positive_free {k l:ℤ} (hl:0<l) (eq:(k:ℝ)*A=(l:ℝ)*D):False:=by
  have a:0<A:=Real.log_pos (by norm_num)
  have d:0<D:=Real.log_pos (by norm_num)
  have le:0<(l:ℝ):=by exact_mod_cast hl
  have ke:0<(k:ℝ):=pos_of_mul_pos_left (eq ▸ mul_pos le d) a.le
  have kp:0<k:=by exact_mod_cast ke
  have kcast:(k.toNat:ℝ)=(k:ℝ):=by exact_mod_cast Int.toNat_of_nonneg kp.le
  have lcast:(l.toNat:ℝ)=(l:ℝ):=by exact_mod_cast Int.toNat_of_nonneg hl.le
  have no:=nat_free (k:=k.toNat) (l:=l.toNat) (by rwa [kcast,lcast])
  omega

theorem width:2*href<D:=by
  have ls:=Real.log_lt_log (show (0:ℝ)<5471934900862976^2 by norm_num)
    (show (5471934900862976:ℝ)^2<2*5471934897717027^2 by norm_num)
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow] at ls
  norm_num only [Nat.cast_ofNat] at ls
  unfold href;linarith

theorem separated {k l:ℤ} (lp:0<l) (lo: -href<(k:ℝ)*A-(l:ℝ)*D)
    (hi:(k:ℝ)*A-(l:ℝ)*D<href):630138897≤l:=by
  have lk:(k:ℝ)*A-(l:ℝ)*D≠0:=fun eq=>positive_free lp (sub_eq_zero.mp eq)
  have pos:0<A:=Real.log_pos (by norm_num)
  have pd:0<D:=Real.log_pos (by norm_num)
  have kt:397573379≤k:=by
    by_contra! small
    by_cases neg:k≤0
    · have k0:(k:ℝ)≤0:=by exact_mod_cast neg
      have l1:1≤(l:ℝ):=by exact_mod_cast (show 1≤l by omega)
      have n:=mul_nonpos_of_nonpos_of_nonneg k0 pos.le
      have p:=mul_le_mul_of_nonneg_right l1 pd.le
      linarith [width]
    · rcases lt_or_gt_of_ne lk with n|p
      · obtain ⟨cap,_⟩:=WalletFarClockGap.clocks (K:= -k) (L:= -l) (by omega)
          (by push_cast;linarith) (by push_cast;linarith)
        omega
      · obtain ⟨cap,_⟩:=WalletFarClockGap.clocks (by omega: -397573379<k) p hi
        omega
  have first:=WalletFarClockGap.log_above WalletFarClockConstants.before (by decide) (by decide)
  have hp:0<href:=by unfold href;apply sub_pos.mpr;apply Real.log_lt_log <;> norm_num
  have e: -D<2*(397573379*A-630138897*D):=by
    norm_num at first
    change href < 4201378396*A-6659027209*D at first
    linarith
  by_contra! small
  have ki:(397573379:ℝ)≤k:=by exact_mod_cast kt
  have li:(l:ℝ)≤630138896:=by exact_mod_cast (show l≤630138896 by omega)
  have a:=mul_le_mul_of_nonneg_right ki pos.le
  have b:=mul_le_mul_of_nonneg_right li pd.le
  linarith [width]

#print axioms separated
end CollatzConjecture.WalletClockSeparation
