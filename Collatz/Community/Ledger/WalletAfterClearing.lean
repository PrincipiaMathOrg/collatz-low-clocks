import Collatz.Community.Ledger.WalletZeroSuffixDebt
namespace CollatzConjecture.WalletAfterClearing
open WalletInverseDebt (ones word)
local notation "T" => shortcutStep

theorem positive_bounds (n t : ℕ) (pos : 0<n) :
    0<T^[t] n ∧ 2^t * (T^[t] n) ≤ 4^(ones (word n t))*n := by
  induction t generalizing n with
  | zero =>simpa [ones,word] using pos
  | succ t ih =>
    rcases Nat.mod_two_eq_zero_or_one n with even|odd
    · have he : Even n:=Nat.even_iff.mpr even
      have step : 2*T n=n:=by unfold shortcutStep; rw [if_pos he];omega
      obtain ⟨p,b⟩:=ih (T n) (by omega)
      refine ⟨by rwa [Function.iterate_succ_apply],?_⟩
      simp only [Function.iterate_succ_apply,word,even,show ¬(0:ℕ)=1 by decide,decide_false,ones,Bool.false_eq_true,ite_false,Nat.add_zero,pow_succ]
      have mul:=congrArg (fun x=>4^(ones (word (T n) t))*x) step
      nlinarith only [b,mul]
    · have ho : ¬Even n:=by rw [Nat.even_iff];omega
      have step : 2*T n=3*n+1:=by unfold shortcutStep; rw [if_neg ho];omega
      obtain ⟨p,b⟩:=ih (T n) (by omega)
      refine ⟨by rwa [Function.iterate_succ_apply],?_⟩
      simp only [Function.iterate_succ_apply,word,odd,decide_true,ones,ite_true,pow_succ]
      have mul:=Nat.mul_le_mul_left (4^(ones (word (T n) t))) (show 2*T n≤4*n by omega)
      nlinarith only [b,mul]

theorem deadline {n t L : ℕ} (pos : 0<n) (size : n<2^(L+1)) :
    t≤2*ones (word n t)+L := by
  obtain ⟨endpos,b⟩:=positive_bounds n t pos
  have lo:=Nat.mul_le_mul_left (2^t) endpos
  have upp:=Nat.mul_lt_mul_of_pos_left size (show 0<4^(ones (word n t)) by positivity)
  rw [show (4:ℕ)=2^2 by decide,←pow_mul,←pow_add] at upp
  rw [show (4:ℕ)=2^2 by decide,←pow_mul] at b
  have cut: (2:ℕ)^t < 2^(2*ones (word n t)+(L+1)) := by
    simp only [Nat.mul_one] at lo
    exact lt_of_le_of_lt (le_trans lo b) upp
  have expo:= (Nat.pow_lt_pow_iff_right (by decide : (1:ℕ)<2)).mp cut
  omega

theorem menu {d h e l L a b : ℕ} {n : ℕ} (pos : 0<n) (size : n<2^(L+1))
    (gap : l+a=l+ones (word n (d-h))+b) (steps : a≤e) : d≤h+L+2*e := by
  have A:=deadline (t:=d-h) pos size
  omega

#print axioms positive_bounds
#print axioms deadline
#print axioms menu
end CollatzConjecture.WalletAfterClearing
