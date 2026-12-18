import Collatz.Ledger.ShortcutOddCountMoment
namespace CollatzConjecture.WalletIncidenceTail
open Finset
def rare (C d r:ℕ):= (range (2^(256*d+r))).filter fun a=>155*d≤C+shortcutOddCount (256*d+r) a
theorem crowd (C d r:ℕ) (rb:r<256):
    ((rare C d r).card:ℚ)≤(3/2:ℚ)^C*(5/2:ℚ)^255*((2:ℚ)^248*(21/25))^d:=by
  let z:ℚ:=3/2
  have mom:(∑a∈range (2^(256*d+r)),z^shortcutOddCount (256*d+r) a)=(5/2:ℚ)^(256*d+r):=by
    have v:=sum_shortcutOddCount_pow_dyadic z (256*d+r) 1
    simpa only [Nat.mul_one,one_nsmul,show 1+z=(5/2:ℚ) by norm_num [z]] using v
  have sub:(∑a∈rare C d r,z^shortcutOddCount (256*d+r) a)≤(5/2:ℚ)^(256*d+r):=by
    rw [←mom];exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>by dsimp [z];positivity)
  have weights:((rare C d r).card:ℚ)*z^(155*d)≤z^C*(5/2:ℚ)^(256*d+r):=by
    calc
      _=∑a∈rare C d r,z^(155*d):=by simp
      _≤∑a∈rare C d r,z^C*z^shortcutOddCount (256*d+r) a:=by
        apply sum_le_sum;intro a ha
        rw [←pow_add];exact pow_le_pow_right₀ (by norm_num [z]) (mem_filter.mp ha).2
      _≤_:=by rw [←mul_sum];exact mul_le_mul_of_nonneg_left sub (by dsimp [z];positivity)
  have block:(5/2:ℚ)^256≤((2:ℚ)^248*(21/25))*z^155:=by norm_num [z]
  have blocks:=pow_le_pow_left₀ (by positivity:(0:ℚ)≤(5/2)^256) block d
  rw [←pow_mul,mul_pow,←pow_mul] at blocks
  apply le_of_mul_le_mul_right _ (show 0<z^(155*d) by dsimp [z];positivity)
  calc
    _≤z^C*((5/2:ℚ)^(256*d)*(5/2)^r):=by simpa only [pow_add] using weights
    _≤z^C*((((2:ℚ)^248*(21/25))^d*z^(155*d))*(5/2)^255):=by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [z];positivity)
      exact mul_le_mul blocks (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by dsimp [z];positivity)
    _=_:=by unfold z;ring
#print axioms crowd
end CollatzConjecture.WalletIncidenceTail
