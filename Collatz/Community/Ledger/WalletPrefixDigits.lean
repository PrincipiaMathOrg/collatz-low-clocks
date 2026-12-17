import Collatz.Community.Ledger.WalletSuffixRay
namespace CollatzConjecture.WalletPrefixDigits
open WalletSuffixKernel (M next)
open WalletSuffixRay (first depth Paid)
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 18000
theorem cylinder (h r : ℕ) (bound : r<2^h) : ∃ s<2^(depth h),s%2^h=r ∧
    ∀ t,t%2^(depth h)=s → Paid t h :=by
  obtain ⟨off,small,all⟩:=WalletSuffixRay.every h r 1 (by decide)
  have le:=(WalletSuffixRay.times h).1.trans (WalletSuffixRay.times h).2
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

theorem clock_bound {p : ℕ} (enough : 1328≤p*M) (h : ℕ) :
    306*next p h ≤ 306*next p 0+485*h+305 :=by
  let f:=p*M*3^h/1328
  have ge : 1≤f :=(Nat.le_div_iff_mul_le (by decide : 0<1328)).mpr (by
    rw [Nat.one_mul];exact enough.trans (Nat.le_mul_of_pos_right _ (by positivity)))
  have floor : 2^f.log2*1328 ≤ p*M*3^h :=(Nat.le_div_iff_mul_le (by decide : 0<1328)).mp (Nat.log2_self_le (by omega : f≠0))
  have first : p*M<1328*2^(next p 0) :=by simpa only [pow_zero,Nat.mul_one] using WalletSuffixKernel.price_bound p 0
  have below : 2^f.log2<2^(next p 0)*3^h :=by
    apply Nat.lt_of_mul_lt_mul_right (a:=1328)
    calc
      _ ≤ _ :=floor
      _ < (1328*2^(next p 0))*3^h :=Nat.mul_lt_mul_of_pos_right first (by positivity)
      _ = _ :=by ring
  have high : (3^h)^306 ≤ 2^(485*h) :=by
    rw [←pow_mul,show h*306=306*h by omega,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide +kernel : 3^306≤2^485) _
  have a : 2^(f.log2*306)<2^(next p 0*306+485*h) :=by
    calc
      _ = (2^f.log2)^306 :=by rw [pow_mul]
      _ < (2^(next p 0)*3^h)^306 :=Nat.pow_lt_pow_left below (by decide)
      _ = (2^(next p 0))^306*(3^h)^306 :=by rw [Nat.mul_pow]
      _ ≤ _ :=Nat.mul_le_mul_left _ high
      _ = _ :=by rw [pow_add,pow_mul (2:ℕ) (next p 0) 306]
  have idx:=(Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp a
  change 306*(f.log2+1)≤_
  omega

theorem linear_depth (h : ℕ) : 93636*depth h≤235225*h+515096047 :=by
  have a:=clock_bound (p:=9) (by decide +kernel) h
  have b:=clock_bound (p:=2187) (by decide +kernel) (first h)
  rw [show next 9 0=2124 by decide +kernel] at a
  rw [show next 2187 0=2132 by decide +kernel] at b
  change 306*first h≤_ at a
  change 306*depth h≤_ at b
  omega
#print axioms cylinder
#print axioms linear_depth
end CollatzConjecture.WalletPrefixDigits
