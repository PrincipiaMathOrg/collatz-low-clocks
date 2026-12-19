import Collatz.Community.Ledger.WalletNegativeIntegerPrice
import Collatz.Community.Ledger.WalletZeroSuffixDebt
namespace CollatzConjecture.WalletAllIntegerPrice
open WalletMatchedCycles (follow advance)
set_option maxHeartbeats 2500000

def height (x : ℤ) : ℤ := if x≥0 then 27*(x+1) else WalletNegativeIntegerPrice.height x

theorem lower {x : ℤ} (h : x ≠ -1) : 27 ≤ height x :=by
  by_cases pos : 0≤x
  · simp [height,pos] <;> omega
  · simpa [height,pos] using WalletNegativeIntegerPrice.lower (show x < -1 by omega)

theorem upper {x : ℤ} (h : x ≠ -1) : 2*height x ≤ 81*|x+1| :=by
  by_cases pos : 0≤x
  · simp [height,pos,abs_of_nonneg (show 0≤x+1 by omega)];omega
  · have z:=WalletNegativeIntegerPrice.upper (show x < -1 by omega)
    simp [height,pos,abs_of_nonpos (show x+1≤0 by omega)]
    omega

theorem even {x : ℤ} (h : x ≠ -1) (ev : x%2=0) (next : advance 1 x ≠ -1) :
    4*height x≤9*height (advance 1 x) :=by
  by_cases pos : 0≤x
  · simp [height,advance,ev,pos,show 0≤x/2 by omega];omega
  · have ng:=WalletNegativeIntegerPrice.inward (show x < -1 by omega) next
    simpa [height,pos,show ¬0≤advance 1 x by omega] using WalletNegativeIntegerPrice.even (show x < -1 by omega) ev next

theorem odd {x : ℤ} (h : x ≠ -1) (od : x%2≠0) (next : advance 1 x ≠ -1) :
    3*height x≤2*height (advance 1 x) :=by
  by_cases pos : 0≤x
  · simp [height,advance,od,pos,show 0≤(3*x+1)/2 by omega];omega
  · have ng:=WalletNegativeIntegerPrice.inward (show x < -1 by omega) next
    simpa [height,pos,show ¬0≤advance 1 x by omega] using WalletNegativeIntegerPrice.odd (show x < -1 by omega) od

theorem drift (j : ℕ) (x : ℤ) (hx : x ≠ -1) (avoid : (follow 1 j x).1≠ -1) :
    (3:ℤ)^(follow 1 j x).2*4^(j-(follow 1 j x).2)*height x≤
    2^(follow 1 j x).2*9^(j-(follow 1 j x).2)*height (follow 1 j x).1 :=by
  induction j generalizing x with
  | zero=>simp [follow]
  | succ j ih=>
    let n:=advance 1 x
    have f : (follow 1 j n).1≠ -1:=avoid
    have alive:n≠ -1:=by intro eq;apply f;rw [eq,WalletSignedOddGap.absorbing]
    have next:=ih n alive f
    let o:=(follow 1 j n).2
    let e:=j-o
    have cnt:o≤j:=WalletSignedOddGap.odd_count j n
    change (3:ℤ)^((if x%2=0 then 0 else 1)+o)*4^(j+1-((if x%2=0 then 0 else 1)+o))*height x≤
      2^((if x%2=0 then 0 else 1)+o)*9^(j+1-((if x%2=0 then 0 else 1)+o))*height (follow 1 j n).1
    change (3:ℤ)^o*4^e*height n≤2^o*9^e*height (follow 1 j n).1 at next
    by_cases ev:x%2=0
    · simp only [ev,ite_true,Nat.zero_add]
      rw [show j+1-o=e+1 by dsimp [e];omega,pow_succ,pow_succ]
      have est:=mul_le_mul_of_nonneg_left (even hx ev alive) (show 0≤(3:ℤ)^o*4^e by positivity)
      change _≤_* (9*height n) at est
      linarith only [est,next]
    · simp only [ev,ite_false,Nat.one_add,pow_succ,Nat.succ_sub_succ_eq_sub]
      change (3:ℤ)^o*3*4^e*height x≤2^o*2*9^e*height (follow 1 j n).1
      have est:=mul_le_mul_of_nonneg_left (odd hx ev alive) (show 0≤(3:ℤ)^o*4^e by positivity)
      change _≤_* (2*height n) at est
      linarith only [est,next]

theorem gap {w v : List Bool} (same : w.length=v.length) :
    |(WalletInverseDebt.debt w : ℤ)-3^WalletInverseDebt.ones w-
      WalletInverseDebt.debt v+3^WalletInverseDebt.ones v| ≤
      max ((2:ℤ)^(w.length-WalletInverseDebt.ones w)*3^WalletInverseDebt.ones w)
        ((2:ℤ)^(v.length-WalletInverseDebt.ones v)*3^WalletInverseDebt.ones v) :=by
  let a:=WalletInverseDebt.ones w
  let b:=WalletInverseDebt.ones v
  let D:=WalletInverseDebt.debt w
  let F:=WalletInverseDebt.debt v
  have aw:a≤w.length:=WalletActualDebt.odds_le w
  have bv:b≤v.length:=WalletActualDebt.odds_le v
  have lo1:(3:ℤ)^a ≤ D+(2:ℤ)^a:=by exact_mod_cast WalletZeroSuffixDebt.minDebt w
  have lo2:(3:ℤ)^b ≤ F+(2:ℤ)^b:=by exact_mod_cast WalletZeroSuffixDebt.minDebt v
  have hi1:(D:ℤ)+2^w.length ≤ 2^(w.length-a)*3^a:=by exact_mod_cast WalletZeroSuffixDebt.maxDebt w
  have hi2:(F:ℤ)+2^v.length ≤ 2^(v.length-b)*3^b:=by exact_mod_cast WalletZeroSuffixDebt.maxDebt v
  have pa:(2:ℤ)^a ≤ 2^w.length:=pow_le_pow_right₀ (by decide) aw
  have pb:(2:ℤ)^b ≤ 2^v.length:=pow_le_pow_right₀ (by decide) bv
  have ne1:0≤(3:ℤ)^a:=by positivity
  have ne2:0≤(3:ℤ)^b:=by positivity
  change |(D:ℤ)-3^a-F+3^b| ≤ max ((2:ℤ)^(w.length-a)*3^a) ((2:ℤ)^(v.length-b)*3^b)
  rw [same] at hi1 pa ⊢
  apply abs_le.mpr
  constructor
  · exact (neg_le_neg (le_max_right _ _)).trans (by linarith only [hi2,lo1,pa,ne2])
  · exact le_trans (by linarith only [hi1,lo2,pb,ne1]) (le_max_left _ _)

#print axioms gap
#print axioms height
#print axioms drift
end CollatzConjecture.WalletAllIntegerPrice
