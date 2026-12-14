import Collatz.Ledger.ShortcutOddCountMoment
namespace CollatzConjecture.WalletEntropyMoment
open Finset
set_option maxHeartbeats 3200000
private noncomputable abbrev a : ℝ:=1732051/1000000
def rare (C n : ℕ) := (range (2^(20*n))).filter fun x=>2^(20*n)≤C*3^shortcutOddCount (20*n) x

private theorem weight {C n k : ℕ} (cp : 0<C) (large : (2:ℕ)^(20*n)≤C*3^k) :
    (2:ℝ)^(10*n)≤C*a^k :=by
  have Cpos : 1≤(C:ℝ) :=by exact_mod_cast (show 1≤C by omega)
  have csq : (C:ℝ)≤C^2 :=by nlinarith
  have sa:=pow_le_pow_left₀ (by positivity) (by norm_num [a] : (3:ℝ)≤a^2) k
  rw [←pow_mul,show 2*k=k*2 by omega,pow_mul] at sa
  have l : (2:ℝ)^(20*n)≤C*3^k :=by exact_mod_cast large
  have sq : ((2:ℝ)^(10*n))^2≤(C*a^k)^2 :=by
    rw [←pow_mul,show 10*n*2=20*n by omega,mul_pow]
    exact l.trans (mul_le_mul csq sa (by positivity) (by positivity))
  exact le_of_not_gt fun no=>(pow_lt_pow_left₀ no (by dsimp [a];positivity) (by decide : 2≠0)).not_ge sq

theorem bound (C n : ℕ) (pos : 0<C) : (rare C n).card≤C*2^(19*n) :=by
  have moment : (∑ x∈range (2^(20*n)),a^shortcutOddCount (20*n) x)=(1+a)^(20*n) :=by
    simpa using sum_shortcutOddCount_pow_dyadic a (20*n) 1
  have part : (∑ v∈rare C n,a^shortcutOddCount (20*n) v)≤(1+a)^(20*n) :=by
    rw [←moment]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>by dsimp [a];positivity)
  have arith : (1+a)^20≤(2:ℝ)^29 :=by norm_num [a]
  have raised:=pow_le_pow_left₀ (by dsimp [a];positivity) arith n
  rw [←pow_mul,←pow_mul] at raised
  have count : ((rare C n).card:ℝ)*2^(10*n)≤((C:ℝ)*2^(19*n))*2^(10*n) :=by
    calc
      _ = ∑ _v∈rare C n,(2:ℝ)^(10*n) :=by simp
      _ ≤ ∑ v∈rare C n,(C:ℝ)*a^shortcutOddCount (20*n) v :=sum_le_sum fun x hx=>weight pos (mem_filter.mp hx).2
      _ = (C:ℝ)*(∑ v∈rare C n,a^shortcutOddCount (20*n) v) :=(mul_sum ..).symm
      _ ≤ (C:ℝ)*(1+a)^(20*n) :=mul_le_mul_of_nonneg_left part (by positivity)
      _ ≤ (C:ℝ)*2^(29*n) :=mul_le_mul_of_nonneg_left raised (by positivity)
      _ = _ :=by rw [mul_assoc,←pow_add,show 19*n+10*n=29*n by omega]
  have yes:=le_of_mul_le_mul_right count (by positivity : (0:ℝ)<2^(10*n))
  exact_mod_cast yes

theorem centered (k n : ℕ) : 2^k*(shortcutStep^[k] n+1) ≤ shortcutSlope k n*(n+2^k) :=by
  induction k generalizing n with
  | zero =>simp [shortcutSlope]
  | succ k ih =>
    let m:=shortcutStep n
    let c : ℕ:=if Even n then 1 else 3
    have step : 2*(m+2^k)≤c*(n+2^(k+1)) :=by
      by_cases even : Even n
      · obtain ⟨t,eq⟩:=even
        rw [show c=1 by dsimp [c];simp [show Even n from ⟨t,eq⟩]]
        have eqm : m=t :=by change shortcutStep n=t;rw [shortcutStep,ite_eq_left (show Even n from ⟨t,eq⟩)];omega
        rw [eqm,pow_succ];omega
      · rw [show c=3 by dsimp [c];simp [even]]
        have eqm : m=(3*n+1)/2 :=by change shortcutStep n=_;rw [shortcutStep,ite_eq_right even]
        have hp : 0<2^k :=by positivity
        rw [eqm,pow_succ];omega
    calc
      _ = 2*(2^k*(shortcutStep^[k] m+1)) :=by rw [pow_succ,Function.iterate_succ_apply];dsimp [m];ring
      _ ≤ 2*(shortcutSlope k m*(m+2^k)) :=Nat.mul_le_mul_left _ (ih m)
      _ = shortcutSlope k m*(2*(m+2^k)) :=by ring
      _ ≤ shortcutSlope k m*(c*(n+2^(k+1))) :=Nat.mul_le_mul_left _ step
      _ = _ :=by rw [shortcutSlope];change _=(c*shortcutSlope k m)*(n+2^(k+1));ring
#print axioms bound
#print axioms centered
end CollatzConjecture.WalletEntropyMoment
