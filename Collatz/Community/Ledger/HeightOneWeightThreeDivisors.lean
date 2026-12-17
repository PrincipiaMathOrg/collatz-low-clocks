import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CollatzConjecture.HeightOneWeightThreeDivisors
open Finset
/-- The primitive quadratic character at level four, extended by zero. -/
def chi (n : ℕ) : ℤ := if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

private theorem mul_char (a b : ℕ) : chi (a*b) = chi a * chi b := by
  unfold chi
  rw [Nat.mul_mod]
  have ha := Nat.mod_lt a (by decide : 0<4)
  have hb := Nat.mod_lt b (by decide : 0<4)
  interval_cases a%4 <;> interval_cases b%4 <;> decide

private def C : ArithmeticFunction ℤ := ⟨chi,by decide⟩
private def Sqr : ArithmeticFunction ℤ := ⟨fun n => (n:ℤ)^2,by decide⟩
private def weighted : ArithmeticFunction ℤ := ⟨fun n => chi n*(n:ℤ)^2,by decide⟩

/-- Positive-degree coefficients of the weight-three Eisenstein series E(1,χ). -/
def G : ArithmeticFunction ℤ := (ArithmeticFunction.zeta : ArithmeticFunction ℤ)*weighted
/-- Positive-degree coefficients of the weight-three Eisenstein series E(χ,1). -/
def H : ArithmeticFunction ℤ := C*Sqr

theorem G_divisors (n : ℕ) : G n = ∑ d ∈ n.divisors, chi d*(d:ℤ)^2 :=
  ArithmeticFunction.coe_zeta_mul_apply

theorem H_divisors (n : ℕ) : H n = ∑ d ∈ n.divisors, chi (n/d)*(d:ℤ)^2 := by
  change (C*Sqr) n = _
  rw [ArithmeticFunction.mul_apply]
  exact Nat.sum_divisorsAntidiagonal' (fun a b => chi a*(b:ℤ)^2)

private theorem H_left (n : ℕ) : H n = ∑ d ∈ n.divisors, chi d*((n/d:ℕ):ℤ)^2 := by
  change (C*Sqr) n = _
  rw [ArithmeticFunction.mul_apply]
  exact Nat.sum_divisorsAntidiagonal (fun a b => chi a*(b:ℤ)^2)

private theorem G_mult : G.IsMultiplicative := by
  apply ArithmeticFunction.IsMultiplicative.mul (ArithmeticFunction.isMultiplicative_zeta.natCast)
  refine ⟨by decide, ?_⟩
  intro a b _
  change chi (a*b)*((a*b:ℕ):ℤ)^2 = (chi a*(a:ℤ)^2)*(chi b*(b:ℤ)^2)
  rw [mul_char,Nat.cast_mul]
  ring

private theorem H_mult : H.IsMultiplicative := by
  apply ArithmeticFunction.IsMultiplicative.mul
  · exact ⟨by decide,fun {_ _} _ => mul_char _ _⟩
  · refine ⟨by decide, ?_⟩
    intro a b _
    change ((a*b:ℕ):ℤ)^2=(a:ℤ)^2*(b:ℤ)^2
    rw [Nat.cast_mul,mul_pow]

private theorem prime_nonzero {p : ℕ} (hp : p.Prime) (k : ℕ) : G (p^k)≠0 := by
  have form (j : ℕ) : ∃ z : ℤ,
      (∑ i ∈ range (j+1), chi (p^i)*((p^i:ℕ):ℤ)^2)=1+(p:ℤ)*z := by
    induction j with
    | zero => exact ⟨0,by simp [chi]⟩
    | succ j ih =>
      obtain ⟨z,hz⟩ := ih
      refine ⟨z+chi (p^(j+1))*(p:ℤ)*((p^j:ℕ):ℤ)^2,?_⟩
      rw [sum_range_succ,hz,show ((p^(j+1):ℕ):ℤ)=((p^j:ℕ):ℤ)*(p:ℤ) by rw [pow_succ,Nat.cast_mul]]
      ring
  rw [G_divisors,Nat.sum_divisors_prime_pow hp]
  obtain ⟨z,hz⟩ := form k
  rw [hz]
  have pos : (2:ℤ)≤(p:ℤ) := by exact_mod_cast hp.two_le
  by_cases a : 0≤z
  · have hz0 := mul_nonneg (by omega : 0≤(p:ℤ)) a
    omega
  · have hz0 := mul_le_mul_of_nonneg_left (by omega : z≤ -1) (by omega : 0≤(p:ℤ))
    simp only [mul_neg,mul_one] at hz0
    omega

/-- No positive degree has vanishing denominator, including at even degrees. -/
theorem G_ne_zero (n : ℕ) (hn : n≠0) : G n≠0 := by
  rw [G_mult.multiplicative_factorization _ hn]
  unfold Finsupp.prod
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  apply prime_nonzero
  exact Nat.prime_of_mem_primeFactors (by simpa only [Nat.support_factorization] using hp)

private theorem at_two (e : ℕ) : G (2^e)=1 ∧ H (2^e)=(4:ℤ)^e := by
  have van {d : ℕ} (hd : d ∈ (2^e).divisors) (hne : d≠1) : chi d=0 := by
    obtain ⟨j,_,rfl⟩ := (Nat.mem_divisors_prime_pow Nat.prime_two e).mp hd
    cases j with
    | zero => simp at hne
    | succ j => rw [pow_succ,mul_char,show chi 2=0 by decide,mul_zero]
  have one : 1 ∈ (2^e).divisors := Nat.one_mem_divisors.mpr (by positivity)
  constructor
  · rw [G_divisors,Finset.sum_eq_single 1]
    · decide
    · intro d hd h
      rw [van hd h,zero_mul]
    · exact fun h => (h one).elim
  · rw [H_left,Finset.sum_eq_single 1]
    · simp only [show chi 1=1 by decide,Nat.div_one,Nat.cast_pow,Nat.cast_ofNat,one_mul]
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    · intro d hd h
      rw [van hd h,zero_mul]
    · exact fun h => (h one).elim

private theorem H_odd {w : ℕ} (hw : w%2=1) : H w = chi w * G w := by
  rw [H_divisors,G_divisors,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have factor := Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1
  have ch := mul_char (w/d) d
  rw [factor] at ch
  have nonzero : chi w≠0 := by unfold chi; split_ifs <;> omega
  have unit : chi d=1 ∨ chi d= -1 := by
    by_cases z : chi d=0
    · rw [z,mul_zero] at ch
      exact (nonzero ch).elim
    · unfold chi at z ⊢
      split_ifs at * <;> simp_all
  rcases unit with a|a <;> rw [a] at ch ⊢ <;> rw [ch] <;> ring

/-- Exact coefficient identity on an arbitrary dyadic valuation and arbitrary odd part. -/
theorem coefficient_identity (e w : ℕ) (hw : w%2=1) :
    H (2^e*w) = ((4:ℤ)^e * (if w%4=1 then 1 else -1)) * G (2^e*w) := by
  have cop : (2^e).Coprime w := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hw)).pow_left _
  rw [H_mult.map_mul_of_coprime cop,G_mult.map_mul_of_coprime cop,
    (at_two e).1,(at_two e).2,H_odd hw,one_mul]
  have char : chi w = if w%4=1 then (1:ℤ) else -1 := by unfold chi; split_ifs <;> omega
  rw [char]
  ring

/-- The integer quotient is legitimate before any residue reduction. -/
theorem coefficient_ratio (e w : ℕ) (hw : w%2=1) :
    H (2^e*w) / G (2^e*w) = (4:ℤ)^e * (if w%4=1 then 1 else -1) := by
  rw [coefficient_identity e w hw,Int.mul_ediv_cancel _ (G_ne_zero _ (Nat.mul_ne_zero (by positivity) (by omega)))]

/-- The mod-five reading of the exact integer quotient is the two-adic crest character. -/
theorem signed_reading (e w : ℕ) (hw : w%2=1) :
    (H (2^e*w) / G (2^e*w)) % 5 = if 3^e*w % 4=3 then 4 else 1 := by
  have powers (n : ℕ) : (4:ℤ)^n ≡ chi (3^n) [ZMOD 5] := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ,pow_succ,mul_char]
      exact ih.mul (by decide : (4:ℤ) ≡ chi 3 [ZMOD 5])
  have cw : chi w=(if w%4=1 then (1:ℤ) else -1) := by unfold chi; split_ifs <;> omega
  have c : ((4:ℤ)^e*chi w)%5=chi (3^e*w)%5 := by
    rw [mul_char]
    exact (powers e).mul (Int.ModEq.refl _)
  have op (n : ℕ) : 3^n%2=1 := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ,Nat.mul_mod,ih]
  have ow : (3^e*w)%2=1 := by rw [Nat.mul_mod,op,hw]
  rw [coefficient_ratio e w hw,← cw,c]
  by_cases r : 3^e*w%4=3
  · norm_num [chi,r,show 3^e*w%4≠1 by omega]
  · norm_num [chi,r,show 3^e*w%4=1 by omega]

#print axioms signed_reading
#print axioms G_ne_zero
#print axioms coefficient_identity
#print axioms coefficient_ratio
end CollatzConjecture.HeightOneWeightThreeDivisors
