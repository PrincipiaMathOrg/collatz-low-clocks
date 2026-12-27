import Collatz.Ledger.ShortcutOddCountMoment
import Collatz.Ledger.SignedShortcutClock
namespace CollatzConjecture.MixedParityEnergy
open Function Finset

def score (h x : ℕ) : ℤ := 2*(shortcutOddCount h x : ℤ)-h

theorem drift (h x : ℕ) : score (h+1) x=score h x+
    (if Even (shortcutStep^[h] x) then (-1:ℤ) else 1) := by
  unfold score;rw [shortcutOddCount_add]
  by_cases he : Even (shortcutStep^[h] x) <;> simp [shortcutOddCount,he] <;> ring

private theorem pair (h x : ℕ) : score (h+1) x^2+score (h+1) (2^h+x)^2=2*score h x^2+2 := by
  have per : score h (x+2^h)=score h x := by
    unfold score;rw [show x+2^h=x+2^h*1 by omega,shortcutOddCount_add_pow]
  have act : shortcutStep^[h] (x+2^h)=shortcutStep^[h] x+shortcutSlope h x := by
    simpa only [Nat.mul_one] using shortcutIterate_add_pow h x 1
  have odd : ¬Even (shortcutSlope h x) := by
    rw [Nat.not_even_iff_odd,shortcutSlope_eq_three_pow];exact (by decide : Odd (3:ℕ)).pow
  rw [Nat.add_comm (2^h) x,drift,drift,per,act]
  by_cases z : Even (shortcutStep^[h] x) <;> simp [Nat.even_add,z,odd] <;> ring

theorem moment (h : ℕ) : (∑ x ∈ range (2^h),score h x^2)=(h:ℤ)*2^h := by
  induction h with
  | zero => simp [score,shortcutOddCount]
  | succ h ih =>
    rw [show (2:ℕ)^(h+1)=2^h+2^h by rw [pow_succ];omega,sum_range_add,←sum_add_distrib]
    simp_rw [pair];rw [sum_add_distrib,←mul_sum,ih]
    simp;ring

theorem repeated (h blocks : ℕ) :
    (∑ x ∈ range (2^h*blocks),score h x^2)=(blocks:ℤ)*(h*2^h) := by
  induction blocks with
  | zero => simp
  | succ blocks ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    have step (x : ℕ) : score h (2^h*blocks+x)=score h x := by
      unfold score;rw [Nat.add_comm,shortcutOddCount_add_pow]
    simp_rw [step];rw [moment];push_cast;ring

def rare (h e n : ℕ) := (range (2^e)).filter fun x=>(n:ℤ)<(score h x).natAbs

theorem chebyshev {h e : ℕ} (le : h≤e) (n : ℕ) :
    n^2*(rare h e n).card≤h*2^e := by
  have cap : (2:ℕ)^e=2^h*2^(e-h) := by rw [←pow_add,Nat.add_sub_of_le le]
  have all : (∑ x ∈ range (2^e),score h x^2)=(h:ℤ)*2^e := by
    conv_lhs => rw [cap,repeated]
    conv_rhs => rw [show e=h+(e-h) by omega,pow_add]
    push_cast;ring
  have bound : (∑ x ∈ rare h e n,(n:ℤ)^2) ≤ (h:ℤ)*2^e := by
    rw [←all]
    apply (sum_le_sum (g:=fun x=>score h x^2) _).trans
    · exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _=>sq_nonneg _)
    intro x hx
    have big:= (mem_filter.mp hx).2
    change (n:ℤ)<(score h x).natAbs at big
    have ne : (n:ℤ)^2≤((score h x).natAbs:ℤ)^2 :=
      pow_le_pow_left₀ (by positivity) big.le 2
    simpa using ne
  simp only [sum_const,nsmul_eq_mul] at bound
  rw [mul_comm] at bound
  exact_mod_cast bound

theorem distance (b l x : ℕ) : |score (b+l) x-score b x|≤l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [show b+(l+1)=(b+l)+1 by omega,drift]
    rw [abs_le] at ih ⊢;split <;> push_cast <;> omega

#print axioms moment
#print axioms chebyshev
#print axioms distance
end CollatzConjecture.MixedParityEnergy
