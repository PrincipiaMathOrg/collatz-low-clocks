import Collatz.Community.Ledger.CrossRow

/-!
# Counting early crossings at gain threshold 2^(ε M)

The early estimate uses the fixed pair (0.631, 0.369) independently
of the probability P used by the plan for the middle word. The plan
provides the nonnegative threshold parameter and the overall rate.
-/

namespace CollatzConjecture.WideEarly
open CrossLog Real

private theorem odd : c 0.631 ≤ 8/19 := by
  have hn : (1000:ℕ)^19 ≤ 631^19 * 3^8 := by decide +kernel
  have hr : (1000:ℝ)^19 ≤ 631^19 * 3^8 := by exact_mod_cast hn
  have hi := log_le_log (by positivity) hr
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at hi
  norm_num at hi
  rw [c, show (0.631:ℝ) = 631/1000 by norm_num, log_div (by norm_num) (by norm_num),
    div_le_iff₀ (log_pos (by norm_num))]
  linarith only [hi]

private theorem doubles : 0.9 ≤ c 0.369 ∧ c 0.369 ≤ 10/11 := by
  have hn : (369:ℕ)^10 * 3^9 ≤ 1000^10 := by decide +kernel
  have hn' : (1000:ℕ)^11 ≤ 369^11 * 3^10 := by decide +kernel
  have hr : (369:ℝ)^10 * 3^9 ≤ 1000^10 := by exact_mod_cast hn
  have hr' : (1000:ℝ)^11 ≤ 369^11 * 3^10 := by exact_mod_cast hn'
  have lo := log_le_log (by positivity) hr
  have hi := log_le_log (by positivity) hr'
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at lo hi
  norm_num at lo hi
  have hp : 0 < log 3 := log_pos (by norm_num)
  rw [c, show (0.369:ℝ) = 369/1000 by norm_num, log_div (by norm_num) (by norm_num),
    le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> linarith only [lo, hi]

/-- The gain inequality saves at least ε M times the double-letter cost. -/
theorem entropy {M r b a : ℝ} {C ε P ρ : ℝ} (plan : CrossPlan.Plan C ε P ρ)
    (hr : 0 ≤ r) (hrM : r ≤ M) (ha : 0 ≤ a)
    (gain : b ≤ beta * r - ε * M) :
    M - r + alpha * a + r * c 0.631 + (b - a) * c 0.369 ≤ ρ * M := by
  have hM := hr.trans hrM
  have hα : alpha ≤ 0.631 := by
    have h := CrossNumerics.alpha_bound
    rw [CrossNumerics.alpha, CrossNumerics.lam, one_div, inv_div] at h
    exact h
  have hβ : beta ≤ 0.584963 := by
    have h : lam ≤ 1.584963 := CrossNumerics.lam_bounds.2
    unfold beta
    linarith only [h]
  have hd : 0 ≤ c 0.369 := by linarith only [doubles.1]
  have rate : c 0.631 + beta * c 0.369 ≤ 1 := by
    linarith only [odd, mul_le_mul hβ doubles.2 hd (by norm_num)]
  have bits : alpha ≤ c 0.369 := by linarith only [hα, doubles.1]
  calc
    _ ≤ M - ε * M * c 0.369 := by
      linarith only [mul_le_mul_of_nonneg_right gain hd,
        mul_le_mul_of_nonneg_right rate hr, mul_le_mul_of_nonneg_right bits ha]
    _ ≤ (1 - 0.9 * ε) * M := by
      linarith only [mul_le_mul_of_nonneg_right doubles.1 (mul_nonneg plan.positive hM)]
    _ ≤ ρ * M := mul_le_mul_of_nonneg_right plan.early hM

#print axioms entropy
end CollatzConjecture.WideEarly

/-!
## Counting the fibers of the residual word

Count the image of the residual word once. Each word permits at most
2^a choices of the prefix offset and 3^(M-r) lifts per offset.
-/

namespace CollatzConjecture.WideEarlyCount
open CrossLog Finset Real

variable {ι : Type*} {U : Finset ι} {code : ι → List Bool}

/-- A bound for binary codewords with a limited number of false letters,
allowing a binary and a ternary factor in each fiber. -/
theorem by_code {r d a t : ℕ} {P : ℝ} (lo : 1/2 ≤ P) (hi : P < 1)
    (len : ∀ i ∈ U, (code i).length = r + d)
    (cap : ∀ i ∈ U, (code i).count false ≤ d)
    (fiber : ∀ w ∈ U.image code, (U.filter fun i => code i = w).card ≤ 2^a * 3^t) :
    (U.card:ℝ) ≤ (3:ℝ)^((t:ℝ) + alpha*a + r*c P + d*c (1-P)) := by
  have total : U.card ≤ (U.image code).card * (2^a * 3^t) := by
    calc
      _ = ∑ w ∈ U.image code, (U.filter fun i => code i = w).card :=
        card_eq_sum_card_image code U
      _ ≤ ∑ _ ∈ U.image code, 2^a * 3^t := sum_le_sum fiber
      _ = _ := by rw [sum_const, smul_eq_mul]
  have words : ((U.image code).card:ℝ) ≤ (P^(r+d))⁻¹ * (P/(1-P))^d := by
    apply FitsBinaryMiddleCost.by_false lo hi
    · intro w hw
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
      exact len i hi
    · intro w hw
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
      exact cap i hi
  have bound := Nat.cast_le (α := ℝ) |>.mpr total
  push_cast at bound
  refine bound.trans ((mul_le_mul_of_nonneg_right words (by positivity)).trans ?_)
  have two : (3:ℝ)^alpha = 2 := rpow_logb (by norm_num) (by norm_num) (by norm_num)
  rw [CrossLog.middle (by linarith : 0 < P) hi, Nat.cast_add,
    ← two, ← rpow_mul_natCast (by norm_num), ← rpow_natCast (3:ℝ) t,
    ← rpow_add (by norm_num), ← rpow_add (by norm_num)]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  exact le_of_eq (by ring)

/-- The early stopping estimate for fixed counts r, b and a. -/
theorem count {M r b a : ℕ} {C ε P ρ : ℝ} (plan : CrossPlan.Plan C ε P ρ)
    (hrM : r ≤ M) (hab : a ≤ b)
    (gain : (b:ℝ) ≤ beta * r - ε * M)
    (len : ∀ i ∈ U, (code i).length = r + (b-a))
    (cap : ∀ i ∈ U, (code i).count false ≤ b-a)
    (fiber : ∀ w ∈ U.image code,
      (U.filter fun i => code i = w).card ≤ 2^a * 3^(M-r)) :
    (U.card:ℝ) ≤ (3:ℝ)^(ρ * (M:ℝ)) := by
  have est := by_code (by norm_num : (1:ℝ)/2 ≤ 0.631) (by norm_num) len cap fiber
  rw [Nat.cast_sub hrM, Nat.cast_sub hab, show (1:ℝ)-0.631 = 0.369 by norm_num] at est
  exact est.trans (rpow_le_rpow_of_exponent_le (by norm_num)
    (WideEarly.entropy plan (Nat.cast_nonneg r) (by exact_mod_cast hrM)
      (Nat.cast_nonneg a) gain))

#print axioms by_code
#print axioms count
end CollatzConjecture.WideEarlyCount

/-!
# Short augmented prefixes

At most p bits of the prefix of length M+p can be false, since it
contains M ordinary odd letters. This includes arbitrary initial digits.
The two rational cost bounds satisfy 9/20 + 0.6405 * (6/7) = 0.999.
-/

namespace CollatzConjecture.CrossShort

open CrossLog Finset

theorem costs : c 0.61 ≤ 9/20 ∧ c (1 - 0.61) ≤ 6/7 := by
  have h₁ : (100:ℝ)^20 ≤ 61^20 * 3^9 := by norm_num
  have h₂ : (100:ℝ)^7 ≤ 39^7 * 3^6 := by norm_num
  have a := Real.log_le_log (by positivity) h₁
  have b := Real.log_le_log (by positivity) h₂
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_pow, Real.log_pow] at a b
  norm_num at a b
  have h : 0 < Real.log 3 := Real.log_pos (by norm_num)
  constructor
  · rw [c, show (0.61:ℝ) = 61/100 by norm_num, Real.log_div (by norm_num) (by norm_num),
      div_le_iff₀ h]
    linarith only [a]
  · rw [c, show (1 - 0.61:ℝ) = 39/100 by norm_num, Real.log_div (by norm_num) (by norm_num),
      div_le_iff₀ h]
    linarith only [b]

variable {ι : Type*} {U : Finset ι} {M p : ℕ}

/-- A prefix determines the record within the fixed group. -/
theorem short {code : ι → List Bool}
    (inj : (U : Set ι).InjOn code)
    (len : ∀ i ∈ U, (code i).length = M + p)
    (cap : ∀ i ∈ U, (code i).count false ≤ p)
    (small : (p:ℝ) ≤ 0.6405 * M) :
    (U.card:ℝ) ≤ (3:ℝ)^(0.999 * (M:ℝ)) := by
  rw [← Finset.card_image_of_injOn inj]
  have h : ((U.image code).card:ℝ) ≤
      ((0.61:ℝ)^(M+p))⁻¹ * (0.61/(1-0.61))^p := by
    apply FitsBinaryMiddleCost.by_false (by norm_num) (by norm_num)
    · intro w hw
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
      exact len i hi
    · intro w hw
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
      exact cap i hi
  rw [CrossLog.middle (by norm_num : (0:ℝ) < 0.61) (by norm_num), Nat.cast_add] at h
  refine h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  linarith only [mul_le_mul_of_nonneg_right costs.1 (Nat.cast_nonneg (α := ℝ) M),
    mul_le_mul_of_nonneg_right costs.2 (Nat.cast_nonneg (α := ℝ) p), small]

/-- The initial digits can be arbitrary. Only the ordinary letters
of the prefix are required to include M occurrences of true. -/
theorem augmented {digits block : ι → List Bool}
    (inj : (U : Set ι).InjOn (fun i => digits i ++ block i))
    (len : ∀ i ∈ U, (digits i).length + (block i).length = M + p)
    (odds : ∀ i ∈ U, (block i).count true = M)
    (small : (p:ℝ) ≤ 0.6405 * M) :
    (U.card:ℝ) ≤ (3:ℝ)^(0.999 * (M:ℝ)) := by
  refine short inj (fun i hi => List.length_append.trans (len i hi)) ?_ small
  intro i hi
  rw [List.count_append]
  have hd : (digits i).count false ≤ (digits i).length := List.count_le_length
  have hb := List.count_true_add_count_false (block i)
  rw [odds i hi] at hb
  have hl := len i hi
  omega

#print axioms short
#print axioms augmented

end CollatzConjecture.CrossShort

/-!
# Cost of a recoverable block inside the prefix

The two projections are charged separately. This file proves the cost
inequalities for a fixed group, including the artificial digits and the
loss from selecting a cut. The projection counts themselves are inputs.
-/

namespace CollatzConjecture.CrossFixed
open CrossLog Real

noncomputable def A : ℝ := 0.526
noncomputable def Z : ℝ := 1 - (1-A)^2
noncomputable def K : ℝ := 0.4689

private theorem pos3 : 0 < log 3 := log_pos (by norm_num)
private theorem posA : 0 < A := by norm_num [A]
private theorem posB : 0 < 1-A := by norm_num [A]
private theorem posZ : 0 < Z := by norm_num [Z,A]
private theorem posAlpha : 0 < alpha := div_pos (log_pos (by norm_num)) pos3

private theorem upper {a d n e : ℕ} (ha : 0 < a) (hd : 0 < d) (hn : 0 < n)
    (hb : d^n ≤ a^n * 3^e) :
    c ((a:ℝ)/d) ≤ (e:ℝ)/n := by
  have hr : (d:ℝ)^n ≤ (a:ℝ)^n * 3^e := by exact_mod_cast hb
  have h := log_le_log (by positivity) hr
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at h
  rw [c,log_div (by positivity) (by positivity),
    div_le_div_iff₀ pos3 (by positivity)]
  linarith only [h]

private theorem lower {a d n e : ℕ} (ha : 0 < a) (hd : 0 < d) (hn : 0 < n)
    (hb : a^n * 3^e ≤ d^n) :
    (e:ℝ)/n ≤ c ((a:ℝ)/d) := by
  have hr : (a:ℝ)^n * 3^e ≤ (d:ℝ)^n := by exact_mod_cast hb
  have h := log_le_log (by positivity) hr
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at h
  rw [c,log_div (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) pos3]
  linarith only [h]

private theorem costA : 0.58477 ≤ c A ∧ c A ≤ 0.5848 := by
  have lo := lower (a:=263) (d:=500) (n:=289) (e:=169)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have hi := upper (a:=263) (d:=500) (n:=171) (e:=100)
    (by decide) (by decide) (by decide) (by decide +kernel)
  rw [show A = (263:ℝ)/500 by norm_num [A]]
  push_cast at lo hi
  constructor <;> linarith only [lo,hi]

private theorem costB : alpha ≤ c (1-A) ∧ c (1-A) ≤ 0.67962 := by
  constructor
  · rw [alpha,c]
    apply div_le_div_of_nonneg_right _ pos3.le
    rw [← log_inv]
    exact log_le_log (by norm_num) (by norm_num [A])
  · have hi := upper (a:=237) (d:=500) (n:=103) (e:=70)
      (by decide) (by decide) (by decide) (by decide +kernel)
    rw [show 1-A = (237:ℝ)/500 by norm_num [A]]
    push_cast at hi
    linarith only [hi]

private theorem costZ : c Z ≤ 0.23164 := by
  have hi := upper (a:=193831) (d:=250000) (n:=177) (e:=41)
    (by decide) (by decide) (by decide) (by decide +kernel)
  rw [show Z = (193831:ℝ)/250000 by norm_num [Z,A]]
  push_cast at hi
  linarith only [hi]

private theorem cost_sq (x : ℝ) : c (x^2) = 2*c x := by
  rw [c,c,log_pow]
  push_cast
  ring

private theorem weight {x p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h : x ≤ c p - c q) : (3:ℝ)^x * p ≤ q := by
  apply (log_le_log_iff (by positivity) hq).mp
  rw [log_mul (by positivity) hp.ne', log_rpow (by norm_num)]
  rw [c,c,← sub_div, le_div_iff₀ pos3] at h
  linarith only [h]

/-- Both pairs of weights for the marked block are subprobabilities. -/
theorem weights :
    (3:ℝ)^(2*K) * A^2 + (1-A)^2 ≤ 1 ∧
    (3:ℝ)^(2*alpha*K) * (A^2+(1-A)^2) ≤ 1 := by
  constructor
  · apply le_sub_iff_add_le.mp
    apply weight (pow_pos posA 2) posZ
    rw [cost_sq A, K]
    linarith only [costA.1,costZ]
  · have lo := lower (a:=125338) (d:=250000) (n:=5) (e:=3)
      (by decide) (by decide) (by decide) (by decide +kernel)
    have ha : alpha ≤ 0.631 := by
      rw [show alpha = CrossNumerics.alpha by
        unfold alpha CrossNumerics.alpha CrossNumerics.lam
        rw [one_div,inv_div]]
      exact CrossNumerics.alpha_bound
    apply weight (by norm_num [A]) (by norm_num)
    rw [show A^2+(1-A)^2 = (125338:ℝ)/250000 by norm_num [A],
      show c 1 = 0 by simp [c],K]
    push_cast at lo
    linarith only [lo,ha]

/-- The suffix double has exactly twice the prefix double's price. -/
theorem suffix_double : c (1-Z) = 2*c (1-A) := by
  rw [Z,sub_sub_cancel,cost_sq (1-A)]

noncomputable def B (P u d : ℝ) : ℝ := c P * u + c (1-P) * d

/-- The rate before the polynomial factor. The estimate uses the full
range h ≤ 0.355 M, without specializing the cap to 1.31. -/
theorem rate {M h p s a : ℝ} (hm : 0 ≤ M) (hh : 0 ≤ h) (ha : 0 ≤ a)
    (cap : h ≤ 0.355*M) (budget : p+s ≤ beta*(M+h)) :
    alpha*a + B A M (p-a) + B Z h s / 2 - K*h ≤ 0.999*M := by
  have hb : beta ≤ 0.584963 := by
    have hu : lam ≤ 1.584963 := CrossNumerics.lam_bounds.2
    rw [beta]
    linarith only [hu]
  have hc := mul_le_mul_of_nonneg_left
    (budget.trans (mul_le_mul_of_nonneg_right hb (add_nonneg hm hh)))
    (posAlpha.le.trans costB.1)
  have hd := mul_le_mul_of_nonneg_right costB.2
    (show 0 ≤ 0.584963 * (M+h) by positivity)
  unfold B
  rw [suffix_double,K]
  linarith only [hm,cap,hc,hd,mul_le_mul_of_nonneg_right costA.2 hm,
    mul_le_mul_of_nonneg_right costZ hh,mul_le_mul_of_nonneg_right costB.1 ha]

private theorem rescale {p : ℝ} (hp : 0 < p) (x : ℝ) :
    (3:ℝ)^(-(2*(c p-x))) = (3:ℝ)^(2*x) * p^2 := by
  rw [show -(2*(c p-x)) = 2*x + -c (p^2) by rw [cost_sq]; ring,
    rpow_add (by norm_num),show -c (p^2) = logb 3 (p^2) by
      rw [c,logb,neg_div,neg_neg], rpow_logb (by norm_num) (by norm_num) (by positivity)]

/-- In terms of the actual log costs used in the two parts of the block. -/
theorem marked_prices :
    (3:ℝ)^(-(2*(c A-K))) + (3:ℝ)^(-(2*c (1-A))) ≤ 1 ∧
    (3:ℝ)^(-(2*(c A-alpha*K))) + (3:ℝ)^(-(2*(c (1-A)-alpha*K))) ≤ 1 := by
  constructor
  · have hb := rescale posB 0
    rw [sub_zero,mul_zero,rpow_zero,one_mul] at hb
    rw [rescale posA,hb]
    exact weights.1
  · rw [rescale posA,rescale posB,← mul_add,← mul_assoc]
    exact weights.2

noncomputable def loss (M : ℝ) := 3 + logb 3 (3*M+1)

/-- Inequality (4) from the strict lower bound on the expanded offset.
The statement uses ℓ+1 inside the logarithm before widening it to 3M+1. -/
theorem cut_exists {ℓ : ℕ} {u : ℕ → ℕ} {h : ℝ}
    (large : (3:ℝ)^(h-3) <
      ∑ i ∈ Finset.range (ℓ+1), (3:ℝ)^(u i) * (2:ℝ)^(ℓ-i)) :
    ∃ i ≤ ℓ, h - 3 - logb 3 ((ℓ:ℝ)+1) < (u i:ℝ) + alpha*((ℓ-i:ℕ):ℝ) := by
  by_contra! bad
  have term : ∀ i ∈ Finset.range (ℓ+1),
      (3:ℝ)^(u i) * (2:ℝ)^(ℓ-i) ≤ (3:ℝ)^(h - 3 - logb 3 ((ℓ:ℝ)+1)) := by
    intro i hi
    have b := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
      (bad i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
    have eq : (3:ℝ)^alpha = 2 := rpow_logb (by norm_num) (by norm_num) (by norm_num)
    rw [rpow_add (by norm_num), rpow_natCast, rpow_mul_natCast (by norm_num),eq] at b
    exact b
  apply large.not_ge
  refine (Finset.sum_le_sum term).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
    rpow_sub (by norm_num : (0:ℝ) < 3) (h-3),
    rpow_logb (by norm_num) (by norm_num) (by positivity)]
  rw [mul_div_cancel₀ _ (by positivity)]

/-- A cut with a loss uniform over the possible block lengths. -/
theorem cut_for_group {ℓ : ℕ} {u : ℕ → ℕ} {h M : ℝ} (len : (ℓ:ℝ) ≤ 3*M)
    (large : (3:ℝ)^(h-3) <
      ∑ i ∈ Finset.range (ℓ+1), (3:ℝ)^(u i) * (2:ℝ)^(ℓ-i)) :
    ∃ i ≤ ℓ, h - loss M ≤ (u i:ℝ) + alpha*((ℓ-i:ℕ):ℝ) := by
  obtain ⟨i,hi,cut⟩ := cut_exists large
  have mono := logb_le_logb_of_le (by norm_num : (1:ℝ) < 3)
    (by positivity : (0:ℝ) < (ℓ:ℝ)+1) (add_le_add_left len 1)
  refine ⟨i,hi,?_⟩
  unfold loss
  linarith only [mono,cut]

private theorem loss_nonneg {M : ℝ} (hm : 0 ≤ M) : 0 ≤ loss M :=
  add_nonneg (by norm_num) (div_nonneg (log_nonneg (by linarith)) pos3.le)

/-- The input counts are odds, doubles and artificial digits before the
cut (u,d,t) and after it (v,e,f), in that order. -/
noncomputable def marked (u d t v e f : ℝ) :=
  alpha*(t+f) + 2*(c A-K)*u + 2*c (1-A)*d +
    2*(c A-alpha*K)*v + 2*(c (1-A)-alpha*K)*e

noncomputable def outside (M p a u d t v e f : ℝ) :=
  alpha*(a-t-f) + B A (M-u-v) (p-a-d-e)

/-- Averaging saves at least αK per artificial digit after the cut,
even when there are also artificial digits before the cut. -/
theorem average {M h p s a u d t v e f : ℝ} (hm : 0 ≤ M) (hh : 0 ≤ h)
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hf : 0 ≤ f) (cap : h ≤ 0.355*M)
    (budget : p+s ≤ beta*(M+h)) (cut : h - loss M ≤ u + alpha*(v+e+f)) :
    outside M p a u d t v e f + (marked u d t v e f + B Z h s)/2 ≤
      0.999*M + loss M := by
  have basic := rate hm hh ha cap budget
  unfold outside marked B
  unfold B at basic
  rw [K] at basic ⊢
  linarith only [basic,cut,loss_nonneg hm,mul_nonneg posAlpha.le ht,
    mul_nonneg posAlpha.le hf]

/-- Convert both projection estimates into the polynomial times the
exponential bound, allowing a zero count. -/
theorem fixed {M h p s a u d t v e f U : ℝ} (hm : 0 ≤ M) (hh : 0 ≤ h)
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hf : 0 ≤ f) (cap : h ≤ 0.355*M)
    (budget : p+s ≤ beta*(M+h)) (cut : h - loss M ≤ u + alpha*(v+e+f))
    (first : U ≤ (3:ℝ)^(outside M p a u d t v e f + marked u d t v e f))
    (second : U ≤ (3:ℝ)^(outside M p a u d t v e f + B Z h s)) :
    U ≤ 27*(3*M+1)*(3:ℝ)^(0.999*M) := by
  have est := average (d:=d) hm hh ha ht hf cap budget cut
  have total : U ≤ (3:ℝ)^(loss M + 0.999*M) := by
    rcases le_total (marked u d t v e f) (B Z h s) with h₁|h₂
    · exact first.trans (rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith only [h₁,est]))
    · exact second.trans (rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith only [h₂,est]))
  rw [loss, rpow_add (by norm_num), rpow_add (by norm_num),
    rpow_logb (by norm_num) (by norm_num) (by positivity),
    show (3:ℝ)^(3:ℝ) = 27 by norm_num] at total
  exact total

#print axioms marked_prices
#print axioms rate
#print axioms cut_for_group
#print axioms fixed
end CollatzConjecture.CrossFixed

/-!
# Offset bound up to 1.355 M inverse odd steps

When M is at least 100 the leading binary term costs at most 0.01 M R
after normalization. The odd letters cost at most (3/4) · 1.355 M R.
-/

namespace CollatzConjecture.CrossWideGain

open FitsWindowDeterminant FitsBinarySuffix

private theorem accumulated {U : List Bool} {a : ℕ} {G : ℝ}
    (gain : ∀ p s : List Bool, U = p ++ true :: s →
      (3:ℝ)^p.count true ≤ G * 2^(a+p.length)) :
    2 * (offset U:ℝ) ≤ (U.count true:ℝ) * G * 2^(a+U.length) := by
  induction U using List.reverseRecOn with
  | nil => simp [offset]
  | append_singleton w b ih =>
    have prev := ih (fun p s eq => gain p (s ++ [b]) (by simp [eq]))
    cases b
    · simp [offset_append, offset, pow_succ, ← Nat.add_assoc]
      linarith only [prev]
    · have last := gain w [] rfl
      simp [offset_append, offset, pow_succ, ← Nat.add_assoc]
      linarith only [prev, last]

/-- The gain assumption is needed only immediately before an odd step. -/
theorem real_bound {U : List Bool} {M a : ℕ} {d : ℤ} {R : ℝ}
    (hm : 100 ≤ M) (cnt : (U.count true:ℝ) ≤ 1.355*(M:ℝ))
    (hd : 0 ≤ d) (ha : d < 2^a) (hg : 1 ≤ R)
    (gain : ∀ p s : List Bool, U = p ++ true :: s →
      (3:ℝ)^p.count true ≤ (3/2 * R) * 2^(a+p.length)) :
    0 ≤ P U d ∧ (P U d:ℝ) ≤ 2*M*R*2^(a+U.length) := by
  have scaled := mul_le_mul_of_nonneg_right cnt (by positivity : 0 ≤ R * 2^(a+U.length))
  have mr : (100:ℝ) ≤ M*R :=
    (show (100:ℝ) ≤ M by exact_mod_cast hm).trans
      (le_mul_of_one_le_right (by positivity) hg)
  have hp : (0:ℝ) ≤ 2^(a+U.length) := by positivity
  have scale := mul_le_mul_of_nonneg_right mr hp
  have base : (2:ℝ)^U.length * (1+(d:ℝ)) ≤ 2^(a+U.length) := by
    rw [Nat.add_comm, pow_add]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show 1+d ≤ (2:ℤ)^a by omega))
      (by positivity)
  have nn := (offset_bounds U).1
  unfold P
  push_cast
  exact ⟨by positivity, by linarith only [base, accumulated gain, scaled, scale, hp]⟩

#print axioms real_bound

end CollatzConjecture.CrossWideGain

/-!
# From prefix gain bounds to integer records at excess ratio 1.355

Round the normalized offset up once, independently of the word and
prefix length. The same integer then bounds differences at a common cut.
-/

namespace CollatzConjecture.WideRecords

open FitsBinarySuffix FitsBinaryFamily

noncomputable def bound (M : ℕ) (ε : ℝ) : ℤ :=
  ⌈2 * (M:ℝ) * (2:ℝ)^(ε * (M:ℝ))⌉

variable {ε : ℝ}

theorem bound_nonneg (M : ℕ) : 0 ≤ bound M ε := by
  apply Int.ceil_nonneg_of_neg_one_lt
  exact lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) (by positivity)

theorem bound_le {M : ℕ} (hm : 100 ≤ M) (positive : 0 ≤ ε) :
    (bound M ε : ℝ) ≤ 3 * (M:ℝ) * (2:ℝ)^(ε * (M:ℝ)) := by
  have h : 1 ≤ (M:ℝ) * (2:ℝ)^(ε * (M:ℝ)) :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ M by omega))
      (Real.one_le_rpow (by norm_num) (by positivity))
  unfold bound
  refine (Int.ceil_lt_add_one _).le.trans ?_
  linarith only [h]

theorem beta_power : (2:ℝ)^CrossLog.beta = 3/2 := by
  have h : (2:ℝ)^CrossLog.lam = 3 :=
    Real.rpow_logb (by norm_num : (0:ℝ) < 2) (by norm_num) (by norm_num)
  rw [CrossLog.beta, Real.rpow_sub (by norm_num : (0:ℝ) < 2), h, Real.rpow_one]

variable {H N a M r : ℕ} {u d : ℤ} {w : List Bool}

/-- One bound for every prefix, including the empty and full words. -/
theorem prefixes (hm : 100 ≤ M) (positive : 0 ≤ ε) (excess : (w.count true:ℝ) ≤ 1.355 * (M:ℝ))
    (hd : 0 ≤ d) (ha : d < 2^a)
    (cap : ∀ j ≤ w.length, (3:ℝ)^(w.take j).count true ≤
      2^(CrossLog.beta + ε * (M:ℝ)) * 2^(a+j))
    (j : ℕ) (hj : j ≤ w.length) :
    0 ≤ P (w.take j) d ∧ P (w.take j) d ≤ bound M ε * 2^(a+j) := by
  have h := congrArg (List.count true) (List.take_append_drop j w)
  rw [List.count_append] at h
  have cnt : ((w.take j).count true:ℝ) ≤ 1.355 * (M:ℝ) := by
    exact (Nat.cast_le.mpr (show (w.take j).count true ≤ w.count true by omega)).trans excess
  have hg : 1 ≤ (2:ℝ)^(ε * (M:ℝ)) := Real.one_le_rpow (by norm_num) (by positivity)
  have pre (p s : List Bool) (eq : w.take j = p ++ true :: s) :
      (3:ℝ)^p.count true ≤ 3/2 * 2^(ε * (M:ℝ)) * 2^(a+p.length) := by
    have split : w = p ++ ((true :: s) ++ w.drop j) := by
      rw [← List.append_assoc, ← eq, List.take_append_drop]
    have len : p.length ≤ w.length := by rw [split, List.length_append]; omega
    have q := cap p.length len
    rwa [split, List.take_left, Real.rpow_add (by norm_num : (0:ℝ) < 2), beta_power] at q
  obtain ⟨nn, upper⟩ := CrossWideGain.real_bound hm cnt hd ha hg pre
  rw [List.length_take, min_eq_left hj] at upper
  have ceil : 2 * (M:ℝ) * (2:ℝ)^(ε * (M:ℝ)) ≤ (bound M ε:ℝ) := Int.le_ceil _
  have big := upper.trans (mul_le_mul_of_nonneg_right ceil (by positivity))
  exact ⟨nn, by exact_mod_cast big⟩

/-- Supply the offset field in a record directly from the padded gain cap. -/
theorem record (len : a + w.length = N) (cnt : w.count true = r)
    (lift : |u| ≤ (3:ℤ)^M) (legal : (3:ℤ)^r ∣ 2^(H+N) * u - P w d)
    (hm : 100 ≤ M) (positive : 0 ≤ ε) (excess : (r:ℝ) ≤ 1.355 * (M:ℝ))
    (hd : 0 ≤ d) (ha : d < 2^a)
    (cap : ∀ j ≤ w.length, (3:ℝ)^(w.take j).count true ≤
      2^(CrossLog.beta + ε * (M:ℝ)) * 2^(a+j)) :
    Record H N a M r (bound M ε) u d w := by
  have full := prefixes hm positive (by rwa [cnt]) hd ha cap w.length le_rfl
  rw [List.take_length, len] at full
  exact ⟨len, cnt, lift, legal, by rw [abs_of_nonneg full.1]; exact full.2⟩

#print axioms bound_nonneg
#print axioms bound_le
#print axioms prefixes
#print axioms record

end CollatzConjecture.WideRecords

/-!
# Offsets at a cut in the augmented word

The initial bits are ordinary binary digits. Only the remaining word
contributes inverse odd letters. A cut can lie in either part.
-/

namespace CollatzConjecture.WidePrefix

open FitsWindowDeterminant FitsBinarySuffix

/-- Most significant digit first, without the odd-letter factor of three. -/
def bits : List Bool → ℤ
  | [] => 0
  | false :: d => bits d
  | true :: d => 2^d.length + bits d

theorem bits_bounds (d : List Bool) : 0 ≤ bits d ∧ bits d < 2^d.length := by
  induction d with
  | nil => simp [bits]
  | cons b d ih =>
    have hp : (0:ℤ) < 2^d.length := by positivity
    cases b <;> simp only [bits, List.length_cons, pow_succ] <;> omega

def price (digits w : List Bool) (x : ℕ) : ℤ :=
  2^(x-digits.length) * bits (digits.take x) + offset (w.take (x-digits.length))

theorem nonneg (digits w : List Bool) (x : ℕ) : 0 ≤ price digits w x :=
  add_nonneg (mul_nonneg (by positivity) (bits_bounds _).1) (offset_bounds _).1

/-- The code P includes one extra leading unit. If the cut is beyond
the word, padding the code with zeroes still gives an upper bound. -/
private theorem compare_code (d : ℤ) (u : List Bool) (k : ℕ) (hk : u.length ≤ k) :
    (2:ℤ)^k * d + offset u ≤ 2^(k-u.length) * P u d := by
  rw [P, mul_add, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
  exact add_le_add (mul_le_mul_of_nonneg_left (by omega) (by positivity))
    (le_mul_of_one_le_left (offset_bounds u).1 (one_le_pow₀ (by norm_num)))

theorem two_beta : (2:ℝ)^CrossLog.beta = 3/2 := by
  have h : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  rw [CrossLog.beta, CrossLog.lam, Real.rpow_sub (by norm_num), Real.rpow_one,
    Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ h, Real.exp_log (by norm_num)]

variable {ε : ℝ} {M : ℕ} {digits w : List Bool}

/-- Uniform bound for all cuts, including cuts within the artificial prefix. -/
theorem bound (hm : 100 ≤ M) (positive : 0 ≤ ε) (cnt : (w.count true : ℝ) ≤ 1.355*(M:ℝ))
    (cap : ∀ j ≤ w.length, (3:ℝ)^(w.take j).count true ≤
      2^(CrossLog.beta + ε*(M:ℝ)) * 2^(digits.length+j)) (x : ℕ) :
    0 ≤ price digits w x ∧
      (price digits w x : ℝ) ≤ 2*(M:ℝ)*2^(ε*(M:ℝ))*2^x := by
  refine ⟨nonneg _ _ _, ?_⟩
  let k := x - digits.length
  let a := (digits.take x).length
  let u := w.take k
  let R := (2:ℝ)^(ε*(M:ℝ))
  have hk : u.length ≤ k := by simp [u]
  have width : a+k = x := by simp only [a, k, List.length_take]; omega
  have sub : (u.count true:ℝ) ≤ 1.355*(M:ℝ) := by
    have h := congrArg (List.count true) (List.take_append_drop k w)
    rw [List.count_append] at h
    exact (Nat.cast_le.mpr (show u.count true ≤ w.count true by unfold u; omega)).trans cnt
  have pre (p s : List Bool) (eq : u = p ++ true :: s) :
      (3:ℝ)^p.count true ≤ (3/2 * R) * 2^(a+p.length) := by
    have pos : 0 < u.length := by simp [eq]
    have full : a = digits.length := by unfold k at hk width; omega
    have split : w = p ++ ((true :: s) ++ w.drop k) := by
      rw [← List.append_assoc, ← eq, List.take_append_drop]
    have len : p.length ≤ w.length := by rw [split, List.length_append]; omega
    have h := cap p.length len
    rw [split, List.take_left, Real.rpow_add (by norm_num : (0:ℝ)<2), two_beta] at h
    rw [full]
    exact h
  have estimate := (CrossWideGain.real_bound hm sub (bits_bounds (digits.take x)).1
    (bits_bounds (digits.take x)).2
    (show 1 ≤ R from Real.one_le_rpow (by norm_num) (by positivity)) pre).2
  have cmp : (price digits w x : ℝ) ≤ (2:ℝ)^(k-u.length) * P u (bits (digits.take x)) := by
    unfold price
    exact_mod_cast compare_code (bits (digits.take x)) u k hk
  refine cmp.trans ((mul_le_mul_of_nonneg_left estimate (by positivity)).trans ?_)
  change (2:ℝ)^(k-u.length) * (2*M*R*2^(a+u.length)) ≤ 2*M*R*2^x
  rw [mul_left_comm, ← pow_add, show k-u.length+(a+u.length) = x by omega]

theorem int_bound {R : ℤ} (hm : 100 ≤ M) (positive : 0 ≤ ε) (cnt : (w.count true : ℝ) ≤ 1.355*(M:ℝ))
    (cap : ∀ j ≤ w.length, (3:ℝ)^(w.take j).count true ≤
      2^(CrossLog.beta + ε*(M:ℝ)) * 2^(digits.length+j))
    (hr : 2*(M:ℝ)*2^(ε*(M:ℝ)) ≤ (R:ℝ)) (x : ℕ) :
    0 ≤ price digits w x ∧ price digits w x ≤ R*2^x := by
  obtain ⟨pos, hi⟩ := bound hm positive cnt cap x
  refine ⟨pos, ?_⟩
  exact_mod_cast hi.trans (mul_le_mul_of_nonneg_right hr (by positivity : (0:ℝ) ≤ 2^x))

#print axioms bound
#print axioms int_bound

end CollatzConjecture.WidePrefix

/-!
# One crossing class with prescribed initial safe end

The word data and the changing intervals are inputs. The minimizing pair,
its common slope, the position for the short encoding, the two code counts,
and the resulting cardinality estimate are conclusions of the argument.
The construction of the chain from actual changes is separate.
-/

namespace CollatzConjecture.WideClass
open WidePrefix CrossSelect CrossLog FitsBinarySuffix

variable {ι : Type*} {U V : Finset ι} {H N a M h q : ℕ}
    {w digits : ι → List Bool} {u : ι → ℤ} {Safe : ι → Prop}

theorem count {C ε z ρ : ℝ} (pl : CrossPlan.Plan C ε z ρ) (large : 100 ≤ M) (gap : 2 ≤ h)
    (budget : ((M+h:ℕ):ℝ) ≤ C*(M:ℝ))
    (scale : (2:ℤ)^N ≤ 3^(M+h)) (pad : (3:ℤ)^(M+h) < 2^(N+1))
    (start : (2:ℤ)^q ≤ 3^(h-2))
    (sub : U ⊆ V)
    (width : ∀ i ∈ V, (digits i).length = a)
    (len : ∀ i ∈ V, a+(w i).length = N)
    (odds : ∀ i ∈ V, (w i).count true = M+h)
    (small : ∀ i ∈ V, |u i| ≤ (3:ℤ)^M)
    (moduli : ∀ i ∈ V, (3:ℤ)^(M+h) ∣ 2^(H+N)*u i-P (w i) (bits (digits i)))
    (cap : ∀ i ∈ V, ∀ j ≤ (w i).length, (3:ℝ)^((w i).take j).count true ≤
      2^(beta + ε*(M:ℝ))*2^(a+j))
    (hw : (V : Set ι).InjOn (fun i => digits i ++ w i))
    (good : ∀ i ∈ U, Safe i)
    (rival : ∀ i ∈ U, ∃ j ∈ V, i ≠ j ∧ Safe j ∧
      (digits i ++ w i).drop q = (digits j ++ w j).drop q)
    (changes : ∀ x, 1 ≤ x → x ≤ q → ∀ i ∈ U, ∀ j ∈ V, i ≠ j → Safe j →
      (digits i ++ w i).drop x = (digits j ++ w j).drop x →
      Chain H M h a q x (price (digits i) (w i) x-price (digits j) (w j) x)) :
    (U.card:ℝ) ≤ 75*(M:ℝ)*(3:ℝ)^(ρ*(M:ℝ)) := by
  rcases U.eq_empty_or_nonempty with he|hne
  · rw [he, Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨x,xpos,xle,⟨i,hi,j,hj,diff,safe,same⟩,inj⟩ :=
    CrossDelete.exists_drop_injOn sub hne hw good rival
  have c := changes x xpos xle i hi j hj diff safe same
  obtain ⟨e,L,t,t',z',congr,ht,hz,xe,ae,det,last,sm⟩ := endpoint gap xle c
  have upper := mul_le_mul_of_nonneg_right pl.high (Nat.cast_nonneg (α := ℝ) M)
  have sz (l : ι) (hl : l ∈ V) :=
    int_bound (digits := digits l) (w := w l) (R := WideRecords.bound M ε) large pl.positive
      (by rw [odds l hl]; exact budget.trans upper)
      (by rw [width l hl]; exact cap l hl) (Int.le_ceil _) x
  have sd : |price (digits i) (w i) x-price (digits j) (w j) x| ≤
      WideRecords.bound M ε*2^x := by
    have xi := sz i (sub hi)
    have xj := sz j hj
    rw [abs_le]
    constructor <;> omega
  have base : M+h ≤ N := by
    have : (w j).count true ≤ (w j).length := List.count_le_length
    have := len j hj
    have := odds j hj
    omega
  apply WideRate.crossing (u := u) (d := fun i => bits (digits i)) (w := w) (digits := digits)
    pl (by omega) xpos (WideRecords.bound_nonneg (ε := ε) M) congr ht hz xe ae det last
    (room gap xle start pad) scale sm sd _ (fun l hl => width l (sub hl)) inj base budget
    (WideRecords.bound_le large pl.positive) (fun l hl => cap l (sub hl))
  intro l hl
  have mem := sub hl
  have b := bits_bounds (digits l)
  rw [width l mem] at b
  exact WideRecords.record (len l mem) (odds l mem) (small l mem) (moduli l mem)
    large pl.positive (budget.trans upper) b.1 b.2 (cap l mem)

#print axioms count
end CollatzConjecture.WideClass

/-!
# Words carrying initial digits

The first a symbols contribute bits to the offset and have no odd
steps. Each subsequent true symbol contributes a bit and an odd step.
-/
namespace CollatzConjecture.CrossWord
open FitsWindowDeterminant

def cnt (a : ℕ) (w : List Bool) := (w.drop a).count true

def off (a : ℕ) (w : List Bool) : ℤ :=
  2^(w.length-a) * WidePrefix.bits (w.take a) + offset (w.drop a)

def mass (a : ℕ) (w : List Bool) : ℤ := 2^w.length + off a w

theorem nonneg (a : ℕ) (w : List Bool) : 0 ≤ off a w :=
  add_nonneg (mul_nonneg (by positivity) (WidePrefix.bits_bounds _).1) (offset_bounds _).1

@[simp] theorem cnt_nil (a : ℕ) : cnt a [] = 0 := by simp [cnt]
@[simp] theorem off_nil (a : ℕ) : off a [] = 0 := by simp [off, WidePrefix.bits, offset]
@[simp] theorem cnt_zero (w : List Bool) : cnt 0 w = w.count true := by simp [cnt]
@[simp] theorem off_zero (w : List Bool) : off 0 w = offset w := by
  simp [off, WidePrefix.bits]

theorem cnt_succ (a : ℕ) (b : Bool) (w : List Bool) :
    cnt (a+1) (b::w) = cnt a w := by simp [cnt]

theorem off_succ (a : ℕ) (b : Bool) (w : List Bool) :
    off (a+1) (b::w) = (if b then 2^w.length else 0) + off a w := by
  cases b <;> simp [off,WidePrefix.bits]
  rw [mul_add,← pow_add, show w.length-a+min a w.length = w.length by omega]
  ring

theorem cnt_append (a : ℕ) (p q : List Bool) :
    cnt a (p ++ q) = cnt a p + cnt (a-p.length) q := by
  induction p generalizing a with
  | nil => simp
  | cons b p ih =>
    cases a
    · simp only [cnt_zero,Nat.zero_sub,List.count_append]
    · simp only [List.cons_append,cnt_succ,List.length_cons,Nat.succ_sub_succ_eq_sub,ih]

theorem off_append (a : ℕ) (p q : List Bool) :
    off a (p ++ q) = 2^q.length * off a p + 3^(cnt a p)*off (a-p.length) q := by
  induction p generalizing a with
  | nil => simp
  | cons b p ih =>
    cases a
    · simp only [off_zero,cnt_zero,Nat.zero_sub,offset_append]
    · simp only [List.cons_append,off_succ,cnt_succ,List.length_cons,
        Nat.succ_sub_succ_eq_sub,ih,List.length_append,pow_add]
      cases b <;> simp
      ring

#print axioms off_append
end CollatzConjecture.CrossWord

/-! Bounds for the affine mass of a word with an initial run of artificial digits. -/

namespace CollatzConjecture.CrossGrowth
open CrossWord FitsWindowDeterminant

theorem two_le_mass (a : ℕ) (w : List Bool) :
    (2:ℤ)^w.length ≤ mass a w :=
  le_add_of_nonneg_right (CrossWord.nonneg a w)

theorem mass_cons (a : ℕ) (b : Bool) (w : List Bool) :
    mass (a-1) w ≤ mass a (b::w) ∧ mass a (b::w) ≤ 3*mass (a-1) w := by
  have hp : (0:ℤ) ≤ 2^w.length := by positivity
  cases a with
  | zero =>
    have h := (offset_bounds w).1
    cases b <;> simp only [mass, Nat.zero_sub, off_zero, offset, List.length_cons, pow_succ] <;>
      omega
  | succ a =>
    have h := CrossWord.nonneg a w
    cases b <;> simp [mass, off_succ, pow_succ] <;> omega

theorem three_le_mass (a : ℕ) (w : List Bool) :
    (3:ℤ)^(cnt a w) ≤ mass a w := by
  induction w generalizing a with
  | nil => simp [mass]
  | cons b w ih =>
    cases a with
    | succ a =>
      rw [cnt_succ]
      exact (ih a).trans (mass_cons (a+1) b w).1
    | zero =>
      cases b with
      | false =>
        simpa [cnt] using (ih 0).trans (mass_cons 0 false w).1
      | true =>
        have h := ih 0
        simp only [cnt_zero, List.count_cons_self, mass, off_zero, offset, List.length_cons,
          pow_succ] at h ⊢
        omega

theorem mass_append (a : ℕ) (w : List Bool) (b : Bool) :
    2*mass a w ≤ mass a (w ++ [b]) ∧ mass a (w ++ [b]) ≤ 3*mass a w := by
  have one (k : ℕ) : off k [b] = if b then 1 else 0 := by
    cases k <;> cases b <;> simp [off_succ, offset]
  have h := three_le_mass a w
  have hp : (0:ℤ) ≤ 3^(cnt a w) := by positivity
  unfold mass at h ⊢
  rw [List.length_append, off_append, one]
  cases b <;> simp [pow_succ] <;> omega

#print axioms two_le_mass
#print axioms mass_cons
#print axioms three_le_mass
#print axioms mass_append
end CollatzConjecture.CrossGrowth

/-!
# Recovering words with an artificial prefix by parity

A final true bit contributes an odd summand, even when the entire word
consists of artificial digits. Once the last bit is known, the length
determines whether to subtract it from the odd count.
-/

namespace CollatzConjecture.CrossParity
open CrossWord

theorem off_singleton (a : ℕ) (b : Bool) :
    off a [b] = if b then 1 else 0 := by
  cases a <;> cases b <;> simp [off_succ, FitsWindowDeterminant.offset]

theorem last_bit (a : ℕ) (p : List Bool) (b : Bool) :
    (2 : ℤ) ∣ off a (p ++ [b]) ↔ b = false := by
  rw [off_append, List.length_singleton, pow_one, off_singleton,
      dvd_add_right (dvd_mul_right _ _)]
  have h : ¬ (2 : ℤ) ∣ 3 ^ cnt a p :=
    fun hd => (by decide : ¬ (2 : ℤ) ∣ 3) (Int.prime_two.dvd_of_dvd_pow hd)
  cases b <;> simp [h]

/-- At fixed length and odd count the offset modulo two to the word length
determines every bit, including all the artificial digits. -/
theorem unique {a : ℕ} {p q : List Bool}
    (len : p.length = q.length) (cnts : cnt a p = cnt a q)
    (div : (2 : ℤ) ^ p.length ∣ off a p - off a q) : p = q := by
  induction p using List.reverseRecOn generalizing q with
  | nil => simpa using len.symm
  | append_singleton p b ih =>
    cases q using List.reverseRecOn with
    | nil => simp at len
    | append_singleton q c =>
      simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at len
      rw [List.length_append, List.length_singleton, pow_succ'] at div
      have hd := (dvd_mul_right _ _).trans div
      have same : b = c := by
        have h : b = false ↔ c = false := by
          rw [← last_bit a p, ← last_bit a q]
          exact ⟨fun h => (dvd_sub_right h).mp hd, fun h => (dvd_sub_left h).mp hd⟩
        cases b <;> cases c <;> simp at h ⊢
      subst c
      rw [cnt_append, cnt_append, len, Nat.add_right_cancel_iff] at cnts
      rw [off_append, off_append, cnts, ← len, List.length_singleton, pow_one,
          add_sub_add_right_eq_sub, ← mul_sub] at div
      have hp := ih len cnts ((mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)).mp div)
      rw [hp]

end CollatzConjecture.CrossParity

/-!
# A signed window from one legal change of an augmented word

The two artificial prefixes may differ inside the changed block. Only
the ordinary odd steps before that block enter the common power of three.
-/

namespace CollatzConjecture.CrossChange
open CrossWord FitsWindowDeterminant

def Legal (a H M h : ℕ) (w : List Bool) : Prop :=
  ∃ u : ℤ, 0 < u ∧ u < 3^M ∧
    (3:ℤ)^(M+h) ∣ 2^(H+w.length)*u - (2^(w.length-a) + off a w)

private theorem cancelTwos {a b : ℕ} {u : ℤ}
    (hd : (3 : ℤ) ^ a ∣ 2 ^ b * u) : (3 : ℤ) ^ a ∣ u :=
  Int.prime_three.pow_dvd_of_dvd_mul_left _
    (fun h => (by decide : ¬ (3 : ℤ) ∣ 2) (Int.prime_three.dvd_of_dvd_pow h)) hd

private theorem scale {M h E r L : ℕ} {z v : ℤ}
    (hr : r ≤ M) (hz : z ≠ 0) (hs : |z| < 3 ^ L) (hv : |v| < 3 ^ M)
    (hd : (3 : ℤ) ^ (M+h) ∣ 2 ^ E * v - 3 ^ r * z) :
    ∃ t, Window E L h (M-r) z t := by
  have dv : (3 : ℤ) ^ r ∣ v := by
    apply cancelTwos (b := E)
    exact (dvd_sub_left (dvd_mul_right _ z)).mp
      ((pow_dvd_pow _ (show r ≤ M+h by omega)).trans hd)
  obtain ⟨t, rfl⟩ := dv
  refine ⟨t, hz, hs, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 3 ^ r)] at hv
    apply lt_of_mul_lt_mul_left _ (by positivity : (0 : ℤ) ≤ 3 ^ r)
    rwa [← pow_add, Nat.add_sub_of_le hr]
  · rw [mul_left_comm, ← mul_sub] at hd
    apply (mul_dvd_mul_iff_left (by positivity : (3 : ℤ) ^ r ≠ 0)).mp
    rwa [← pow_add, show r + (M-r+h) = M+h by omega]

/-- Changing a safe block while preserving its ordinary odd count yields
the required signed congruence, even if the block includes artificial bits. -/
theorem window {a H M h : ℕ} {p m b s : List Bool}
    (hr : cnt a p ≤ M)
    (base : Legal a H M h (p ++ m ++ s))
    (alt : Legal a H M h (p ++ b ++ s))
    (len : m.length = b.length)
    (cnts : cnt (a-p.length) m = cnt (a-p.length) b)
    (diff : m ≠ b)
    (ms : mass (a-p.length) m ≤ 3^(h-2))
    (bs : mass (a-p.length) b ≤ 3^(h-2)) :
    ∃ t, Window (H+p.length+m.length) (h-2) h (M-cnt a p)
      (off (a-p.length) m - off (a-p.length) b) t := by
  obtain ⟨u, hu, hu', du⟩ := base
  obtain ⟨v, hv, hv', dv⟩ := alt
  apply scale (v := u-v) hr
  · intro hz
    exact diff (CrossParity.unique len cnts (by rw [hz]; exact dvd_zero _))
  · unfold mass at ms bs
    rw [abs_lt]
    have pm : (0:ℤ) < 2^m.length := by positivity
    have pb : (0:ℤ) < 2^b.length := by positivity
    constructor <;> linarith only [pm,pb,ms,bs,nonneg (a-p.length) m,nonneg (a-p.length) b]
  · rw [abs_lt]
    omega
  · apply cancelTwos (b := s.length)
    have hd := dvd_sub du dv
    simp only [List.length_append, off_append, cnt_append, ← len, ← cnts, pow_add] at hd ⊢
    convert hd using 1
    ring

#print axioms window
end CollatzConjecture.CrossChange

/-!
# A safe change on a half-open interval

Agreement outside [i,e) and equal total odd counts give the common exterior
and local odd count needed for the signed determinant window.
-/

namespace CollatzConjecture.CrossInterval
open CrossWord CrossChange FitsWindowDeterminant

def chunk (v : List Bool) (i e : ℕ) := (v.drop i).take (e-i)

def Rival (a h : ℕ) (v w : List Bool) (i e : ℕ) : Prop :=
  v ≠ w ∧ v.take i = w.take i ∧ v.drop e = w.drop e ∧
    mass (a-i) (chunk w i e) ≤ 3^(h-2)

theorem chunk_length {v : List Bool} {i e : ℕ} (ev : e ≤ v.length) :
    (chunk v i e).length = e-i := by
  rw [chunk, List.length_take, List.length_drop, min_eq_left (by omega)]

theorem assemble (v : List Bool) {i e : ℕ} (ie : i ≤ e) :
    v.take i ++ chunk v i e ++ v.drop e = v := by
  rw [chunk, ← List.take_add, Nat.add_sub_of_le ie, List.take_append_drop]

/-- A rival gives a signed window whose offset has fewer than e-i factors
of two, including when the interval contains artificial digits. -/
theorem window {a H M h i e : ℕ} {v w : List Bool}
    (hr : cnt a (v.take i) ≤ M) (ie : i ≤ e) (ev : e ≤ v.length)
    (base : Legal a H M h v) (alt : Legal a H M h w)
    (len : v.length = w.length) (cnts : cnt a v = cnt a w)
    (safe : mass (a-i) (chunk v i e) ≤ 3^(h-2)) (r : Rival a h v w i e) :
    ∃ t, Window (H+e) (h-2) h (M-cnt a (v.take i))
        (off (a-i) (chunk v i e) - off (a-i) (chunk w i e)) t ∧
      ¬ (2:ℤ)^(e-i) ∣ off (a-i) (chunk v i e) - off (a-i) (chunk w i e) := by
  obtain ⟨ne,head,tail,other⟩ := r
  have pre : (v.take i).length = i := by
    rw [List.length_take, min_eq_left (ie.trans ev)]
  have lv := chunk_length (i := i) ev
  have lw := chunk_length (i := i) (ev.trans_eq len)
  have same := lv.trans lw.symm
  have left := assemble v ie
  have right : v.take i ++ chunk w i e ++ v.drop e = w := by
    rw [head,tail,assemble w ie]
  have diff : chunk v i e ≠ chunk w i e := by
    intro he
    rw [he,right] at left
    exact ne left.symm
  have localCnt : cnt (a-i) (chunk v i e) = cnt (a-i) (chunk w i e) := by
    rw [← left, ← right] at cnts
    simp only [cnt_append, List.length_append, lv, lw, pre] at cnts
    omega
  rw [← left] at base
  rw [← right] at alt
  obtain ⟨t,win⟩ := CrossChange.window hr base alt same (by rwa [pre]) diff
    (by rwa [pre]) (by rwa [pre])
  rw [pre,lv,Nat.add_assoc, Nat.add_sub_of_le ie] at win
  refine ⟨t,win,fun hd => diff (CrossParity.unique same localCnt ?_)⟩
  rwa [lv]

#print axioms window
end CollatzConjecture.CrossInterval

/-! Maximal safe windows may cross any interior cut of the augmented word. -/
namespace CollatzConjecture.CrossEnds
open CrossWord CrossGrowth

def seg (v : List Bool) (i e : ℕ) := (v.drop i).take (e-i)

def Maximal (a h : ℕ) (v : List Bool) (i e : ℕ) : Prop :=
  i ≤ e ∧ e < v.length ∧ mass (a-i) (seg v i e) ≤ 3^(h-2) ∧
    3^(h-2) < mass (a-i) (seg v i (e+1))

variable {a h : ℕ} {v : List Bool} {i e f : ℕ}

/-- Stop just before the mass of a prefix first exceeds the threshold. -/
theorem exists_maximal (hi : i ≤ v.length) (hu : (3:ℤ)^(h-2) < mass (a-i) (v.drop i)) :
    ∃ e, Maximal a h v i e := by
  have hex : ∃ j, i ≤ j ∧ (3:ℤ)^(h-2) < mass (a-i) (seg v i j) := by
    refine ⟨v.length, hi, ?_⟩
    rwa [seg, List.take_of_length_le (by simp)]
  obtain ⟨hmin, hbad⟩ := Nat.find_spec hex
  have hlen : Nat.find hex ≤ v.length :=
    Nat.find_min' hex ⟨hi, by rwa [seg, List.take_of_length_le (by simp)]⟩
  have hlt : i < Nat.find hex := by
    apply lt_of_le_of_ne hmin
    intro heq
    rw [← heq, seg, Nat.sub_self, List.take_zero] at hbad
    have hsafe : mass (a-i) [] ≤ (3:ℤ)^(h-2) := by
      simpa [mass] using (one_le_pow₀ (n := h-2) (by norm_num : (1:ℤ) ≤ 3))
    exact (not_lt_of_ge hsafe) hbad
  refine ⟨Nat.find hex - 1, by omega, by omega, ?_, ?_⟩
  · exact le_of_not_gt fun hn => Nat.find_min hex (by omega) ⟨by omega, hn⟩
  · rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find hex)]

theorem seg_step (a : ℕ) (hi : i ≤ e) (he : e < v.length) :
    2*mass (a-i) (seg v i e) ≤ mass (a-i) (seg v i (e+1)) := by
  have hk : e-i < (v.drop i).length := by rw [List.length_drop]; omega
  unfold seg
  rw [show e+1-i = e-i+1 by omega, List.take_succ_eq_append_getElem hk]
  exact (mass_append _ _ _).1

theorem seg_mono (a : ℕ) (hi : i ≤ e) (hef : e ≤ f) (hf : f ≤ v.length) :
    mass (a-i) (seg v i e) ≤ mass (a-i) (seg v i f) := by
  induction f, hef using Nat.le_induction with
  | base => exact le_rfl
  | succ f hef ih =>
    have h₁ := ih (by omega)
    have h₂ := seg_step a (show i ≤ f by omega) (show f < v.length by omega)
    have h₃ : (0:ℤ) ≤ mass (a-i) (seg v i f) := le_trans (by positivity) (two_le_mass _ _)
    omega

theorem seg_cons (a : ℕ) (hi : i < e) (he : e ≤ v.length) :
    mass (a-(i+1)) (seg v (i+1) e) ≤ mass (a-i) (seg v i e) ∧
    mass (a-i) (seg v i e) ≤ 3*mass (a-(i+1)) (seg v (i+1) e) := by
  have hik : i < v.length := by omega
  have hs : seg v i e = v[i] :: seg v (i+1) e := by
    unfold seg
    rw [List.drop_eq_getElem_cons hik, show e-i = e-(i+1)+1 by omega, List.take_succ_cons]
  rw [hs, ← Nat.sub_sub]
  exact mass_cons _ _ _

/-- Removing the initial letter costs at most a factor of three,
whereas two new letters gain at least a factor of four. -/
theorem ends (x : Maximal a h v i e) (y : Maximal a h v (i+1) f) :
    e ≤ f ∧ f ≤ e+2 := by
  obtain ⟨hi, he, hs, hu⟩ := x
  obtain ⟨hj, hf, ht, hw⟩ := y
  constructor
  · by_contra! hfe
    have h₁ := (seg_cons a (show i < e by omega) he.le).1
    have h₂ := seg_mono a (show i+1 ≤ f+1 by omega) hfe he.le
    omega
  · by_contra! hef
    have h₁ := (seg_cons a (show i < e+1 by omega) he).2
    have h₂ := seg_step a (show i+1 ≤ e+1 by omega) (show e+1 < v.length by omega)
    have h₃ := seg_step a (show i+1 ≤ e+1+1 by omega) (show e+1+1 < v.length by omega)
    have h₄ := seg_mono a (show i+1 ≤ e+1+1+1 by omega) hef hf.le
    have h₅ : (0:ℤ) ≤ 3^(h-2) := by positivity
    omega

#print axioms exists_maximal
#print axioms ends
end CollatzConjecture.CrossEnds

/-!
# Trimming the common part of two augmented words

At a cut the offset agrees with the prefix price. For words with equal
odd count, a common suffix scales the offset difference by a power of two.
-/

namespace CollatzConjecture.CrossTrim
open CrossWord

theorem take_price (d w : List Bool) {x : ℕ} (hx : x ≤ (d ++ w).length) :
    off d.length ((d ++ w).take x) = WidePrefix.price d w x := by
  rw [off, WidePrefix.price, List.length_take, min_eq_left hx,
      List.drop_take, List.drop_left, List.take_take, min_comm d.length x,
      ← List.take_take, List.take_left]

theorem trim {a x e : ℕ} {v w : List Bool}
    (xe : x ≤ e) (ev : e ≤ v.length) (ew : e ≤ w.length)
    (eq : v.drop x = w.drop x) (cnts : cnt a v = cnt a w) :
    off a (v.take e) - off a (w.take e) =
      2^(e-x) * (off a (v.take x) - off a (w.take x)) := by
  have lv : (v.take x).length = x := List.length_take_of_le (xe.trans ev)
  have lw : (w.take x).length = x := List.length_take_of_le (xe.trans ew)
  have cv := congrArg (cnt a) (List.take_append_drop x v)
  have cw := congrArg (cnt a) (List.take_append_drop x w)
  rw [cnt_append, lv, eq, cnts] at cv
  rw [cnt_append, lw] at cw
  have same : cnt a (v.take x) = cnt a (w.take x) := Nat.add_right_cancel (cv.trans cw.symm)
  have cut (u : List Bool) : u.take e = u.take x ++ (u.drop x).take (e-x) := by
    rw [← List.take_add, Nat.add_sub_of_le xe]
  have tail : ((w.drop x).take (e-x)).length = e-x :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  rw [cut v, cut w, off_append, off_append, eq, lv, lw, same, tail,
      add_sub_add_right_eq_sub, mul_sub]

theorem full {d w : List Bool} :
    2^((d ++ w).length-d.length) + off d.length (d ++ w) =
      FitsBinarySuffix.P w (WidePrefix.bits d) := by
  rw [off, List.take_left, List.drop_left, List.length_append, Nat.add_sub_cancel_left,
      FitsBinarySuffix.P, mul_add, mul_one, add_assoc]

end CollatzConjecture.CrossTrim

/-!
# From safe alternatives to the arithmetic chain

The base word may have many alternative fillings. The first alternative
is chosen separately so that it can be the minimizing pair used for the
shortened code. Only the base word needs a fixed list of maximal ends.
-/
namespace CollatzConjecture.CrossTrace
open CrossWord CrossChange CrossInterval CrossEnds CrossSelect FitsWindowDeterminant

theorem step (a M : ℕ) (v : List Bool) (i : ℕ) :
    M-cnt a (v.take (i+1)) ≤ M-cnt a (v.take i) ∧
    M-cnt a (v.take i) ≤ M-cnt a (v.take (i+1))+1 := by
  have h := congrArg (cnt a) (List.take_add (l := v) (i := i) (j := 1))
  rw [cnt_append] at h
  have b : ∀ k, cnt k ((v.drop i).take 1) ≤ 1 := by
    intro k
    unfold cnt
    apply List.count_le_length.trans
    rw [List.length_drop,List.length_take]
    omega
  specialize b (a-(v.take i).length)
  omega

theorem chain {a H M h n q x : ℕ} {v w : List Bool} {e : ℕ → ℕ}
    (leg : Legal a H M h v) (eq : e 0 = q) (qn : q ≤ n) (an : a ≤ n)
    (hr : ∀ i ≤ n, cnt a (v.take i) ≤ M)
    (maxi : ∀ i ≤ n, Maximal a h v i (e i))
    (others : ∀ i ≤ n, ∃ b, Legal a H M h b ∧ v.length = b.length ∧
      cnt a v = cnt a b ∧ Rival a h v b i (e i))
    (alt : Legal a H M h w) (len : v.length = w.length) (counts : cnt a v = cnt a w)
    (first : Rival a h v w 0 q) (xq : x ≤ q) (same : v.drop x = w.drop x) :
    Chain H M h a q x (off a (v.take x) - off a (w.take x)) := by
  have get (i : ℕ) (hi : i ≤ n) :
      ∃ z t : ℤ, Window (H+e i) (h-2) h (M-cnt a (v.take i)) z t ∧
        (¬ (2:ℤ)^(e i-i) ∣ z) ∧
        (i = 0 → z = 2^(q-x)*(off a (v.take x) - off a (w.take x))) := by
    obtain ⟨ie,ev,safe,_⟩ := maxi i hi
    by_cases zero : i = 0
    · subst i
      rw [eq] at ie ev safe ⊢
      obtain ⟨t,win,nd⟩ := CrossInterval.window (hr 0 hi) ie ev.le leg alt len counts safe first
      refine ⟨_,t,win,nd,fun _ => ?_⟩
      simpa only [chunk, List.drop_zero,Nat.sub_zero] using
        CrossTrim.trim xq ev.le (ev.le.trans_eq len) same counts
    · obtain ⟨b,legal,le,ct,rival⟩ := others i hi
      obtain ⟨t,win,nd⟩ := CrossInterval.window (hr i hi) ie ev.le leg legal le ct safe rival
      exact ⟨_,t,win,nd,fun bad => (zero bad).elim⟩
  choose! z t prop using get
  refine ⟨n,fun i => M-cnt a (v.take i),e,z,t,by simp,eq,qn,an,(maxi n le_rfl).1,
    fun i _ => step a M v i,fun i hi => ends (maxi i (by omega)) (maxi (i+1) hi),
    fun i hi => (prop i hi).1,(prop 0 (by omega)).2.2 rfl,(prop n le_rfl).2.1⟩

#print axioms chain
end CollatzConjecture.CrossTrace

/-!
# Determining a lift from the prefix through the M-th ordinary odd step

The remaining letters affect the augmented offset only by a multiple of
three to the power M. Equal word lengths give the same coefficient on the
shared prefix and the same leading unit.
-/

namespace CollatzConjecture.CrossUnique
open CrossWord

private theorem cancelTwos {m b : ℕ} {t : ℤ}
    (hd : (3 : ℤ)^m ∣ 2^b * t) : (3 : ℤ)^m ∣ t :=
  Int.prime_three.pow_dvd_of_dvd_mul_left _
    (fun h => (by decide : ¬ (3 : ℤ) ∣ 2) (Int.prime_three.dvd_of_dvd_pow h)) hd

theorem lift {a H M h Q : ℕ} {v w : List Bool} {u z : ℤ}
    (len : v.length = w.length) (q : Q ≤ v.length)
    (hu : 0 < u) (hu' : u < 3^M) (hz : 0 < z) (hz' : z < 3^M)
    (l : (3:ℤ)^(M+h) ∣ 2^(H+v.length)*u - (2^(v.length-a) + off a v))
    (r : (3:ℤ)^(M+h) ∣ 2^(H+w.length)*z - (2^(w.length-a) + off a w))
    (hc : cnt a (v.take Q) = M) (eq : v.take Q = w.take Q) : u = z := by
  have tail : (3:ℤ)^M ∣ off a v - off a w := by
    have hv := congrArg (off a) (List.take_append_drop Q v)
    have hw := congrArg (off a) (List.take_append_drop Q w)
    rw [off_append, List.length_drop, hc, List.length_take_of_le q] at hv
    rw [off_append, List.length_drop, ← len, ← eq, hc, List.length_take_of_le q] at hw
    rw [← hv, ← hw, add_sub_add_left_eq_sub, ← mul_sub]
    exact dvd_mul_right _ _
  rw [← len] at r
  have diff := (pow_dvd_pow (3:ℤ) (Nat.le_add_right M h)).trans (dvd_sub l r)
  rw [sub_sub_sub_comm, add_sub_add_left_eq_sub, ← mul_sub] at diff
  have hd : (3:ℤ)^M ∣ u - z := cancelTwos ((dvd_sub_left tail).mp diff)
  have small : |u - z| < 3^M := by rw [abs_lt]; omega
  exact sub_eq_zero.mp (abs_eq_zero.mp (Int.eq_zero_of_dvd_of_nonneg_of_lt
    (abs_nonneg _) small ((dvd_abs _ _).mpr hd)))

end CollatzConjecture.CrossUnique

/-! The first maximal window admitting no safe replacement in the group. -/
namespace CollatzConjecture.CrossStop
open CrossWord CrossEnds CrossInterval

theorem cnt_mono (a : ℕ) (v : List Bool) {i j : ℕ} (le : i ≤ j) :
    cnt a (v.take i) ≤ cnt a (v.take j) := by
  obtain ⟨t, ht⟩ := List.take_prefix_take_left (l := v) le
  rw [← ht, cnt_append]
  exact Nat.le_add_right _ _

theorem first_failure {V : Set (List Bool)} {v : List Bool} {a h M Q : ℕ}
    (hv : v ∈ V) (hQ : Q ≤ v.length) (hp : cnt a (v.take Q) = M)
    (ht : cnt a v = M+h) (hh : 2 ≤ h) (hinj : V.InjOn (fun w => w.take Q)) :
    ∃ (J : ℕ) (e : ℕ → ℕ), J ≤ Q ∧ (∀ i ≤ J, Maximal a h v i (e i)) ∧
      (∀ i < J, ∃ w ∈ V, Rival a h v w i (e i)) ∧
      ¬ ∃ w ∈ V, Rival a h v w J (e J) := by
  classical
  -- Every suffix starting through Q contains at least h ordinary odd steps.
  have windows : ∀ i ≤ Q, ∃ e, Maximal a h v i e := by
    intro i hi
    have hil := hi.trans hQ
    have split := cnt_append a (v.take i) (v.drop i)
    rw [List.take_append_drop, List.length_take, min_eq_left hil] at split
    have hpre := cnt_mono a v hi
    have lower : h-2 < cnt (a-i) (v.drop i) := by omega
    apply exists_maximal hil
    exact lt_of_lt_of_le (pow_lt_pow_right₀ (by norm_num : (1:ℤ) < 3) lower)
      (CrossGrowth.three_le_mass _ _)
  choose! e he using windows
  let stops := fun i => ¬ ∃ w ∈ V, Rival a h v w i (e i)
  have stop : stops Q := by
    rintro ⟨w, hw, rival⟩
    exact rival.1 (hinj hv hw rival.2.1)
  have ex : ∃ i, stops i := ⟨Q, stop⟩
  have bound := Nat.find_min' ex stop
  refine ⟨Nat.find ex, e, bound, fun i hi => he i (hi.trans bound), ?_, Nat.find_spec ex⟩
  exact fun i hi => Classical.byContradiction (Nat.find_min ex hi)

#print axioms cnt_mono
#print axioms first_failure
end CollatzConjecture.CrossStop

/-!
# Separation of the initial and crossing windows

At excess ratio 1.355, the inequality 3 ≤ 2² already makes each safe
window shorter than M and than half the full prefix.
-/

namespace CollatzConjecture.WidePlaces

theorem width {q h : ℕ} (safe : (2:ℤ)^q ≤ 3^(h-2)) : q ≤ 2*h := by
  have hpow : (3:ℤ)^(h-2) ≤ 2^(2*(h-2)) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have le := (pow_le_pow_iff_right₀ (by norm_num : (1:ℤ) < 2)).mp (safe.trans hpow)
  omega

/-- Even if the end jumps strictly past M+p, its start is after the
initial window and after all artificial digits. -/
theorem places {M h p a J E q : ℕ} (large : 1 ≤ M) (hp : (0.6405:ℝ)*M < p)
    (ha : a ≤ p) (hh : ((M+h:ℕ):ℝ) ≤ 1.355*(M:ℝ))
    (hs : (2:ℤ)^q ≤ 3^(h-2)) (hj : (2:ℤ)^(E-J) ≤ 3^(h-2))
    (cross : M+p < E) : q < J ∧ a < J := by
  have hm : (1:ℝ) ≤ M := by exact_mod_cast large
  rw [Nat.cast_add] at hh
  have lessM : 2*h < M := by
    exact_mod_cast (show 2*(h:ℝ) < M by linarith only [hh, hm])
  have lessP : 4*h < M+p := by
    exact_mod_cast (show 4*(h:ℝ) < M+p by linarith only [hh, hm, hp])
  have start := width hs
  have last := width hj
  omega

/-- A long prefix forces a positive linear surplus of odd steps. -/
theorem surplus {M h p : ℕ} (hp : (0.6405:ℝ)*M < p)
    (cap : (p:ℝ) ≤ CrossLog.beta*((M+h:ℕ):ℝ)) : (0.09:ℝ)*M < h := by
  have hu : CrossLog.beta ≤ 0.584963 := by
    change CrossNumerics.lam - 1 ≤ 0.584963
    linarith only [CrossNumerics.lam_bounds.2]
  have htop := cap.trans (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _))
  rw [Nat.cast_add] at htop
  linarith only [hp, htop, Nat.cast_nonneg (α := ℝ) M]

theorem gap {M h p : ℕ} (large : 100 ≤ M) (hp : (0.6405:ℝ)*M < p)
    (cap : (p:ℝ) ≤ CrossLog.beta*((M+h:ℕ):ℝ)) : 2 ≤ h := by
  have hm : (100:ℝ) ≤ M := by exact_mod_cast large
  exact_mod_cast (show (2:ℝ) ≤ h by linarith only [hm, surplus hp cap])

#print axioms places
#print axioms surplus
#print axioms gap

end CollatzConjecture.WidePlaces

/-!
# Group the augmented words by their initial end

Each lift supplies one padded record. The common natural parameters are
the padded length, the number of artificial digits, the two odd counts,
and the number of doubles through the M-th ordinary odd letter.
-/

namespace CollatzConjecture.WideGroup
open CrossWord CrossChange CrossInterval CrossEnds CrossSelect CrossLog FitsBinarySuffix
open Finset

structure Group (C ε : ℝ) (V : Finset (List Bool)) (H N a M h p : ℕ) (u : List Bool → ℤ) : Prop where
  large : 100 ≤ M
  high : C ≤ 1.355
  gap : 2 ≤ h
  budget : ((M+h:ℕ):ℝ) ≤ C*(M:ℝ)
  scale : (2:ℤ)^N ≤ 3^(M+h)
  pad : (3:ℤ)^(M+h) < 2^(N+1)
  long : (0.6405:ℝ)*M < p
  digits : a ≤ p
  full : M+p ≤ N
  len : ∀ v ∈ V, v.length = N
  odds : ∀ v ∈ V, cnt a v = M+h
  cut : ∀ v ∈ V, cnt a (v.take (M+p)) = M
  small : ∀ v ∈ V, 0 < u v ∧ u v < (3:ℤ)^M
  legal : ∀ v ∈ V, (3:ℤ)^(M+h) ∣ 2^(H+v.length)*u v-(2^(v.length-a)+off a v)
  cap : ∀ v ∈ V, ∀ j ≤ (v.drop a).length, (3:ℝ)^((v.drop a).take j).count true ≤
    2^(beta + ε*(M:ℝ))*2^(a+j)
  inj : (V : Set (List Bool)).InjOn u

def Crossing (V : Finset (List Bool)) (a h Q q : ℕ) (v : List Bool) : Prop :=
  ∃ (J : ℕ) (e : ℕ → ℕ), J ≤ Q ∧ e 0 = q ∧ Q < e J ∧
    (∀ i ≤ J, Maximal a h v i (e i)) ∧
    (∀ i < J, ∃ w ∈ V, Rival a h v w i (e i))

def Fixed (V : Finset (List Bool)) (a h Q : ℕ) (v : List Bool) : Prop :=
  ∃ i e : ℕ, e ≤ Q ∧ Maximal a h v i e ∧ ¬ ∃ w ∈ V, Rival a h v w i e

variable {C ε : ℝ} {V U : Finset (List Bool)} {H N a M h p q : ℕ} {u : List Bool → ℤ}
    {v w : List Bool}

theorem Group.valid (g : Group C ε V H N a M h p u) (hv : v ∈ V) : Legal a H M h v :=
  ⟨u v,(g.small v hv).1,(g.small v hv).2,g.legal v hv⟩

theorem Group.width (g : Group C ε V H N a M h p u) (hv : v ∈ V) : (v.take a).length = a :=
  List.length_take_of_le (g.digits.trans ((Nat.le_add_left p M).trans
    (g.full.trans_eq (g.len v hv).symm)))

theorem Group.unique (g : Group C ε V H N a M h p u) :
    (V : Set (List Bool)).InjOn (fun v => v.take (M+p)) := by
  intro x hx y hy same
  apply g.inj hx hy
  exact CrossUnique.lift ((g.len x hx).trans (g.len y hy).symm)
    (g.full.trans_eq (g.len x hx).symm) (g.small x hx).1 (g.small x hx).2 (g.small y hy).1
    (g.small y hy).2 (g.legal x hx) (g.legal y hy) (g.cut x hx) same

theorem safe_length {i e : ℕ} (m : Maximal a h v i e) : (2:ℤ)^(e-i) ≤ 3^(h-2) := by
  have bound := (CrossGrowth.two_le_mass (a-i) (seg v i e)).trans m.2.2.1
  rw [seg,List.length_take,List.length_drop,min_eq_left (by have := m.2.1; omega)] at bound
  exact bound

theorem Group.split (g : Group C ε V H N a M h p u) (hv : v ∈ V) :
    Fixed V a h (M+p) v ∨ ∃ q < N, Crossing V a h (M+p) q v := by
  obtain ⟨J,e,j,ends,rivals,stop⟩ := CrossStop.first_failure
    (V := (V : Set (List Bool))) hv (g.full.trans_eq (g.len v hv).symm)
      (g.cut v hv) (g.odds v hv) g.gap g.unique
  rcases le_or_gt (e J) (M+p) with small|large
  · exact Or.inl ⟨J,e J,small,ends J le_rfl,stop⟩
  · exact Or.inr ⟨e 0,(ends 0 (by omega)).2.1.trans_eq (g.len v hv),J,e,j,rfl,large,ends,rivals⟩

theorem Group.initial (g : Group C ε V H N a M h p u)
    (c : Crossing V a h (M+p) q v) :
    (2:ℤ)^q ≤ 3^(h-2) ∧ q < v.length ∧ mass a (v.take q) ≤ 3^(h-2) ∧
    ∃ w ∈ V, Rival a h v w 0 q := by
  obtain ⟨J,e,_,rfl,beyond,ends,rivals⟩ := c
  have z := ends 0 (by omega)
  have safe := safe_length z
  rw [Nat.sub_zero] at safe
  have above := WidePlaces.places (by have := g.large; omega) g.long g.digits
    (g.budget.trans (mul_le_mul_of_nonneg_right g.high (Nat.cast_nonneg M))) safe
    (safe_length (ends J le_rfl)) beyond
  have nz : 0 < J := by omega
  have first := z.2.2.1
  simp only [Nat.sub_zero,seg,List.drop_zero] at first
  exact ⟨safe,z.2.1,first,rivals 0 nz⟩
end CollatzConjecture.WideGroup

/-!
# The crossing count from legal words alone

The same first failed replacement that separates the fixed case gives a
sequence of arithmetic windows in the crossing case. Summing over q costs
only the length of the augmented word.
-/

namespace CollatzConjecture.WideGroup
open CrossWord CrossChange CrossInterval CrossEnds CrossSelect WidePrefix
open Finset

variable {C ε P ρ : ℝ} {V U : Finset (List Bool)} {H N a M h p q x : ℕ}
    {u : List Bool → ℤ} {v w : List Bool}

theorem Group.chain (g : Group C ε V H N a M h p u) (hv : v ∈ V) (hw : w ∈ V)
    (c : Crossing V a h (M+p) q v) (diff : v ≠ w) (safe : mass a (w.take q) ≤ 3^(h-2))
    (xq : x ≤ q) (same : v.drop x = w.drop x) :
    Chain H M h a q x (off a (v.take x) - off a (w.take x)) := by
  have first := g.initial c
  obtain ⟨J,e,j,eq,beyond,maxi,rivals⟩ := c
  have pos := WidePlaces.places (by have := g.large; omega) g.long g.digits
    (g.budget.trans (mul_le_mul_of_nonneg_right g.high (Nat.cast_nonneg M)))
    first.1 (safe_length (maxi J le_rfl)) beyond
  have tail := congrArg (List.drop (q-x)) same
  rw [List.drop_drop,List.drop_drop,Nat.add_sub_of_le xq] at tail
  have init : Rival a h v w 0 q :=
    ⟨diff,by simp,tail,by simpa only [Nat.sub_zero,chunk,List.drop_zero] using safe⟩
  refine CrossTrace.chain (n := J-1) (g.valid hv) eq (by omega) (by omega) ?_
    (fun i hi => maxi i (by omega)) ?_ (g.valid hw)
    ((g.len v hv).trans (g.len w hw).symm) ((g.odds v hv).trans (g.odds w hw).symm)
    init xq same
  · intro i hi
    exact (CrossStop.cnt_mono a v (show i ≤ M+p by omega)).trans_eq (g.cut v hv)
  · intro i hi
    obtain ⟨b,hb,alt⟩ := rivals i (by omega)
    exact ⟨b,g.valid hb,(g.len v hv).trans (g.len b hb).symm,
      (g.odds v hv).trans (g.odds b hb).symm,alt⟩

theorem Group.price (g : Group C ε V H N a M h p u) (hv : v ∈ V) (xv : x ≤ v.length) :
    WidePrefix.price (v.take a) (v.drop a) x = off a (v.take x) := by
  have e := CrossTrim.take_price (v.take a) (v.drop a) (x:=x)
    (by rw [List.take_append_drop]; exact xv)
  rw [List.take_append_drop,g.width hv] at e
  exact e.symm

theorem Group.crossing (g : Group C ε V H N a M h p u) (pl : CrossPlan.Plan C ε P ρ)
    (sub : U ⊆ V) (all : ∀ v ∈ U, Crossing V a h (M+p) q v) :
    (U.card:ℝ) ≤ 75*(M:ℝ)*(3:ℝ)^(ρ*(M:ℝ)) := by
  rcases U.eq_empty_or_nonempty with rfl|hne
  · rw [card_empty,Nat.cast_zero]
    positivity
  obtain ⟨v,hv⟩ := hne
  have start := (g.initial (all v hv)).1
  refine WideClass.count (ι := List Bool) (a := a) (H := H) (V := V) (U := U) (u := u) (w := fun t : List Bool => t.drop a) (digits := fun t : List Bool => t.take a)
    (Safe := fun t => mass a (t.take q) ≤ 3^(h-2))
    pl g.large g.gap g.budget g.scale g.pad start sub (fun _ ht => g.width ht)
    ?_ (fun i hi => g.odds i hi) ?_ ?_ g.cap ?_ (fun i hi => (g.initial (all i hi)).2.2.1) ?_ ?_
  · intro t ht
    have := g.len t ht
    have := g.full
    have := g.digits
    rw [List.length_drop]
    omega
  · intro t ht
    rw [abs_of_pos (g.small t ht).1]
    exact (g.small t ht).2.le
  · intro t ht
    have l := g.legal t ht
    have f := CrossTrim.full (d := t.take a) (w := t.drop a)
    rw [List.take_append_drop,g.width ht] at f
    rw [f,g.len t ht] at l
    exact l
  · intro i _ j _ e
    simpa only [List.take_append_drop] using e
  · intro i hi
    obtain ⟨j,hj,ne,_,equal,other⟩ := (g.initial (all i hi)).2.2.2
    exact ⟨j,hj,ne,by simpa only [Nat.sub_zero,chunk,List.drop_zero] using other,
      by simpa only [List.take_append_drop] using equal⟩
  · intro x _ short i hi j hj diff safe same
    have si := sub hi
    have xi := short.trans (g.initial (all i hi)).2.1.le
    have xj := xi.trans_eq ((g.len i si).trans (g.len j hj).symm)
    rw [g.price si xi,g.price hj xj]
    rw [List.take_append_drop,List.take_append_drop] at same
    exact g.chain si hj (all i hi) diff safe short same

#print axioms Group.crossing
end CollatzConjecture.WideGroup

namespace CollatzConjecture.WideGroup
open Finset
variable {C ε P ρ : ℝ} {V U : Finset (List Bool)} {H N a M h p : ℕ}
    {u : List Bool → ℤ}

theorem Group.nonfixed (g : Group C ε V H N a M h p u) (pl : CrossPlan.Plan C ε P ρ)
    (sub : U ⊆ V) (free : ∀ v ∈ U, ¬ Fixed V a h (M+p) v) :
    (U.card:ℝ) ≤ N * (75*(M:ℝ)*(3:ℝ)^(ρ*(M:ℝ))) := by
  classical
  let classes := fun q => U.filter (Crossing V a h (M+p) q)
  have cover : U ⊆ (range N).biUnion classes := by
    intro v hv
    obtain ⟨q,hq,hit⟩ := (g.split (sub hv)).resolve_left (free v hv)
    exact mem_biUnion.mpr ⟨q,mem_range.mpr hq,mem_filter.mpr ⟨hv,hit⟩⟩
  have total := (card_le_card cover).trans card_biUnion_le
  calc
    _ ≤ ∑ q ∈ range N, ((classes q).card:ℝ) := by exact_mod_cast total
    _ ≤ ∑ _q ∈ range N, 75*(M:ℝ)*(3:ℝ)^(ρ*(M:ℝ)) := by
      apply sum_le_sum
      intro q _
      exact g.crossing (q := q) pl (fun _ hv => sub (mem_filter.mp hv).1)
        (fun _ hv => (mem_filter.mp hv).2)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

#print axioms Group.nonfixed
end CollatzConjecture.WideGroup

/-!
# A cut for each maximal safe window

The final bit contributes at most one power of three, even when it
is still in the artificial part of the word. The first extension above the mass threshold
provides the strict lower bound for applying the cut estimate.
-/

namespace CollatzConjecture.WideCut
open CrossWord CrossEnds CrossGrowth

private theorem last_bit (a : ℕ) (w : List Bool) (b : Bool) :
    mass a (w ++ [b]) ≤ 2*mass a w + 3^(cnt a (w ++ [b])) := by
  have one (k : ℕ) : off k [b] = if b then 1 else 0 := by
    cases k <;> cases b <;> simp [off_succ, FitsWindowDeterminant.offset]
  have step : (3:ℤ)^(cnt a w) ≤ 3^(cnt a (w ++ [b])) :=
    pow_le_pow_right₀ (by norm_num) (by rw [cnt_append]; omega)
  have pos : (0:ℤ) ≤ 3^(cnt a w) := by positivity
  unfold mass
  rw [List.length_append, off_append, one]
  cases b <;> simp only [List.length_singleton, pow_succ,
    Bool.false_eq_true, ite_false, ite_true, mul_one, mul_zero] <;> omega

theorem mass_sum (a : ℕ) (w : List Bool) :
    mass a w ≤ ∑ k ∈ Finset.range (w.length+1),
      (3:ℤ)^(cnt a (w.take k)) * 2^(w.length-k) := by
  induction w using List.reverseRecOn with
  | nil => simp [mass]
  | append_singleton w b ih =>
    refine (last_bit a w b).trans ?_
    rw [Finset.sum_range_succ, List.take_length, Nat.sub_self, pow_zero, mul_one]
    apply add_le_add_left
    refine (mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℤ) ≤ 2)).trans ?_
    rw [Finset.mul_sum, List.length_append, List.length_singleton]
    apply Finset.sum_le_sum
    intro k hk
    have h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [List.take_append_of_le_length h, show w.length+1-k = w.length-k+1 by omega, pow_succ]
    exact le_of_eq (by ring)

private theorem mass_lower {a h i e : ℕ} {v : List Bool}
    (gap : 3 ≤ h) (maxi : Maximal a h v i e) :
    (3:ℤ)^(h-3) < mass (a-i) (seg v i e) := by
  obtain ⟨hi,he,_,bad⟩ := maxi
  have hk : e-i < (v.drop i).length := by rw [List.length_drop]; omega
  rw [seg,show e+1-i = e-i+1 by omega,List.take_succ_eq_append_getElem hk,
    show h-2 = h-3+1 by omega,pow_succ] at bad
  have up := bad.trans_le (mass_append _ _ _).2
  unfold seg
  omega

theorem select {a h i e M : ℕ} {v : List Bool} (gap : 3 ≤ h)
    (maxi : Maximal a h v i e) (size : v.length ≤ 3*M) :
    ∃ k ≤ e-i, (h:ℝ)-CrossFixed.loss M ≤
      (cnt (a-i) ((seg v i e).take k) : ℝ) + CrossLog.alpha * ((e-i-k:ℕ):ℝ) := by
  have he := maxi.2.1
  have len : (seg v i e).length = e-i := by
    rw [seg,List.length_take,List.length_drop,min_eq_left (by omega)]
  have large := (mass_lower gap maxi).trans_le (mass_sum _ _)
  rw [len] at large
  apply CrossFixed.cut_for_group (u := fun k => cnt (a-i) ((seg v i e).take k))
  · exact_mod_cast (show e-i ≤ 3*M by omega)
  · rw [← Nat.cast_ofNat (R:=ℝ) (n:=3), ← Nat.cast_sub gap, Real.rpow_natCast]
    exact_mod_cast large

#print axioms select
end CollatzConjecture.WideCut

/-!
# The exterior of a fixed window inside the prefix

Deleting [i,e) also removes any artificial digits that lie in that
interval. The two projections keep either the deleted segment or the
tail after Q along with the exterior.
-/

namespace CollatzConjecture.WideOuter
open CrossWord CrossEnds CrossInterval

def outer (Q i e : ℕ) (v : List Bool) := v.take i ++ (v.take Q).drop e

variable {a h Q i e : ℕ} {v w : List Bool}

theorem outer_length (ie : i ≤ e) (eQ : e ≤ Q) (Qv : Q ≤ v.length) :
    (outer Q i e v).length = Q-(e-i) := by
  rw [outer, List.length_append, List.length_drop, List.length_take_of_le Qv,
    List.length_take_of_le (ie.trans (eQ.trans Qv))]
  omega

theorem digits_le (ie : i ≤ e) (eQ : e ≤ Q) (aQ : a ≤ Q) :
    a - min (a-i) (e-i) ≤ Q-(e-i) := by omega

theorem assemble_prefix (v : List Bool) (ie : i ≤ e) (eQ : e ≤ Q) :
    v.take i ++ seg v i e ++ (v.take Q).drop e = v.take Q := by
  have he := List.take_append_drop e (v.take Q)
  rw [List.take_take, min_eq_left eQ] at he
  rw [seg, ← List.take_add, Nat.add_sub_of_le ie, he]

/-- The retained artificial prefix has length a minus the number of
artificial digits in the removed segment. -/
theorem outer_cnt (ie : i ≤ e) (eQ : e ≤ Q) (Qv : Q ≤ v.length) (_aQ : a ≤ Q) :
    cnt (a-min (a-i) (e-i)) (outer Q i e v) + cnt (a-i) (seg v i e) =
      cnt a (v.take Q) := by
  have pre := List.length_take_of_le (ie.trans (eQ.trans Qv))
  have left : cnt (a-min (a-i) (e-i)) (v.take i) = cnt a (v.take i) := by
    by_cases ai : a ≤ i
    · rw [Nat.sub_eq_zero_of_le ai, min_eq_left (Nat.zero_le _), Nat.sub_zero]
    · unfold cnt
      rw [List.drop_eq_nil_of_le (by omega : (v.take i).length ≤ a-min (a-i) (e-i)),
        List.drop_eq_nil_of_le (by omega : (v.take i).length ≤ a)]
  have len : (seg v i e).length = e-i := chunk_length (eQ.trans Qv)
  have eq := congrArg (cnt a) (assemble_prefix v ie eQ)
  rw [cnt_append, cnt_append, List.length_append, pre, len, Nat.add_sub_of_le ie] at eq
  rw [outer, cnt_append, pre, left, show a-min (a-i) (e-i)-i = a-e by omega, ← eq]
  omega

theorem outer_parts (ie : i ≤ e) (eQ : e ≤ Q) (Qv : Q ≤ v.length) (Qw : Q ≤ w.length)
    (same : outer Q i e v = outer Q i e w) :
    v.take i = w.take i ∧ (v.take Q).drop e = (w.take Q).drop e := by
  apply List.append_inj same
  rw [List.length_take_of_le (ie.trans (eQ.trans Qv)),
    List.length_take_of_le (ie.trans (eQ.trans Qw))]

/-- The exterior and the marked segment reconstruct the full prefix. -/
theorem prefix_eq (ie : i ≤ e) (eQ : e ≤ Q) (Qv : Q ≤ v.length) (Qw : Q ≤ w.length)
    (same : outer Q i e v = outer Q i e w) (block : seg v i e = seg w i e) :
    v.take Q = w.take Q := by
  obtain ⟨left,right⟩ := outer_parts ie eQ Qv Qw same
  have eq := assemble_prefix v ie eQ
  rw [left, block, right, assemble_prefix w ie eQ] at eq
  exact eq.symm

/-- The exterior and the final tail identify a record at a failed change.
Safety of the second word is required on the entire interval. -/
theorem fixed_eq {V : Set (List Bool)} (_hv : v ∈ V) (hw : w ∈ V)
    (mv : Maximal a h v i e) (mw : Maximal a h w i e)
    (stop : ¬ ∃ z ∈ V, Rival a h v z i e)
    (eQ : e ≤ Q) (Qv : Q ≤ v.length) (Qw : Q ≤ w.length)
    (same : outer Q i e v = outer Q i e w) (tail : v.drop Q = w.drop Q) :
    v = w := by
  obtain ⟨left,right⟩ := outer_parts mv.1 eQ Qv Qw same
  have rest (u : List Bool) (qu : Q ≤ u.length) :
      u.drop e = (u.take Q).drop e ++ u.drop Q := by
    have eq := congrArg (List.drop e) (List.take_append_drop Q u)
    rw [List.drop_append_of_le_length (by rw [List.length_take_of_le qu]; exact eQ)] at eq
    exact eq.symm
  by_contra ne
  refine stop ⟨w,hw,ne,left,?_,mw.2.2.1⟩
  rw [rest v Qv, rest w Qw, right, tail]

#print axioms outer_length
#print axioms outer_cnt
#print axioms prefix_eq
#print axioms fixed_eq

end CollatzConjecture.WideOuter

/-!
# Binary words with arbitrary initial digits and fixed ordinary counts

Each initial digit has weight 1/2. The ordinary weights need only sum
to at most one, so the same bound applies to both marked blocks.
-/

namespace CollatzConjecture.WideStrings
open CrossWord CrossLog Finset Real

theorem normal {z : ℝ} (lo : 0 < z) (hi : z < 1) :
    (3:ℝ)^(-c z) + (3:ℝ)^(-c (1-z)) ≤ 1 := by
  have h {p : ℝ} (hp : 0 < p) : (3:ℝ)^(-c p) = p := by
    rw [show -c p = logb 3 p by rw [c, logb, neg_div, neg_neg]]
    exact rpow_logb (by norm_num) (by norm_num) hp
  rw [h lo, h (sub_pos.mpr hi)]
  exact le_of_eq (add_sub_cancel _ _)

private def strings : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n+1 => (strings n).image (true :: ·) ∪ (strings n).image (false :: ·)

private theorem mem_strings {n : ℕ} {w : List Bool} (h : w.length = n) :
    w ∈ strings n := by
  subst n
  induction w with
  | nil => simp [strings]
  | cons b w ih =>
    cases b
    · exact mem_union_right _ (mem_image_of_mem _ ih)
    · exact mem_union_left _ (mem_image_of_mem _ ih)

private noncomputable def weight (s t : ℝ) (a : ℕ) (w : List Bool) : ℝ :=
  (3:ℝ)^(-(alpha*a + s*(cnt a w:ℝ) + t*((w.length:ℝ)-a-cnt a w)))

private theorem total {s t : ℝ} {a n : ℕ} (ha : a ≤ n)
    (mass : (3:ℝ)^(-s) + (3:ℝ)^(-t) ≤ 1) :
    ∑ w ∈ strings n, weight s t a w ≤ 1 := by
  induction n generalizing a with
  | zero =>
    have : a = 0 := by omega
    simp [this, strings, weight]
  | succ n ih =>
    have sep : Disjoint ((strings n).image (true :: ·)) ((strings n).image (false :: ·)) := by
      rw [Finset.disjoint_left]
      simp
    have inj (b : Bool) : Set.InjOn (b :: ·) (↑(strings n) : Set (List Bool)) := by
      intro u _ v _ h
      simpa using h
    rw [strings, sum_union sep, sum_image (inj true), sum_image (inj false)]
    cases a with
    | zero =>
      have odd (w : List Bool) : weight s t 0 (true :: w) = (3:ℝ)^(-s) * weight s t 0 w := by
        rw [weight, weight, ← rpow_add (by norm_num)]
        congr 1
        simp
        ring
      have dbl (w : List Bool) : weight s t 0 (false :: w) = (3:ℝ)^(-t) * weight s t 0 w := by
        rw [weight, weight, ← rpow_add (by norm_num)]
        congr 1
        simp
        ring
      simp only [odd, dbl, ← Finset.mul_sum, ← add_mul]
      refine (mul_le_of_le_one_left ?_ mass).trans (ih (Nat.zero_le _))
      apply sum_nonneg
      intros
      unfold weight
      positivity
    | succ a =>
      have bit (b : Bool) (w : List Bool) :
          weight s t (a+1) (b :: w) = (3:ℝ)^(-alpha) * weight s t a w := by
        rw [weight, weight, ← rpow_add (by norm_num)]
        congr 1
        rw [cnt_succ, List.length_cons]
        push_cast
        ring
      have two : (3:ℝ)^alpha = 2 := rpow_logb (by norm_num) (by norm_num) (by norm_num)
      simp only [bit, ← Finset.mul_sum, rpow_neg (by norm_num : (0:ℝ) ≤ 3) alpha, two]
      linarith only [ih (Nat.le_of_succ_le_succ ha)]

/-- Count without distinguishing the bit patterns of the first a digits. -/
theorem count {F : Finset (List Bool)} {a n i : ℕ} {s t : ℝ} (ha : a ≤ n)
    (mass : (3:ℝ)^(-s) + (3:ℝ)^(-t) ≤ 1)
    (len : ∀ w ∈ F, w.length = n) (odds : ∀ w ∈ F, cnt a w = i) :
    (F.card:ℝ) ≤ (3:ℝ)^(alpha*(a:ℝ) + s*(i:ℝ) + t*((n:ℝ)-a-i)) := by
  have sub : F ⊆ strings n := fun w hw => mem_strings (len w hw)
  have bound : ∑ w ∈ F, weight s t a w ≤ 1 := by
    refine (sum_le_sum_of_subset_of_nonneg sub ?_).trans (total ha mass)
    intros
    unfold weight
    positivity
  have eq : ∑ w ∈ F, weight s t a w =
      ∑ _w ∈ F, (3:ℝ)^(-(alpha*(a:ℝ) + s*(i:ℝ) + t*((n:ℝ)-a-i))) := by
    refine sum_congr rfl fun w hw => ?_
    rw [weight, len w hw, odds w hw]
  rw [eq, sum_const, nsmul_eq_mul, rpow_neg (by norm_num : (0:ℝ) ≤ 3),
      ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul] at bound
  exact bound

#print axioms normal
#print axioms count
end CollatzConjecture.WideStrings

namespace CollatzConjecture.WideSlice
open CrossWord CrossEnds CrossInterval CrossFixed CrossLog WideOuter
open Finset

def left (i e k : ℕ) (w : List Bool) := (seg w i e).take k
def right (i e k : ℕ) (w : List Bool) := (seg w i e).drop k
def digL (a i k : ℕ) := min (a-i) k
def digR (a i e k : ℕ) := min (a-i-k) (e-i-k)
def digO (a i e : ℕ) := a-min (a-i) (e-i)

structure Slice (V : Finset (List Bool)) (a h M p i e k r t : ℕ) (w : List Bool) : Prop where
  le : i ≤ e
  bound : e ≤ M+p
  split : k ≤ e-i
  maxi : Maximal a h w i e
  fixed : ¬ ∃ v ∈ V, Rival a h w v i e
  one : cnt (digL a i k) (left i e k w) = r
  two : cnt (digR a i e k) (right i e k w) = t
  save : (h:ℝ)-loss M ≤ (r:ℝ) + alpha * ((e-i-k:ℕ):ℝ)

end CollatzConjecture.WideSlice

/-!
# Costs of the marked segment and the ordinary suffix

Both parts of a marked segment can begin with artificial digits. The
suffix after the prefix through the M-th ordinary odd has none.
-/

namespace CollatzConjecture.WideSlice
open CrossWord CrossEnds CrossInterval CrossFixed CrossLog Finset

variable {C ε : ℝ} {V U : Finset (List Bool)}
  {H N a M h p i e k r t : ℕ} {u : List Bool → ℤ}

theorem marked_cost (g : WideGroup.Group C ε V H N a M h p u)
    (sub : U ⊆ V) (all : ∀ w ∈ U, Slice V a h M p i e k r t w) :
    ((U.image (left i e k)).card:ℝ) * ((U.image (right i e k)).card:ℝ) ≤
      (3:ℝ)^(marked r ((k:ℝ) - digL a i k - r) (digL a i k)
        t (((e-i-k:ℕ):ℝ) - digR a i e k - t) (digR a i e k)) := by
  have len (w : List Bool) (hw : w ∈ U) : (seg w i e).length = e-i :=
    chunk_length ((all w hw).bound.trans (g.full.trans_eq (g.len w (sub hw)).symm))
  have l := WideStrings.count (F := U.image (left i e k)) (i := r)
    (show digL a i k ≤ k from Nat.min_le_right _ _) marked_prices.1
    (by
      intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      rw [left, List.length_take, len w hw, min_eq_left (all w hw).split])
    (by
      intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact (all w hw).one)
  have d := WideStrings.count (F := U.image (right i e k)) (i := t)
    (show digR a i e k ≤ e-i-k from Nat.min_le_right _ _) marked_prices.2
    (by
      intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      rw [right, List.length_drop, len w hw])
    (by
      intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact (all w hw).two)
  refine (mul_le_mul l d (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add (by norm_num), marked]
  congr 1
  ring

theorem tail_cost (g : WideGroup.Group C ε V H N a M h p u) (sub : U ⊆ V) :
    ((U.image (fun w => w.drop (M+p))).card:ℝ) ≤
      (3:ℝ)^(B Z h ((N:ℝ)-M-p-h)) := by
  have est := WideStrings.count (F := U.image (fun w => w.drop (M+p))) (i := h)
    (Nat.zero_le (N-(M+p))) (WideStrings.normal (by norm_num [Z,A] : 0 < Z)
      (by norm_num [Z,A]))
    (by
      intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      rw [List.length_drop, g.len w (sub hw)])
    (by
      intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      have hq : M+p ≤ w.length := g.full.trans_eq (g.len w (sub hw)).symm
      have ha : a ≤ M+p := g.digits.trans (Nat.le_add_left _ _)
      have eq := cnt_append a (w.take (M+p)) (w.drop (M+p))
      rw [List.take_append_drop, g.odds w (sub hw), g.cut w (sub hw),
        List.length_take_of_le hq, Nat.sub_eq_zero_of_le ha] at eq
      exact (Nat.add_left_cancel eq).symm)
  rw [Nat.cast_sub g.full, Nat.cast_add, Nat.cast_zero, mul_zero, zero_add, sub_zero,
    ← sub_sub] at est
  exact est

#print axioms marked_cost
#print axioms tail_cost
end CollatzConjecture.WideSlice

/-!
# Projections of a fixed slice

Counting the exterior charges only the artificial digits retained there.
Both projections share this factor. One then keeps the marked pieces and
the other keeps the ordinary suffix after the prefix.
-/

namespace CollatzConjecture.WideSlice
open CrossWord CrossEnds CrossInterval CrossFixed CrossLog WideOuter Finset

variable {C ε : ℝ} {V U : Finset (List Bool)} {H N a M h p i e k r t : ℕ}
    {u : List Bool → ℤ}

private theorem clipped {w : List Bool} {n : ℕ} (a : ℕ) (len : w.length = n) :
    cnt a w = cnt (min a n) w := by
  rcases le_total a n with small | big
  · rw [min_eq_left small]
  · rw [min_eq_right big, ← len, cnt, cnt, List.drop_eq_nil_of_le (len.le.trans big),
      List.drop_length]

private theorem segment_count {w : List Bool} (s : Slice V a h M p i e k r t w) :
    cnt (a-i) (seg w i e) = r+t := by
  have len : (seg w i e).length = e-i := chunk_length s.maxi.2.1.le
  have l : (left i e k w).length = k := by
    rw [left,List.length_take,len,min_eq_left s.split]
  have d : (right i e k w).length = e-i-k := by rw [right,List.length_drop,len]
  have part : left i e k w ++ right i e k w = seg w i e := List.take_append_drop _ _
  rw [← part,cnt_append,l,clipped (a-i) l,clipped (a-i-k) d]
  exact congrArg₂ Nat.add s.one s.two

theorem exterior (g : WideGroup.Group C ε V H N a M h p u)
    (sub : U ⊆ V) (all : ∀ w ∈ U, Slice V a h M p i e k r t w) :
    ((U.image (outer (M+p) i e)).card:ℝ) ≤
      (3:ℝ)^(outside M p a r ((k:ℝ) - digL a i k - r) (digL a i k) t
        (((e-i-k:ℕ):ℝ) - digR a i e k - t) (digR a i e k)) := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨v,hv⟩
  · rw [image_empty,card_empty,Nat.cast_zero]
    positivity
  have s := all v hv
  have aq : a ≤ M+p := g.digits.trans (Nat.le_add_left p M)
  have odds (w : List Bool) (hw : w ∈ U) :
      cnt (digO a i e) (outer (M+p) i e w) + (r+t) = M := by
    have eq := outer_cnt s.le s.bound (g.full.trans_eq (g.len w (sub hw)).symm) aq
    rw [segment_count (all w hw), g.cut w (sub hw)] at eq
    exact eq
  have rt : r+t ≤ M := by have := odds v hv; omega
  have size : digO a i e ≤ M+p-(e-i) := digits_le s.le s.bound aq
  have bound := WideStrings.count (F := U.image (outer (M+p) i e)) (i := M-(r+t))
    size (WideStrings.normal (z := A) (by norm_num [A]) (by norm_num [A]))
    (by
      intro b hb
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
      exact outer_length s.le s.bound (g.full.trans_eq (g.len w (sub hw)).symm))
    (by
      intro b hb
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
      have := odds w hw
      omega)
  have dig : digL a i k + digR a i e k = min (a-i) (e-i) := by
    have := s.split
    unfold digL digR
    omega
  have retained : (digO a i e : ℝ) = (a:ℝ) - digL a i k - digR a i e k := by
    rw [digO,Nat.cast_sub (by omega : min (a-i) (e-i) ≤ a), ← dig, Nat.cast_add]
    ring
  have win : e-i ≤ M+p := (Nat.sub_le e i).trans s.bound
  rw [retained,Nat.cast_sub rt,Nat.cast_add,Nat.cast_sub win,Nat.cast_add] at bound
  refine bound.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  rw [outside,B,Nat.cast_sub s.split]
  exact le_of_eq (by ring)

/-- Equality of both marked pieces and the exterior gives equal prefixes. -/
theorem first_inj (g : WideGroup.Group C ε V H N a M h p u)
    (sub : U ⊆ V) (all : ∀ w ∈ U, Slice V a h M p i e k r t w) :
    (U : Set (List Bool)).InjOn (fun w => (outer (M+p) i e w, left i e k w, right i e k w)) := by
  intro v hv w hw eq
  obtain ⟨same,parts⟩ := Prod.mk.inj eq
  obtain ⟨l,d⟩ := Prod.mk.inj parts
  have s := all v hv
  apply g.unique (sub hv) (sub hw)
  apply prefix_eq s.le s.bound (g.full.trans_eq (g.len v (sub hv)).symm)
    (g.full.trans_eq (g.len w (sub hw)).symm) same
  have join := congrArg₂ (fun a b : List Bool => a ++ b) l d
  simpa only [left,right,List.take_append_drop] using join

/-- Within a fixed slice an equal exterior and suffix exclude distinct rivals. -/
theorem second_inj (g : WideGroup.Group C ε V H N a M h p u)
    (sub : U ⊆ V) (all : ∀ w ∈ U, Slice V a h M p i e k r t w) :
    (U : Set (List Bool)).InjOn (fun w => (outer (M+p) i e w, w.drop (M+p))) := by
  intro v hv w hw eq
  obtain ⟨same,tail⟩ := Prod.mk.inj eq
  have s := all v hv
  exact fixed_eq (V := (V : Set (List Bool))) (sub hv) (sub hw) s.maxi
    (all w hw).maxi s.fixed s.bound (g.full.trans_eq (g.len v (sub hv)).symm)
    (g.full.trans_eq (g.len w (sub hw)).symm) same tail

#print axioms exterior
#print axioms first_inj
#print axioms second_inj

end CollatzConjecture.WideSlice

/-!
# Covering the fixed records by bounded slices

The suffix contains exactly h ordinary odd steps, so the prefix doubles
fit inside the whole budget. The resulting lower bound on h permits a
cut in every maximal window of a fixed record.
-/

namespace CollatzConjecture.WideSlice
open CrossWord CrossEnds CrossLog

variable {C ε : ℝ} {V : Finset (List Bool)} {H N a M h p : ℕ}
  {u : List Bool → ℤ} {v : List Bool}

private theorem odds_le (a : ℕ) (w : List Bool) : cnt a w ≤ w.length := by
  unfold cnt
  exact List.count_le_length.trans (by rw [List.length_drop]; omega)

theorem suffix_fit (g : WideGroup.Group C ε V H N a M h p u) (hv : v ∈ V) :
    M+p+h ≤ N := by
  have whole := cnt_append a (v.take (M+p)) (v.drop (M+p))
  rw [List.take_append_drop, g.odds v hv, g.cut v hv] at whole
  have suffix := odds_le (a-(v.take (M+p)).length) (v.drop (M+p))
  rw [List.length_drop,g.len v hv] at suffix
  have len := g.full
  omega

theorem budget (g : WideGroup.Group C ε V H N a M h p u) (hv : v ∈ V) :
    N ≤ 3*M ∧ (p:ℝ) + ((N:ℝ)-M-p-h) ≤ beta*((M:ℝ)+h) ∧
      (h:ℝ) ≤ 0.355*(M:ℝ) ∧ 3 ≤ h := by
  have fit := suffix_fit g hv
  have inside : M+h ≤ N := by omega
  have total : ((N-(M+h):ℕ):ℝ) ≤ beta*((M+h:ℕ):ℝ) := by
    have x := CrossScale.doubles (M := M+h) (C := 1) g.scale inside (by rw [one_mul])
    rw [mul_one] at x
    exact x
  have pre : (p:ℝ) ≤ beta*((M+h:ℕ):ℝ) :=
    (Nat.cast_le.mpr (show p ≤ N-(M+h) by omega)).trans total
  have lower := WidePlaces.surplus g.long pre
  have large : (100:ℝ) ≤ M := by exact_mod_cast g.large
  have cap := g.budget.trans (mul_le_mul_of_nonneg_right g.high (Nat.cast_nonneg M))
  have rate : beta ≤ 1 := by
    change CrossNumerics.lam - 1 ≤ 1
    linarith only [CrossNumerics.lam_bounds.2]
  have high := total.trans (mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg _))
  rw [Nat.cast_sub inside, Nat.cast_add] at high total
  rw [Nat.cast_add] at cap
  refine ⟨?_,by linarith only [total],by linarith only [cap],?_⟩
  · exact_mod_cast (show (N:ℝ) ≤ 3*(M:ℝ) by linarith only [high,cap,large])
  · exact_mod_cast (show (3:ℝ) ≤ h by linarith only [lower,large])

private theorem left_count (a i e k : ℕ) (v : List Bool) :
    cnt (digL a i k) (left i e k v) = cnt (a-i) ((seg v i e).take k) := by
  unfold left digL cnt
  rcases le_total (a-i) k with hi|hi
  · rw [min_eq_left hi]
  · have len : ((seg v i e).take k).length ≤ k := by rw [List.length_take]; omega
    rw [min_eq_right hi, List.drop_eq_nil_of_le len, List.drop_eq_nil_of_le (len.trans hi)]

theorem cover (g : WideGroup.Group C ε V H N a M h p u) (hv : v ∈ V)
    (fixed : WideGroup.Fixed V a h (M+p) v) :
    ∃ i ≤ 3*M, ∃ e ≤ 3*M, ∃ k ≤ 3*M, ∃ r ≤ 3*M, ∃ t ≤ 3*M,
      Slice V a h M p i e k r t v := by
  obtain ⟨i,e,eq,maxi,stop⟩ := fixed
  obtain ⟨width,_,_,gap⟩ := budget g hv
  have len := (g.len v hv).le.trans width
  obtain ⟨k,split,save⟩ := WideCut.select gap maxi len
  have ie := maxi.1
  have ev := maxi.2.1
  rw [← left_count] at save
  refine ⟨i,by omega,e,by omega,k,by omega,
    cnt (digL a i k) (left i e k v),?_,cnt (digR a i e k) (right i e k v),?_,
    ie,eq,split,maxi,stop,rfl,rfl,save⟩
  · refine (odds_le _ _).trans ?_
    rw [left,List.length_take]
    omega
  · refine (odds_le _ _).trans ?_
    rw [right,List.length_drop,seg,List.length_take]
    omega

#print axioms budget
#print axioms cover
end CollatzConjecture.WideSlice

/-!
# A fixed window has a small class

Applying the two injective projections to the same class leaves the
exterior unchanged. Its two costs are identical. Only the costs of
the second components need to be averaged.
-/
namespace CollatzConjecture.WideSlice
open Finset CrossFixed CrossLog WideOuter

private theorem pair {ι α β : Type*} [DecidableEq α] [DecidableEq β]
    {T : Finset ι} {f : ι → α} {g : ι → β}
    (inj : (T : Set ι).InjOn (fun i => (f i,g i))) :
    (T.card:ℝ) ≤ ((T.image f).card:ℝ)*((T.image g).card:ℝ) := by
  have sub : (T.image fun i => (f i,g i)) ⊆ T.image f ×ˢ T.image g := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨mem_image_of_mem f hi,mem_image_of_mem g hi⟩
  have b := card_le_card sub
  rw [card_image_of_injOn inj,card_product] at b
  exact_mod_cast b

variable {C ε : ℝ} {V U : Finset (List Bool)} {H N a M h p i e k r t : ℕ}
    {u : List Bool → ℤ}

theorem slice_count (g : WideGroup.Group C ε V H N a M h p u)
    (sub : U ⊆ V) (all : ∀ w ∈ U, Slice V a h M p i e k r t w) :
    (U.card:ℝ) ≤ 27*(3*(M:ℝ)+1)*(3:ℝ)^(0.999*(M:ℝ)) := by
  rcases U.eq_empty_or_nonempty with rfl|⟨w,hw⟩
  · rw [card_empty,Nat.cast_zero]; positivity
  have data := all w hw
  obtain ⟨_,cash,cap,_⟩ := budget g (sub hw)
  refine CrossFixed.fixed (u := r) (d := (k:ℝ)-digL a i k-r) (t := digL a i k)
    (v := t) (e := ((e-i-k:ℕ):ℝ)-digR a i e k-t) (f := digR a i e k) (a := a)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    cap cash ?_ ?_ ?_
  · convert data.save using 1
    ring
  · have first := pair (f := outer (M+p) i e)
      (g := fun w => (left i e k w,right i e k w)) (first_inj g sub all)
    have smaller : ((U.image fun w => (left i e k w,right i e k w)).card:ℝ) ≤
        ((U.image (left i e k)).card:ℝ) * ((U.image (right i e k)).card:ℝ) := by
      have hsub : (U.image fun w => (left i e k w,right i e k w)) ⊆
          U.image (left i e k) ×ˢ U.image (right i e k) := by
        intro z hz
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
        exact mem_product.mpr ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hx⟩
      have b := card_le_card hsub
      rw [card_product] at b
      exact_mod_cast b
    rw [Real.rpow_add (by norm_num : (0:ℝ) < 3)]
    exact first.trans (mul_le_mul (exterior g sub all)
      (smaller.trans (marked_cost g sub all)) (by positivity) (by positivity))
  · rw [Real.rpow_add (by norm_num : (0:ℝ) < 3)]
    have second := pair (f := outer (M+p) i e) (g := fun w => w.drop (M+p))
      (second_inj g sub all)
    exact second.trans (mul_le_mul (exterior g sub all) (tail_cost g sub)
      (by positivity) (by positivity))

#print axioms slice_count
end CollatzConjecture.WideSlice

/-!
# Combining all fixed slices and all initial ends
-/
namespace CollatzConjecture.WideTotal
open Finset WideGroup WideSlice

theorem cover {ι κ : Type*} {T : Finset ι} {K : Finset κ} {B : ℝ}
    (R : κ → ι → Prop) (hit : ∀ v ∈ T, ∃ k ∈ K, R k v)
    (count : ∀ k ∈ K, ∀ U ⊆ T, (∀ v ∈ U, R k v) → (U.card:ℝ) ≤ B) :
    (T.card:ℝ) ≤ K.card * B := by
  classical
  let part := fun k => T.filter (R k)
  have sub : T ⊆ K.biUnion part := by
    intro v hv
    obtain ⟨k,hk,r⟩ := hit v hv
    exact mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨hv,r⟩⟩
  have total := (card_le_card sub).trans card_biUnion_le
  calc
    _ ≤ ∑ k ∈ K, ((part k).card:ℝ) := by exact_mod_cast total
    _ ≤ ∑ _k ∈ K, B := sum_le_sum fun k hk =>
      count k hk (part k) (filter_subset _ _) (fun _ hv => (mem_filter.mp hv).2)
    _ = _ := by rw [sum_const,nsmul_eq_mul]

variable {C ε P ρ : ℝ} {V U : Finset (List Bool)} {H N a M h p : ℕ}
    {u : List Bool → ℤ}

theorem fixed (g : Group C ε V H N a M h p u) (pl : CrossPlan.Plan C ε P ρ)
    (sub : U ⊆ V) (all : ∀ v ∈ U, Fixed V a h (M+p) v) :
    (U.card:ℝ) ≤ 27*(3*(M:ℝ)+1)^6*(3:ℝ)^(ρ*(M:ℝ)) := by
  let I := range (3*M+1)
  let K := I ×ˢ I ×ˢ I ×ˢ I ×ˢ I
  let R := fun (z : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    Slice V a h M p z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
  have hit : ∀ v ∈ U, ∃ z ∈ K, R z v := by
    intro v hv
    obtain ⟨i,hi,e,he,k,hk,r,hr,t,ht,s⟩ := WideSlice.cover g (sub hv) (all v hv)
    refine ⟨(i,e,k,r,t),?_,s⟩
    simp only [K,I,mem_product,mem_range]
    omega
  have estimate : (U.card:ℝ) ≤ K.card*(27*(3*(M:ℝ)+1)*(3:ℝ)^(0.999*(M:ℝ))) := by
    apply cover R hit
    rintro ⟨i,e,k,r,t⟩ _ F hF hf
    exact slice_count g (hF.trans sub) (i:=i) (e:=e) (k:=k) (r:=r) (t:=t) hf
  refine estimate.trans ?_
  simp only [K,I,card_product,card_range]
  push_cast
  have inc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (mul_le_mul_of_nonneg_right pl.minimum (Nat.cast_nonneg M))
  calc
    _ = 27*(3*(M:ℝ)+1)^6*(3:ℝ)^(0.999*(M:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left inc (by positivity)

theorem long (g : Group C ε V H N a M h p u) (pl : CrossPlan.Plan C ε P ρ) :
    (V.card:ℝ) ≤ (27*(3*(M:ℝ)+1)^6 + 75*M*(3*M+1))*(3:ℝ)^(ρ*(M:ℝ)) := by
  classical
  rcases V.eq_empty_or_nonempty with rfl|⟨w,hw⟩
  · rw [card_empty,Nat.cast_zero]; positivity
  have lo := fixed g pl (filter_subset _ _) (U := V.filter (Fixed V a h (M+p)))
    (fun _ hv => (mem_filter.mp hv).2)
  have hi := g.nonfixed pl (filter_subset _ _) (U := V.filter fun w => ¬ Fixed V a h (M+p) w)
    (fun _ hv => (mem_filter.mp hv).2)
  have size : (N:ℝ) ≤ 3*(M:ℝ)+1 := by
    exact_mod_cast (show N ≤ 3*M+1 by have := (budget g hw).1; omega)
  have hi' := hi.trans (mul_le_mul_of_nonneg_right size (by positivity))
  have sum := add_le_add lo hi'
  rw [← Nat.cast_add,card_filter_add_card_filter_not] at sum
  exact sum.trans_eq (by ring)

#print axioms long
end CollatzConjecture.WideTotal
