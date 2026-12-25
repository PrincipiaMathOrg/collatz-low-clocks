import Collatz.Ledger.HLRatioMass

/-!
# Few low-cost dates after a large affine restart

The number of dates with cost bounded by a given constant in a
window after a large jump is bounded independently of its width.
A varying terminal estimate replaces any global summability assumption.
-/

namespace CollatzConjecture.HLRatio

open Function Erdos1135.Tao HLPhaseBudget
open scoped Classical

variable {a i j t q : ℕ} {b : ℤ} {n d X : Seq} {B : ℝ}

def Cheap (n : Seq) (i : ℕ) (B : ℝ) := ∀ k, cost n i k ≤ B

noncomputable def count (n : Seq) (B : ℝ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => count n B (i+1) t + if Cheap n i B then 1 else 0

noncomputable def quota (n X : Seq) (i : ℕ) : ℕ → ℝ
  | 0 => 1-pos (X i)
  | t+1 => 1/(3*K (n i)) + quota n X (i+1) t

noncomputable def factor (B : ℝ) := 1-1/(3*B)

theorem factor_pos (l : 1 ≤ B) : 0 < factor B := by
  have z : 0 < B := by linarith
  rw [factor,sub_pos,div_lt_iff₀ (by positivity)]
  linarith

theorem Chain.quota_le (h : Chain a b X) (r : Row a b n d) (c : Cheap n i B) (t : ℕ) :
    K (n i)*quota n X i t ≤ B := by
  induction t generalizing i B with
  | zero => exact h.covered r c
  | succ t ih =>
    have s := (r.point i).score r.escape
    have z : (0:ℝ) < 2^d i := by positivity
    have ncap : Cheap n (i+1) ((3*B-1)/2^d i) := by
      intro k
      apply (le_div_iff₀ z).mpr
      linarith only [c (k+1),r.cost_step i k]
    have v := (le_div_iff₀ z).mp (ih ncap)
    rw [r.step] at v
    field_simp at v
    rw [quota,mul_add,show K (n i)*(1/(3*K (n i)))=1/3 by field_simp]
    linarith only [v]

theorem Chain.decay (h : Chain a b X) (r : Row a b n d) (l : 1 ≤ B) (i t : ℕ) :
    1-pos (X (i+t)) ≤ (factor B)^count n B i t * quota n X i t := by
  induction t generalizing i with
  | zero => simp [quota,count]
  | succ t ih =>
    rw [show i+t.succ=i+1+t by omega,count,pow_add,mul_assoc]
    refine (ih (i+1)).trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (factor_pos l).le _))
    have u := (r.point i).score r.escape
    split
    next c =>
      rw [pow_one,factor]
      have b₀ : 0 < B := by linarith
      have f : (1/(3*B))*quota n X i (t+1) ≤ 1/(3*K (n i)) := by
        rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [h.quota_le r c (t+1)]
      rw [sub_mul,one_mul]
      rw [quota] at f ⊢
      linarith only [f]
    next =>
      rw [pow_zero,one_mul,quota]
      exact le_add_of_nonneg_left (by positivity)

#print axioms factor_pos
#print axioms Chain.quota_le
#print axioms Chain.decay

theorem row_growth (r : Row a b n d) (i : ℕ) :
    2*K (n (i+1)) ≤ 3*K (n i) := by
  have q : (2:ℝ) ≤ 2^d i := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (r.pos i)
  have v := mul_le_mul_of_nonneg_right q ((r.point (i+1)).score r.escape).le
  apply v.trans_eq
  rw [r.step]
  field_simp

theorem Chain.next_high (h : Chain a b X) (r : Row a b n d)
    (high : 2^(3*(t+1))*K (n i) ≤ K (X i)) :
    2^(3*t)*K (n (i+1)) ≤ K (X (i+1)) := by
  rw [mul_add,mul_one,pow_add] at high
  linarith only [high,h.growth i,mul_le_mul_of_nonneg_left
    (row_growth r i) (show (0:ℝ) ≤ 2^(3*t) by positivity)]

theorem Chain.cheap_count (h : Chain a b X) (r : Row a b n d)
    (high : 2^(3*t)*K (n i) ≤ K (X i)) (l : 1 ≤ B) :
    12 < 13*B*(factor B)^count n B i t := by
  induction t generalizing i with
  | zero =>
    rw [count,pow_zero]
    linarith
  | succ t ih =>
    by_cases c : Cheap n i B
    · have z := (r.point i).score r.escape
      have v := mul_le_mul_of_nonneg_left (h.decay r l i (t+1)) z.le
      have w := mul_le_mul_of_nonneg_left (h.quota_le r c (t+1))
        (pow_nonneg (factor_pos l).le (count n B i (t+1)))
      linarith only [h.retain r high le_rfl,v,w]
    simp only [count,c,↓reduceIte,Nat.add_zero]
    exact ih (h.next_high r high)

theorem Chain.landing (h : Chain a b X) (r : Row a b n d)
    (p : K (X (i+1))=3*2^q*K (X i)) :
    2^(q+1)*K (n (i+1)) ≤ K (X (i+1)) := by
  rw [p,pow_succ]
  have z : (0:ℝ) ≤ 2^q := by positivity
  linarith only [mul_le_mul_of_nonneg_left (row_growth r i) z,
    mul_le_mul_of_nonneg_left (r.least i _ (h.best i).point) z]

theorem Chain.width (h : Chain a b X) (r : Row a b n d)
    (p : K (X (i+1))=3*2^q*K (X i)) (v : 3*t ≤ q+1) (l : 1 ≤ B) :
    12 < 13*B*(factor B)^count n B (i+1) t :=
  h.cheap_count r ((mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) v)
    ((r.point (i+1)).score r.escape).le).trans (h.landing r p)) l

#print axioms row_growth
#print axioms Chain.next_high
#print axioms Chain.cheap_count
#print axioms Chain.landing
#print axioms Chain.width

theorem count_all (cap : ∀ j < t, Cheap n (i+j) B) : count n B i t = t := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    have v : Cheap n i B := cap 0 (by omega)
    have w : ∀ j < t, Cheap n (i+1+j) B := by
      intro j u
      rw [show i+1+j=i+(j+1) by omega]
      exact cap _ (by omega)
    simp only [count,v,↓reduceIte,ih w]

theorem Chain.width_bound (h : Chain a b X) (r : Row a b n d)
    (p : K (X (i+1))=3*2^q*K (X i)) (l : 1 ≤ B)
    (cut : 13*B*(factor B)^t ≤ 12) (cap : ∀ j < t, Cheap n (i+1+j) B) :
    q+1 < 3*t := by
  by_contra! bad
  have u := h.width r p bad l
  rw [count_all cap] at u
  exact u.not_ge cut

theorem Chain.seven (h : Chain a b X) (r : Row a b n d)
    (p : K (X (i+1))=3*2^q*K (X i)) (v : 3*t ≤ q+1) :
    count n 7 (i+1) t ≤ 41 := by
  have u := h.width r p v (by norm_num : (1:ℝ) ≤ 7)
  by_contra! bad
  have small : (factor 7)^count n 7 (i+1) t ≤ (factor 7)^42 :=
    pow_le_pow_of_le_one (factor_pos (by norm_num)).le (by norm_num [factor]) bad
  exact u.not_ge ((mul_le_mul_of_nonneg_left small (by norm_num : (0:ℝ) ≤ 13*7)).trans
    (by norm_num [factor]))

open Filter in
theorem Chain.menu (h : Chain a b X) (r : Row a b n d) (l : 1 ≤ B) :
    ∃ m : ℕ, ∀ i q t : ℕ, K (X (i+1))=3*2^q*K (X i) → 3*t ≤ q+1 →
      count n B (i+1) t < m := by
  have z : 0 < B := by linarith only [l]
  have g : factor B < 1 := sub_lt_self _ (by positivity)
  have u : Tendsto (fun k : ℕ => (13*B)*(factor B)^k) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (factor_pos l).le g).const_mul (13*B)
  obtain ⟨m,c⟩ := eventually_atTop.1 (u.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<12)))
  refine ⟨m,fun i q t p v => ?_⟩
  exact lt_of_not_ge fun f => (h.width r p v l).not_ge (le_of_lt (c _ f))

#print axioms count_all
#print axioms Chain.width_bound
#print axioms Chain.seven
#print axioms Chain.menu

end CollatzConjecture.HLRatio
