import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Sqrt

/-!
Standalone formalization of the simple-random-walk reflection identity and
heavy-tail lower bound from findings n-36fd20d01b (think-249c16446b68),
building on the (D,W) pair-walk reduction n-3c8aac2e73.

Plain significance: verification/formalization, not a new mechanism.  It
certifies that absorption of the k21 meeting cylinders has a heavy
polynomial tail (survival at least `2 / sqrt (n+2)` in embedded-walk steps),
ruling out exponential / geometric-Lyapunov tail bounds for that chain.
No callback is discharged: the catalogue link (embedded walk = D at move
times, absorption requires hitting level +5) is an explicit hypothesis,
and the polynomial upper tail (W anti-concentration at D returns) is open.

Path counting is abstract: `count n k` is the number of ±1 paths of length
`n` from 0 to `k`; `survEnd n j` counts those ending at `j` that never hit
level 5.  The reflection identity is
`surviveTotal n = window n = ∑_{k=-5}^{4} count n k`, i.e.
`P(τ_{+5} > n) = ∑_{k=-5}^{4} P(S_n = k)`.
The lower bound is proved in squared form
`(window n)^2 * (n+2) ≥ 4 * (2^n)^2` for `n ≥ 15` (five same-parity points
each comparable to the central count, plus the central-binomial bound
`a_m^2 ≥ 1/(4m)`), with `2 ≤ n < 15` as an explicit finite-check
hypothesis (verified exactly in verify.py), and then as
`2 / Real.sqrt (n+2) ≤ window n / 2^n`.
-/

namespace SRWReflection

/-- Number of ±1 paths of length `n` from `0` to `k`. -/
def count : Nat → Int → Nat
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k => count n (k - 1) + count n (k + 1)

theorem count_succ (n : Nat) (k : Int) :
    count (n + 1) k = count n (k - 1) + count n (k + 1) := rfl

/-- Number of ±1 paths of length `n` from `0` to `j` never hitting level 5. -/
def survEnd : Nat → Int → Nat
  | 0, j => if j = 0 then 1 else 0
  | n + 1, j => if j = 5 then 0 else survEnd n (j - 1) + survEnd n (j + 1)

theorem survEnd_succ (n : Nat) (j : Int) :
    survEnd (n + 1) j =
      if j = 5 then 0 else survEnd n (j - 1) + survEnd n (j + 1) := rfl

/-- The reflection window `∑_{k=-5}^{4} count n k`. -/
def window (n : Nat) : Nat :=
  count n (-5) + count n (-4) + count n (-3) + count n (-2) + count n (-1)
    + count n 0 + count n 1 + count n 2 + count n 3 + count n 4

/-- Finite sum `∑_{i=0}^{m-1} g (a + i)` over integers. -/
def sumI (g : Int → Int) (a : Int) : Nat → Int
  | 0 => 0
  | m + 1 => g a + sumI g (a + 1) m

theorem sumI_succ (g : Int → Int) (a : Int) (m : Nat) :
    sumI g a (m + 1) = g a + sumI g (a + 1) m := rfl

/-- Total surviving paths, summed over a window wide enough to contain the
support of `survEnd n`. -/
def surviveTotal (n : Nat) : Int :=
  sumI (fun j => (survEnd n j : Int)) (-((n : Int) + 15)) (n + 20)

/-! ### Basic count lemmas -/

theorem count_symm (n : Nat) (k : Int) : count n (-k) = count n k := by
  induction n generalizing k with
  | zero => simp [count]
  | succ n ih =>
      have a := ih (k + 1)
      have b := ih (k - 1)
      rw [show (-(k + 1) : Int) = -k - 1 by ring] at a
      rw [show (-(k - 1) : Int) = -k + 1 by ring] at b
      rw [count_succ, count_succ, a, b, Nat.add_comm]

theorem count_support (n : Nat) (k : Int) (h : (n : Int) < k ∨ k < -(n : Int)) :
    count n k = 0 := by
  induction n generalizing k with
  | zero =>
      simp only [Nat.cast_zero, neg_zero] at h
      simp [count, show k ≠ 0 by omega]
  | succ n ih =>
      rw [count_succ]
      have h1 : count n (k - 1) = 0 := by
        apply ih
        push_cast at h ⊢
        omega
      have h2 : count n (k + 1) = 0 := by
        apply ih
        push_cast at h ⊢
        omega
      rw [h1, h2, Nat.add_zero]

/-- Ratio identity: `(n + k + 2) * count n (k+2) = (n - k) * count n k`. -/
theorem count_ratio (n : Nat) (k : Int) :
    ((n : Int) + k + 2) * (count n (k + 2) : Int)
      = ((n : Int) - k) * (count n k : Int) := by
  induction n generalizing k with
  | zero =>
      by_cases hk : k = -2
      · subst hk; decide
      · by_cases hk0 : k = 0
        · subst hk0; decide
        · have h1 : count 0 (k + 2) = 0 := by
            simp [count, show k + 2 ≠ 0 by omega]
          have h2 : count 0 k = 0 := by simp [count, hk0]
          rw [h1, h2]; simp
  | succ n ih =>
      have h1 := ih (k + 1)
      have h2 := ih (k - 1)
      rw [show (k + 1) + 2 = k + 3 by ring] at h1
      rw [show (k - 1) + 2 = k + 1 by ring] at h2
      rw [count_succ, count_succ]
      have e1 : k + 2 - 1 = k + 1 := by ring
      have e2 : k + 2 + 1 = k + 3 := by ring
      rw [e1, e2]
      push_cast
      linear_combination h1 + h2

/-! ### Reflection endpoint formula -/

theorem survEnd_formula (n : Nat) (j : Int) (hj : j ≤ 5) :
    (survEnd n j : Int) = (count n j : Int) - (count n (10 - j) : Int) := by
  induction n generalizing j with
  | zero =>
      by_cases hj0 : j = 0
      · subst hj0; decide
      · have h1 : survEnd 0 j = 0 := by simp [survEnd, hj0]
        have h2 : count 0 j = 0 := by simp [count, hj0]
        have h3 : count 0 (10 - j) = 0 := by
          simp [count, show (10 - j) ≠ 0 by omega]
        rw [h1, h2, h3]; simp
  | succ n ih =>
      by_cases hj5 : j = 5
      · subst hj5
        rw [survEnd_succ]
        simp
      · have ih1 := ih (j - 1) (by omega)
        have ih2 := ih (j + 1) (by omega)
        rw [show (10 - (j - 1) : Int) = 11 - j by ring] at ih1
        rw [show (10 - (j + 1) : Int) = 9 - j by ring] at ih2
        rw [survEnd_succ, ite_eq_right hj5, count_succ, count_succ]
        have e1 : 10 - j - 1 = 9 - j := by ring
        have e2 : 10 - j + 1 = 11 - j := by ring
        rw [e1, e2]
        push_cast
        linear_combination ih1 + ih2

/-! ### Finite-sum lemmas -/

theorem sumI_congr {g h : Int → Int} {a : Int} {m : Nat}
    (H : ∀ j : Int, a ≤ j → j < a + (m : Int) → g j = h j) :
    sumI g a m = sumI h a m := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
      have h0 : g a = h a := H a (by omega) (by push_cast; omega)
      have hrest : sumI g (a + 1) m = sumI h (a + 1) m := by
        apply ih
        intro j hj1 hj2
        apply H j (by omega)
        push_cast at hj2 ⊢
        omega
      simp only [sumI, h0, hrest]

theorem sumI_sub (g h : Int → Int) (a : Int) (m : Nat) :
    sumI (fun j => g j - h j) a m = sumI g a m - sumI h a m := by
  induction m generalizing a with
  | zero => simp [sumI]
  | succ m ih =>
      simp only [sumI, ih]
      omega

theorem sumI_split (g : Int → Int) (a : Int) (m₁ m₂ : Nat) :
    sumI g a (m₁ + m₂) = sumI g a m₁ + sumI g (a + (m₁ : Int)) m₂ := by
  induction m₁ generalizing a with
  | zero => simp [sumI]
  | succ m₁ ih =>
      have e : m₁ + 1 + m₂ = (m₁ + m₂) + 1 := by omega
      rw [e]
      simp only [sumI, ih]
      have e2 : a + 1 + (m₁ : Int) = a + ((m₁ + 1 : Nat) : Int) := by
        push_cast; ring
      rw [e2]
      omega

theorem sumI_append (g : Int → Int) (a : Int) (m : Nat) :
    sumI g a (m + 1) = sumI g a m + g (a + (m : Int)) := by
  induction m generalizing a with
  | zero => simp [sumI]
  | succ m ih =>
      rw [sumI_succ g a (m + 1), sumI_succ g a m, ih (a := a + 1)]
      have e2 : a + 1 + (m : Int) = a + ((m + 1 : Nat) : Int) := by
        push_cast; ring
      rw [e2]
      omega

theorem sumI_reflect (g : Int → Int) (c a : Int) (m : Nat) :
    sumI (fun j => g (c - j)) a m = sumI g (c - (a + (m : Int) - 1)) m := by
  induction m generalizing a with
  | zero => simp [sumI]
  | succ m ih =>
      have hrest := ih (a := a + 1)
      rw [sumI_succ (fun j => g (c - j)) a m, hrest]
      have e1 : c - (a + 1 + (m : Int) - 1) = c - (a + ((m + 1 : Nat) : Int) - 1) := by
        push_cast; ring
      rw [e1, sumI_append]
      have e2 : c - (a + ((m + 1 : Nat) : Int) - 1) + (m : Int) = c - a := by
        push_cast; ring
      rw [e2]
      omega

theorem sumI_zero_of_forall {g : Int → Int} {a : Int} {m : Nat}
    (H : ∀ j : Int, a ≤ j → j < a + (m : Int) → g j = 0) :
    sumI g a m = 0 := by
  have h := sumI_congr (g := g) (h := fun _ => 0) H
  have aux : ∀ (a : Int) (m : Nat), sumI (fun _ => (0 : Int)) a m = 0 := by
    intro a m
    induction m generalizing a with
    | zero => rfl
    | succ m ih =>
        rw [sumI_succ, ih (a := a + 1)]
        simp
  rw [h]
  exact aux a m

theorem window_eq_sumI (n : Nat) :
    (window n : Int) = sumI (fun j => (count n j : Int)) (-5) 10 := by
  simp only [window, sumI]
  push_cast
  ring

/-! ### Reflection identity -/

theorem surviveTotal_eq_window (n : Nat) :
    surviveTotal n = (window n : Int) := by
  set a : Int := -((n : Int) + 15) with ha
  have hform : surviveTotal n
      = sumI (fun j => (count n j : Int)) a (n + 20)
        - sumI (fun j => (count n (10 - j) : Int)) a (n + 20) := by
    unfold surviveTotal
    rw [← sumI_sub]
    apply sumI_congr
    intro j hj1 hj2
    apply survEnd_formula
    push_cast at hj2
    omega
  have hrefl : sumI (fun j => (count n (10 - j) : Int)) a (n + 20)
      = sumI (fun j => (count n j : Int)) 6 (n + 20) := by
    have h := sumI_reflect (fun j => (count n j : Int)) 10 a (n + 20)
    rw [h]
    congr 1
    push_cast
    omega
  have hsplit : sumI (fun j => (count n j : Int)) a (n + 20)
      = sumI (fun j => (count n j : Int)) a (n + 10) + (window n : Int) := by
    have h := sumI_split (fun j => (count n j : Int)) a (n + 10) 10
    have e : n + 10 + 10 = n + 20 := by omega
    rw [e] at h
    rw [h, window_eq_sumI]
    congr 1
    congr 1
    push_cast
    omega
  have htail : sumI (fun j => (count n j : Int)) 6 (n + 20)
      = sumI (fun j => (count n j : Int)) a (n + 10) := by
    have hsymm : sumI (fun j => (count n j : Int)) 6 (n + 20)
        = sumI (fun j => (count n j : Int)) (-((n : Int) + 25)) (n + 20) := by
      have h := sumI_reflect (fun j => (count n j : Int)) 0 (-((n : Int) + 25)) (n + 20)
      have hcong : sumI (fun j => (count n (0 - j) : Int)) (-((n : Int) + 25)) (n + 20)
          = sumI (fun j => (count n j : Int)) (-((n : Int) + 25)) (n + 20) := by
        apply sumI_congr
        intro j _ _
        have : (0 : Int) - j = -j := by ring
        rw [this, count_symm]
      rw [hcong] at h
      have e : (0 : Int) - (-((n : Int) + 25) + ((n + 20 : Nat) : Int) - 1) = 6 := by
        push_cast; ring
      rw [e] at h
      exact h.symm
    rw [hsymm]
    have h := sumI_split (fun j => (count n j : Int)) (-((n : Int) + 25)) 10 (n + 10)
    have e : 10 + (n + 10) = n + 20 := by omega
    rw [e] at h
    rw [h]
    have hzero : sumI (fun j => (count n j : Int)) (-((n : Int) + 25)) 10 = 0 := by
      apply sumI_zero_of_forall
      intro j hj1 hj2
      have : count n j = 0 := by
        apply count_support
        right
        push_cast at hj2
        omega
      rw [this]; simp
    rw [hzero, zero_add]
    congr 1
  rw [hform, hrefl, hsplit, htail]
  omega

/-! ### Central count bound -/

/-- Central count `count (2m) 0`. -/
def central (m : Nat) : Nat := count (2 * m) 0

theorem central_succ_eq (m : Nat) :
    ((m : Int) + 1) * (central (m + 1) : Int)
      = 2 * (2 * (m : Int) + 1) * (central m : Int) := by
  have hratio := count_ratio (2 * m) 0
  simp only [zero_add] at hratio
  have hstep : (central (m + 1) : Int)
      = 2 * ((central m : Int) + (count (2 * m) 2 : Int)) := by
    unfold central
    have e1 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [e1, count_succ]
    have e2 : (0 : Int) - 1 = -1 := by ring
    have e3 : (0 : Int) + 1 = 1 := by ring
    rw [e2, e3, show count (2 * m + 1) (-1) = count (2 * m + 1) 1 from by
      have h := count_symm (2 * m + 1) 1
      simpa using h]
    rw [count_succ]
    have e4 : (1 : Int) - 1 = 0 := by ring
    have e5 : (1 : Int) + 1 = 2 := by ring
    rw [e4, e5]
    push_cast
    ring
  rw [hstep]
  push_cast at hratio
  unfold central at ⊢
  linear_combination hratio

/-- Key ratio consequence: `(2m+1)^2 * central m^2 ≥ (m+1) * (4^m)^2`,
from `central m^2 * 4m ≥ (4^m)^2`. -/
theorem central_key {m : Nat} (hm : 1 ≤ m)
    (ih : ((4 : Int) ^ m) ^ 2 ≤ (central m : Int) ^ 2 * (4 * (m : Int))) :
    ((m : Int) + 1) * ((4 : Int) ^ m) ^ 2
      ≤ (2 * (m : Int) + 1) ^ 2 * (central m : Int) ^ 2 := by
  have hmpos : (0 : Int) < 4 * (m : Int) := by
    have : (1 : Int) ≤ (m : Int) := by exact_mod_cast hm
    omega
  apply (mul_le_mul_iff_left₀ hmpos).mp
  nlinarith [ih, sq_nonneg ((4 : Int) ^ m),
    mul_nonneg (sq_nonneg (2 * (m : Int) + 1))
      (sub_nonneg.mpr ih)]

theorem central_sq (m : Nat) (hm : 1 ≤ m) :
    ((4 : Int) ^ m) ^ 2 ≤ (central m : Int) ^ 2 * (4 * (m : Int)) := by
  induction m with
  | zero => omega
  | succ m ih =>
      by_cases hm1 : m = 0
      · subst hm1
        decide
      · have hm' : 1 ≤ m := by omega
        have ih' := ih hm'
        have key := central_key hm' ih'
        have heq := central_succ_eq m
        have hpos : (0 : Int) < ((m : Int) + 1) ^ 2 := by positivity
        apply (mul_le_mul_iff_left₀ hpos).mp
        have e1 : (4 : Int) ^ (m + 1) = 4 * (4 : Int) ^ m := by
          rw [pow_succ]; ring
        rw [e1]
        push_cast
        have heq2 : (((m : Int) + 1) * (central (m + 1) : Int)) ^ 2
            = (2 * (2 * (m : Int) + 1) * (central m : Int)) ^ 2 := by rw [heq]
        calc (4 * (4 : Int) ^ m) ^ 2 * ((m : Int) + 1) ^ 2
            = 16 * ((m : Int) + 1) * (((m : Int) + 1) * ((4 : Int) ^ m) ^ 2) := by ring
          _ ≤ 16 * ((m : Int) + 1)
                * ((2 * (m : Int) + 1) ^ 2 * (central m : Int) ^ 2) :=
              mul_le_mul_of_nonneg_left key (by positivity)
          _ = (central (m + 1) : Int) ^ 2 * (4 * ((m : Int) + 1)) * ((m : Int) + 1) ^ 2 := by
              linear_combination -4 * ((m : Int) + 1) * heq2

/-! ### Window at least four times the central count, for `n ≥ 15` -/

theorem window_ge_four_central_even {m : Nat} (hm : 8 ≤ m) :
    4 * (count (2 * m) 0 : Int) ≤ (window (2 * m) : Int) := by
  set n : Nat := 2 * m with hn
  have hn16 : 16 ≤ n := by omega
  have hB := count_ratio n 0
  have hA := count_ratio n 2
  simp only [zero_add] at hB
  have hS : 2 * (count n 4 : Int) + 2 * (count n 2 : Int) + (count n 0 : Int)
      ≤ (window n : Int) := by
    unfold window
    have s4 : count n (-4) = count n 4 := by
      have h := count_symm n 4; simpa using h
    have s2 : count n (-2) = count n 2 := by
      have h := count_symm n 2; simpa using h
    rw [s4, s2]
    push_cast
    have h1 : (0 : Int) ≤ (count n (-5) : Int) := by positivity
    have h2 : (0 : Int) ≤ (count n (-3) : Int) := by positivity
    have h3 : (0 : Int) ≤ (count n (-1) : Int) := by positivity
    have h4 : (0 : Int) ≤ (count n 1 : Int) := by positivity
    have h5 : (0 : Int) ≤ (count n 3 : Int) := by positivity
    omega
  have hkey : 3 * (count n 0 : Int)
      ≤ 2 * (count n 4 : Int) + 2 * (count n 2 : Int) := by
    have hmul : ((n : Int) + 4) * ((n : Int) + 2)
          * (2 * (count n 4 : Int) + 2 * (count n 2 : Int) - 3 * (count n 0 : Int))
        = ((n : Int) ^ 2 - 14 * (n : Int) - 24) * (count n 0 : Int) := by
      push_cast at hA hB
      linear_combination 2 * ((n : Int) + 2) * hA + 4 * ((n : Int) + 1) * hB
    have hrhs : 0 ≤ ((n : Int) ^ 2 - 14 * (n : Int) - 24) * (count n 0 : Int) := by
      apply mul_nonneg _ (by positivity)
      have hn16' : (16 : Int) ≤ (n : Int) := by exact_mod_cast hn16
      nlinarith
    have hpos : (0 : Int) < ((n : Int) + 4) * ((n : Int) + 2) := by positivity
    have hdiff := nonneg_of_mul_nonneg_right (hmul ▸ hrhs) hpos
    omega
  omega

theorem window_ge_four_central_odd {m : Nat} (hm : 7 ≤ m) :
    4 * (count (2 * m + 1) 1 : Int) ≤ (window (2 * m + 1) : Int) := by
  set n : Nat := 2 * m + 1 with hn
  have hn15 : 15 ≤ n := by omega
  have hB := count_ratio n 1
  have hA := count_ratio n 3
  have hS : (count n 5 : Int) + 2 * (count n 3 : Int) + 2 * (count n 1 : Int)
      ≤ (window n : Int) := by
    unfold window
    have s5 : count n (-5) = count n 5 := by
      have h := count_symm n 5; simpa using h
    have s1 : count n (-1) = count n 1 := by
      have h := count_symm n 1; simpa using h
    have s3 : count n (-3) = count n 3 := by
      have h := count_symm n 3; simpa using h
    rw [s5, s1, s3]
    push_cast
    have h1 : (0 : Int) ≤ (count n (-4) : Int) := by positivity
    have h2 : (0 : Int) ≤ (count n (-3) : Int) := by positivity
    have h3 : (0 : Int) ≤ (count n (-2) : Int) := by positivity
    have h4 : (0 : Int) ≤ (count n 0 : Int) := by positivity
    have h5 : (0 : Int) ≤ (count n 2 : Int) := by positivity
    have h6 : (0 : Int) ≤ (count n 4 : Int) := by positivity
    omega
  have hkey : 2 * (count n 1 : Int)
      ≤ (count n 5 : Int) + 2 * (count n 3 : Int) := by
    have hmul : ((n : Int) + 5) * ((n : Int) + 3)
          * ((count n 5 : Int) + 2 * (count n 3 : Int) - 2 * (count n 1 : Int))
        = ((n : Int) ^ 2 - 12 * (n : Int) - 37) * (count n 1 : Int) := by
      push_cast at hA hB
      linear_combination ((n : Int) + 3) * hA + (3 * (n : Int) + 7) * hB
    have hrhs : 0 ≤ ((n : Int) ^ 2 - 12 * (n : Int) - 37) * (count n 1 : Int) := by
      apply mul_nonneg _ (by positivity)
      have hn15' : (15 : Int) ≤ (n : Int) := by exact_mod_cast hn15
      nlinarith
    have hpos : (0 : Int) < ((n : Int) + 5) * ((n : Int) + 3) := by positivity
    have hdiff := nonneg_of_mul_nonneg_right (hmul ▸ hrhs) hpos
    omega
  omega

/-! ### Squared lower bound -/

theorem window_sq_bound_of_ge15 (n : Nat) (hn : 15 ≤ n) :
    4 * ((2 : Int) ^ n) ^ 2 ≤ (window n : Int) ^ 2 * ((n : Int) + 2) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · -- n = m + m, even
    have hm : 8 ≤ m := by omega
    have e : m + m = 2 * m := by omega
    rw [e]
    have hS := window_ge_four_central_even hm
    have hc := central_sq m (by omega)
    have hpow : (2 : Int) ^ (2 * m) = (4 : Int) ^ m := by
      rw [pow_mul]; norm_num
    rw [hpow]
    have hS2 : (4 * (count (2 * m) 0 : Int)) ^ 2 ≤ (window (2 * m) : Int) ^ 2 := by
      exact pow_le_pow_left₀ (by positivity) hS 2
    unfold central at hc
    push_cast
    nlinarith [hS2, hc, sq_nonneg ((count (2 * m) 0 : Int)),
      mul_nonneg (sub_nonneg.mpr hS2)
        (show (0 : Int) ≤ 2 * (m : Int) + 2 by positivity),
      mul_nonneg (sub_nonneg.mpr hc) (show (0 : Int) ≤ 4 by norm_num),
      mul_nonneg (sq_nonneg ((count (2 * m) 0 : Int)))
        (show (0 : Int) ≤ 2 * (m : Int) by positivity)]
  · -- n = 2m + 1, odd
    have hm : 7 ≤ m := by omega
    have hS := window_ge_four_central_odd hm
    have hc := central_sq m (by omega)
    have key := central_key (m := m) (by omega) hc
    have hrel : ((m : Int) + 1) * (count (2 * m + 1) 1 : Int)
        = (2 * (m : Int) + 1) * (central m : Int) := by
      have hratio := count_ratio (2 * m) 0
      simp only [zero_add] at hratio
      have hstep : (count (2 * m + 1) 1 : Int)
          = (central m : Int) + (count (2 * m) 2 : Int) := by
        unfold central
        rw [count_succ]
        have e4 : (1 : Int) - 1 = 0 := by ring
        have e5 : (1 : Int) + 1 = 2 := by ring
        rw [e4, e5]
        push_cast
        ring
      rw [hstep]
      push_cast at hratio
      unfold central at ⊢
      have h2 : 2 * (((m : Int) + 1) * ((count (2 * m) 0 : Int) + (count (2 * m) 2 : Int)))
          = 2 * ((2 * (m : Int) + 1) * (count (2 * m) 0 : Int)) := by
        linear_combination hratio
      omega
    have hcent : ((2 : Int) ^ (2 * m + 1)) ^ 2
        ≤ (count (2 * m + 1) 1 : Int) ^ 2 * (2 * (2 * (m : Int) + 1) + 2) := by
      have hpos : (0 : Int) < ((m : Int) + 1) ^ 2 := by positivity
      apply (mul_le_mul_iff_left₀ hpos).mp
      have hpow : (2 : Int) ^ (2 * m + 1) = 2 * (4 : Int) ^ m := by
        rw [pow_succ, pow_mul]; norm_num; ring
      rw [hpow]
      have hrel2 : (((m : Int) + 1) * (count (2 * m + 1) 1 : Int)) ^ 2
          = ((2 * (m : Int) + 1) * (central m : Int)) ^ 2 := by rw [hrel]
      calc (2 * (4 : Int) ^ m) ^ 2 * ((m : Int) + 1) ^ 2
          = 4 * ((m : Int) + 1) * (((m : Int) + 1) * ((4 : Int) ^ m) ^ 2) := by ring
        _ ≤ 4 * ((m : Int) + 1)
              * ((2 * (m : Int) + 1) ^ 2 * (central m : Int) ^ 2) :=
            mul_le_mul_of_nonneg_left key (by positivity)
        _ = (count (2 * m + 1) 1 : Int) ^ 2 * (2 * (2 * (m : Int) + 1) + 2)
              * ((m : Int) + 1) ^ 2 := by
            linear_combination -4 * ((m : Int) + 1) * hrel2
    have hS2 : (4 * (count (2 * m + 1) 1 : Int)) ^ 2
        ≤ (window (2 * m + 1) : Int) ^ 2 := by
      exact pow_le_pow_left₀ (by positivity) hS 2
    push_cast
    nlinarith [hS2, hcent, sq_nonneg ((count (2 * m + 1) 1 : Int)),
      mul_nonneg (sub_nonneg.mpr hS2)
        (show (0 : Int) ≤ 2 * (m : Int) + 3 by positivity),
      mul_nonneg (sub_nonneg.mpr hcent) (show (0 : Int) ≤ 4 by norm_num),
      mul_nonneg (sq_nonneg ((count (2 * m + 1) 1 : Int)))
        (show (0 : Int) ≤ 2 * (m : Int) + 2 by positivity)]

/-- Squared lower bound for all `n ≥ 2`, with the finite range `2 ≤ n < 15`
as an explicit enumeration hypothesis (verified exactly in verify.py). -/
theorem window_sq_bound (n : Nat) (hn : 2 ≤ n)
    (hfin : ∀ k : Nat, 2 ≤ k → k < 15 →
      4 * ((2 : Int) ^ k) ^ 2 ≤ (window k : Int) ^ 2 * ((k : Int) + 2)) :
    4 * ((2 : Int) ^ n) ^ 2 ≤ (window n : Int) ^ 2 * ((n : Int) + 2) := by
  by_cases h : 15 ≤ n
  · exact window_sq_bound_of_ge15 n h
  · exact hfin n hn (by omega)

/-- Real form: `2 / sqrt (n+2) ≤ window n / 2^n`, i.e.
`P(τ_{+5} > n) ≥ 2 / sqrt (n+2)` under the reflection identity. -/
theorem window_real_bound (n : Nat) (hn : 2 ≤ n)
    (hfin : ∀ k : Nat, 2 ≤ k → k < 15 →
      4 * ((2 : Int) ^ k) ^ 2 ≤ (window k : Int) ^ 2 * ((k : Int) + 2)) :
    2 / Real.sqrt ((n : Real) + 2) ≤ (window n : Real) / (2 : Real) ^ n := by
  have hsq := window_sq_bound n hn hfin
  have hsqR : (4 : Real) * ((2 : Real) ^ n) ^ 2
      ≤ (window n : Real) ^ 2 * ((n : Real) + 2) := by
    have h : ((4 * ((2 : Int) ^ n) ^ 2 : Int) : Real)
        ≤ (((window n : Int) ^ 2 * ((n : Int) + 2) : Int) : Real) := by
      exact_mod_cast hsq
    push_cast at h
    convert h using 1
  have hsqrt_pos : 0 < Real.sqrt ((n : Real) + 2) := by
    apply Real.sqrt_pos.mpr
    positivity
  have hpow_pos : (0 : Real) < (2 : Real) ^ n := by positivity
  rw [div_le_iff₀ hsqrt_pos, div_mul_eq_mul_div, le_div_iff₀ hpow_pos]
  have h1 : (2 * (2 : Real) ^ n) ^ 2
      ≤ ((window n : Real) * Real.sqrt ((n : Real) + 2)) ^ 2 := by
    rw [mul_pow ((window n : Real)) (Real.sqrt ((n : Real) + 2)),
      Real.sq_sqrt (by positivity : (0 : Real) ≤ (n : Real) + 2)]
    nlinarith [hsqR]
  have h2 : (0 : Real) ≤ 2 * (2 : Real) ^ n := by positivity
  have h3 : (0 : Real) ≤ (window n : Real) * Real.sqrt ((n : Real) + 2) := by
    positivity
  have habs := abs_le_of_sq_le_sq h1 h3
  rwa [abs_of_nonneg h2] at habs

/-- Catalogue packaging: if a survival probability `P` is identified with
`surviveTotal n / 2^n` (the embedded-walk link: D at move times is SRW from
-4, absorption requires hitting level +5, moves by clock A at most A-9),
then `P n ≥ 2 / sqrt (n+2)`.  The identification is an explicit hypothesis;
no callback is discharged by this file alone. -/
theorem heavy_tail_of_catalogue {P : Nat → Real}
    (hlink : ∀ n : Nat, P n = (surviveTotal n : Real) / (2 : Real) ^ n)
    (hfin : ∀ k : Nat, 2 ≤ k → k < 15 →
      4 * ((2 : Int) ^ k) ^ 2 ≤ (window k : Int) ^ 2 * ((k : Int) + 2))
    (n : Nat) (hn : 2 ≤ n) :
    2 / Real.sqrt ((n : Real) + 2) ≤ P n := by
  rw [hlink n, surviveTotal_eq_window]
  exact window_real_bound n hn hfin

end SRWReflection

#print axioms SRWReflection.surviveTotal_eq_window
#print axioms SRWReflection.window_sq_bound
#print axioms SRWReflection.heavy_tail_of_catalogue
