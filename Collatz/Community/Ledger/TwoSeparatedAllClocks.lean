import Collatz.Ledger.OddMergerObstruction
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Tactic

set_option Elab.async false

/-! All-clock two-separated-halving obstruction. Original mathematics:kolpakovalexander/c-delort/Ullrich; C1 parent formalization and C3 team assembly credited. This is supporting MixedDescent mathematics, not a Collatz proof. No population certificate or outside convergence assumption. -/

/-! Component TwoSeparatedIntegerCut; original SHA256 fdf6c010518c29df5dc9c1e5625c86cdad27b4bb9ce0103bd574e5b54f6a5bc4. Whole body retained. -/

/-! LOCAL preparation for the existing two-separated-even cut task.
Mathematics: kolpakovalexander, with c-delort/Ullrich context.
No native submission or board completion is claimed by this file.
GPT-6.1-Sol. The conclusion is the original integer cut, not Collatz. -/
namespace CollatzConjecture.TwoSeparatedIntegerCut
open Finset
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private instance : Fact (Nat.Prime 2) := ⟨by decide⟩

def R : ℚ := 2/3
def profile (k i : ℕ) : ℚ := 1+R^k+2*R^(k+i)
def budget (q : ℕ) : ℚ := 3^q/9
def weighted (q : ℕ) (a : ℕ → ℕ) : ℚ := ∑ t ∈ range q,2^t*R^(a t)

private theorem norm_pow (x : ℚ) (n : ℕ) :
    padicNorm 3 (x^n)=(padicNorm 3 x)^n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [pow_succ,padicNorm.mul,ih]

private theorem norm_two : padicNorm 3 (2:ℚ)=1 :=
  padicNorm.padicNorm_of_prime_of_ne (by decide : (3:ℕ)≠2)

private theorem norm_three : padicNorm 3 (3:ℚ)=1/3 := by
  simpa using (padicNorm.padicNorm_p_of_prime (p:=3))

private theorem norm_nine : padicNorm 3 (9:ℚ)=1/9 := by
  rw [show (9:ℚ)=3^2 by norm_num,norm_pow,norm_three]
  norm_num

private theorem norm_R_pow (n : ℕ) : padicNorm 3 (R^n)=3^n := by
  rw [norm_pow]
  have h : padicNorm 3 R=3 := by
    rw [R,padicNorm.div,norm_two,norm_three]
    norm_num
  rw [h]

private theorem norm_profile (k i : ℕ) (hk : 0<k) (hi : 0 < i) :
    padicNorm 3 (profile k i)=3^(k+i) := by
  have h1 : (1:ℚ)<3^k := by
    simpa using pow_lt_pow_right₀ (by norm_num : (1:ℚ)<3) hk
  have h2 : (3:ℚ)^k<3^(k+i) :=
    pow_lt_pow_right₀ (by norm_num) (by omega)
  have ha : padicNorm 3 (1+R^k)=3^k := by
    rw [padicNorm.add_eq_max_of_ne (by simpa only [padicNorm.one,norm_R_pow] using h1.ne),
      padicNorm.one,norm_R_pow,max_eq_right h1.le]
  have hb : padicNorm 3 (2*R^(k+i))=3^(k+i) := by
    rw [padicNorm.mul,norm_two,norm_R_pow,one_mul]
  unfold profile
  rw [padicNorm.add_eq_max_of_ne (by rw [ha,hb];exact h2.ne),ha,hb,max_eq_right h2.le]

private theorem norm_budget_cancel (q : ℕ) :
    padicNorm 3 (budget q)*(3:ℚ)^q=9 := by
  rw [budget,padicNorm.div,norm_pow,norm_three,norm_nine]
  calc
    _ = 9*((1/3:ℚ)^q*3^q) := by ring
    _ = 9*((1/3:ℚ)*3)^q := by rw [mul_pow]
    _ = 9 := by norm_num

theorem last_exponent_bound (k i n : ℕ) (hk : 0<k) (hi : 0 < i)
    (a : ℕ → ℕ) (ha : Monotone a) (u : ℤ)
    (h : budget (n+1)*profile k i=(u:ℚ)+1+weighted (n+1) a) :
    k+i+2 ≤ a n+(n+1) := by
  have hone : (1:ℚ)≤3^(a n) := one_le_pow₀ (by norm_num)
  have hu : padicNorm 3 ((u:ℚ)+1)≤1 := by
    simpa only [Int.cast_add,Int.cast_one] using (padicNorm.of_int (p:=3) (u+1))
  have hs : padicNorm 3 (weighted (n+1) a)≤3^(a n) := by
    apply padicNorm.sum_le'
    · intro t ht
      have hat : a t≤a n := ha (by have := mem_range.mp ht;omega)
      rw [padicNorm.mul,norm_pow (2:ℚ) t,norm_two,one_pow,one_mul,norm_R_pow]
      exact pow_le_pow_right₀ (by norm_num : (1:ℚ)≤3) hat
    · positivity
  have hn : padicNorm 3 (budget (n+1))*3^(k+i)≤(3:ℚ)^(a n) := by
    rw [←norm_profile k i hk hi,←padicNorm.mul,h]
    exact padicNorm.nonarchimedean.trans (max_le (hu.trans hone) hs)
  have hm := mul_le_mul_of_nonneg_right hn (by positivity : (0:ℚ)≤3^(n+1))
  have hl : (padicNorm 3 (budget (n+1))*3^(k+i))*3^(n+1)=(3:ℚ)^(k+i+2) := by
    rw [mul_right_comm,norm_budget_cancel,pow_add (3:ℚ) (k+i) 2]
    ring
  rw [hl,←pow_add] at hm
  exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℚ)<3)).mp hm

private theorem R_bounds : (0:ℚ)<R ∧ R≤1 := by norm_num [R]

private theorem R_cancel (n : ℕ) : R^n*(3:ℚ)^n=2^n := by
  rw [←mul_pow]
  norm_num [R]

private theorem last_term_bound (k i n : ℕ) (a : ℕ → ℕ)
    (h : k+i+2≤a n+(n+1)) :
    (2:ℚ)^n*R^(a n)≤2*budget (n+1)*R^(k+i) := by
  have hp : R^(a n+(n+1))≤R^(k+i+2) :=
    pow_le_pow_of_le_one R_bounds.1.le R_bounds.2 h
  have hm := mul_le_mul_of_nonneg_right hp (by positivity : (0:ℚ)≤3^(n+1))
  rw [pow_add R (a n) (n+1),pow_add R (k+i) 2] at hm
  have hl : (R^(a n)*R^(n+1))*3^(n+1)=2*((2:ℚ)^n*R^(a n)) := by
    rw [mul_assoc,R_cancel,pow_succ]
    ring
  have hr : (R^(k+i)*R^2)*3^(n+1)=2*(2*budget (n+1)*R^(k+i)) := by
    norm_num [R,budget]
    ring
  rw [hl,hr] at hm
  linarith

private theorem weighted_bound (n : ℕ) (a : ℕ → ℕ) :
    weighted n a≤(2:ℚ)^n-1 := by
  induction n with
  | zero => simp [weighted]
  | succ n ih =>
    have ht : (2:ℚ)^n*R^(a n)≤2^n := by
      simpa using mul_le_mul_of_nonneg_left
        (show R^(a n)≤1 from pow_le_one₀ R_bounds.1.le R_bounds.2)
        (by positivity : (0:ℚ)≤2^n)
    calc
      weighted (n+1) a=weighted n a+2^n*R^(a n) := by simp [weighted,sum_range_succ]
      _ ≤ (2^n-1)+2^n := add_le_add ih ht
      _ = 2^(n+1)-1 := by rw [pow_succ];ring

private theorem two_power_gap (n : ℕ) : (2:ℚ)^(n+1)-1≤3^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 : (1:ℚ)≤3^n := one_le_pow₀ (by norm_num)
    simp only [pow_succ] at ih ⊢
    nlinarith

private theorem prefix_budget (n : ℕ) : (2:ℚ)^n-1≤budget (n+1) := by
  cases n with
  | zero => norm_num [budget]
  | succ n =>
    have he : budget (n+1+1)=(3:ℚ)^n := by
      unfold budget
      rw [show n+1+1=n+2 by omega,pow_add]
      norm_num
    rw [he]
    exact two_power_gap n

theorem cut_nonnegative (k i q : ℕ) (hk : 0<k) (hi : 0 < i)
    (a : ℕ → ℕ) (ha : Monotone a) (u : ℤ)
    (h : budget q*profile k i=(u:ℚ)+1+weighted q a) : 0≤u := by
  by_contra! hneg
  have hu : (u:ℚ)+1≤0 := by exact_mod_cast (show u+1≤0 by omega)
  have hR : 0<R := R_bounds.1
  cases q with
  | zero =>
    have hp : 0<budget 0*profile k i := by unfold budget profile;positivity
    rw [h] at hp
    simp only [weighted,range_zero,sum_empty,add_zero] at hp
    linarith
  | succ n =>
    have hb := last_exponent_bound k i n hk hi a ha u h
    have ht := last_term_bound k i n a hb
    have he := (weighted_bound n a).trans (prefix_budget n)
    have hw : weighted (n+1) a=weighted n a+2^n*R^(a n) := by
      simp [weighted,sum_range_succ]
    rw [hw] at h
    have hp : 0<budget (n+1)*R^k := by unfold budget;positivity
    unfold profile at h
    nlinarith

/-- The nine-cleared form avoids a truncated natural exponent q-2. -/
theorem nine_cleared_cut (k i q : ℕ) (hk : 2≤k) (hi : 1 ≤ i)
    (a : ℕ → ℕ) (ha : Monotone a) (u : ℤ)
    (h : (3:ℚ)^q*profile k i=9*((u:ℚ)+1+weighted q a)) : 0≤u := by
  apply cut_nonnegative k i q (by omega) (by omega) a ha u
  unfold budget
  linarith

/-- Only the finite exponent list is sorted; there is no condition on the
tail of a beyond q. This is the original finite cut-lemma interface. -/
theorem nine_cleared_cut_finite (k i q : ℕ) (hk : 2≤k) (hi : 1 ≤ i)
    (a : ℕ → ℕ) (ha : MonotoneOn a (Set.Iio q)) (u : ℤ)
    (h : (3:ℚ)^q*profile k i=9*((u:ℚ)+1+weighted q a)) : 0≤u := by
  let ext : ℕ → ℕ := fun t => a (min t (q-1))
  have he : Monotone ext := by
    by_cases hq : q=0
    · subst q
      intro x y hxy
      simp [ext]
    · intro x y hxy
      apply ha
      · change min x (q-1)<q
        have := min_le_right x (q-1)
        omega
      · change min y (q-1)<q
        have := min_le_right y (q-1)
        omega
      · exact min_le_min hxy le_rfl
  have hw : weighted q ext=weighted q a := by
    unfold weighted
    apply Finset.sum_congr rfl
    intro t ht
    have htle : t≤q-1 := by have := mem_range.mp ht;omega
    dsimp [ext]
    rw [min_eq_left htle]
  apply nine_cleared_cut k i q hk hi ext he u
  rw [hw]
  exact h

#check @nine_cleared_cut_finite
#print axioms last_exponent_bound
#print axioms cut_nonnegative
#print axioms nine_cleared_cut
#print axioms nine_cleared_cut_finite
end
end CollatzConjecture.TwoSeparatedIntegerCut


/-! Component TwoSeparatedWordCut; original SHA256 d8e65448c64e7ae9b6fe00cbebe9a1de42ea2cfa36fe09c11f41e1064d9d66b3. Whole body retained. -/

/-! LOCAL exact word bridge for kolpakovalexander's two-separated-halving
argument. The cut proof is in TwoSeparatedIntegerCut, unchanged.
True means the rational odd branch (3*x+1)/2; false means x/2.
No claim that a rational virtual state follows the actual parity map.
GPT-6.1-Sol; no native submission or second board completion. -/
namespace CollatzConjecture.TwoSeparatedWordCut
open Finset TwoSeparatedIntegerCut
noncomputable section

def run : List Bool → ℚ → ℚ
  | [], x => x
  | true :: w, x => run w ((3*x+1)/2)
  | false :: w, x => run w (x/2)

def odds : List Bool → ℕ
  | [] => 0
  | true :: w => odds w+1
  | false :: w => odds w

def evens : List Bool → ℕ
  | [] => 0
  | true :: w => evens w
  | false :: w => evens w+1

/-- Odd letters strictly before even letter t, padded constantly after the
last even. Therefore the finite list and its extension are monotone. -/
def exponent : List Bool → ℕ → ℕ
  | [], _ => 0
  | true :: w, t => exponent w t+1
  | false :: _, 0 => 0
  | false :: w, t+1 => exponent w t

theorem counts (w : List Bool) : odds w+evens w=w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp only [odds,evens,List.length_cons] <;> omega

theorem exponent_monotone (w : List Bool) : Monotone (exponent w) := by
  induction w with
  | nil => intro a b hab; rfl
  | cons b w ih =>
    cases b with
    | true => intro a b hab; exact Nat.add_le_add_right (ih hab) 1
    | false =>
      intro a b hab
      cases a with
      | zero => exact Nat.zero_le _
      | succ a =>
        cases b with
        | zero => omega
        | succ b => exact ih (by omega)

theorem weighted_odd (w : List Bool) :
    weighted (evens (true::w)) (exponent (true::w))=
      R*weighted (evens w) (exponent w) := by
  simp only [evens,weighted,exponent,pow_succ]
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro t ht
  ring

theorem weighted_even (w : List Bool) :
    weighted (evens (false::w)) (exponent (false::w))=
      1+2*weighted (evens w) (exponent w) := by
  simp only [evens,weighted,sum_range_succ',exponent,pow_zero,mul_one,pow_succ]
  rw [Finset.mul_sum]
  rw [add_comm _ 1]
  congr 1
  apply sum_congr rfl
  intro t ht
  ring

/-- Exact affine identity, valid for every rational start and every word. -/
theorem word_identity (w : List Bool) (x : ℚ) :
    (2:ℚ)^w.length*(run w x+1)=
      3^(odds w)*(x+1+weighted (evens w) (exponent w)) := by
  induction w generalizing x with
  | nil => simp [run,odds,evens,weighted]
  | cons b w ih =>
    cases b with
    | true =>
      simp only [List.length_cons,run,odds,weighted_odd,pow_succ]
      calc
        (2:ℚ)^w.length*2*(run w ((3*x+1)/2)+1)=
            2*((2:ℚ)^w.length*(run w ((3*x+1)/2)+1)) := by ring
        _ = 2*(3^(odds w)*((3*x+1)/2+1+weighted (evens w) (exponent w))) := by rw [ih]
        _ = _ := by norm_num [R];ring
    | false =>
      simp only [List.length_cons,run,odds,weighted_even,pow_succ]
      calc
        (2:ℚ)^w.length*2*(run w (x/2)+1)=
            2*((2:ℚ)^w.length*(run w (x/2)+1)) := by ring
        _ = 2*(3^(odds w)*(x/2+1+weighted (evens w) (exponent w))) := by rw [ih]
        _ = _ := by ring

/-- At length p+2 the affine word formula is precisely the nine-cleared
identity accepted by the cut theorem; no exponent list is supplied. -/
theorem nine_cleared_word_identity (w : List Bool) (p : ℕ) (P x : ℚ)
    (hlen : w.length=p+2)
    (hvalue : run w x+1=(3:ℚ)^p/(2:ℚ)^(p+2)*P) :
    (3:ℚ)^(evens w)*P=9*(x+1+weighted (evens w) (exponent w)) := by
  have h := word_identity w x
  rw [hlen,hvalue] at h
  have ht : (2:ℚ)^(p+2)≠0 := pow_ne_zero _ (by norm_num)
  have hcancel : (3:ℚ)^p*P=
      3^(odds w)*(x+1+weighted (evens w) (exponent w)) := by
    field_simp at h
    nlinarith
  have hc : odds w+evens w=p+2 := (counts w).trans hlen
  apply mul_left_cancel₀ (pow_ne_zero p (by norm_num : (3:ℚ)≠0))
  calc
    (3:ℚ)^p*(3^(evens w)*P)=3^(evens w)*(3^p*P) := by ring
    _ = 3^(evens w)*(3^(odds w)*(x+1+weighted (evens w) (exponent w))) := by rw [hcancel]
    _ = 3^(odds w+evens w)*(x+1+weighted (evens w) (exponent w)) := by rw [pow_add];ring
    _ = 3^p*(9*(x+1+weighted (evens w) (exponent w))) := by rw [hc,pow_add];norm_num;ring

theorem integer_word_cut (w : List Bool) (p k i : ℕ) (hk : 2 ≤ k) (hi : 1 ≤ i)
    (hlen : w.length=p+2) (u : ℤ)
    (hvalue : run w (u:ℚ)+1=(3:ℚ)^p/(2:ℚ)^(p+2)*profile k i) : 0≤u := by
  apply nine_cleared_cut k i (evens w) hk hi (exponent w) (exponent_monotone w) u
  exact nine_cleared_word_identity w p (profile k i) (u:ℚ) hlen hvalue

def reference (k i j : ℕ) : List Bool :=
  List.replicate k true ++ false::(List.replicate i true ++ false::List.replicate j true)

theorem odds_prefix (k : ℕ) (w : List Bool) :
    odds (List.replicate k true++w)=k+odds w := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ,odds,ih];omega

theorem weighted_prefix (k : ℕ) (w : List Bool) :
    weighted (evens (List.replicate k true++w))
      (exponent (List.replicate k true++w))=R^k*weighted (evens w) (exponent w) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ,List.cons_append,weighted_odd,ih,pow_succ]
    ring

theorem reference_profile (k i j : ℕ) :
    1+weighted (evens (reference k i j)) (exponent (reference k i j))=profile k i := by
  unfold reference
  rw [weighted_prefix,weighted_even,weighted_prefix,weighted_even]
  have hz : weighted (evens (List.replicate j true)) (exponent (List.replicate j true))=0 := by
    simpa only [List.append_nil,evens,weighted,range_zero,sum_empty,mul_zero] using weighted_prefix j []
  rw [hz]
  unfold profile
  rw [pow_add]
  ring

theorem reference_length (k i j : ℕ) : (reference k i j).length=k+i+j+2 := by
  simp [reference]
  omega

theorem reference_value (k i j : ℕ) :
    run (reference k i j) 0+1=
      (3:ℚ)^(k+i+j)/(2:ℚ)^(k+i+j+2)*profile k i := by
  have h := word_identity (reference k i j) 0
  have hj : odds (List.replicate j true)=j := by
    simpa only [List.append_nil,odds,Nat.add_zero] using odds_prefix j []
  have ho : odds (reference k i j)=k+i+j := by
    simp [reference,odds_prefix,odds,hj]
    omega
  rw [reference_length,ho] at h
  simp only [zero_add,reference_profile] at h
  have ht : (2:ℚ)^(k+i+j+2)≠0 := pow_ne_zero _ (by norm_num)
  field_simp
  nlinarith

/-- A concrete integer cut at the reference clock. Both the rational
identity and the sorted exponent list are now constructed, not assumed.
The separate physical/virtual integrality bridge remains outside this file. -/
theorem reference_clock_integer_cut (w : List Bool) (k i j : ℕ)
    (hk : 2 ≤ k) (hi : 1 ≤ i) (hlen : w.length=k+i+j+2) (u : ℤ)
    (hmeet : run w (u:ℚ)=run (reference k i j) 0) : 0≤u := by
  apply integer_word_cut w (k+i+j) k i hk hi hlen u
  rw [hmeet,reference_value]

#print axioms exponent_monotone
#print axioms word_identity
#print axioms nine_cleared_word_identity
#print axioms integer_word_cut
#print axioms reference_value
#print axioms reference_clock_integer_cut
end
end CollatzConjecture.TwoSeparatedWordCut


/-! Component TwoSeparatedEqualClock; original SHA256 91317aff052f1c1bd6bb13faa76fe25f5b1f0b992ac8ce2d3fb3ebb8d11f67ef. Whole body retained. -/

/-! LOCAL assistance for the existing two-separated-halving argument.
Mathematics: kolpakovalexander; c-delort/Ullrich context preserved.
This file derives the INTEGER virtual cut directly from power divisibility,
then excludes all smaller visitors at exactly the reference clock.
The unrestricted-clock theorem and native admission remain separate.
GPT-6.1-Sol. -/
namespace CollatzConjecture.TwoSeparatedEqualClock
open Finset TwoSeparatedIntegerCut TwoSeparatedWordCut
noncomputable section

theorem word_difference (w : List Bool) (x y : ℚ) :
    (2:ℚ)^w.length*(run w x-run w y)=3^(odds w)*(x-y) := by
  have hx := word_identity w x
  have hy := word_identity w y
  nlinarith

theorem reference_odds (k i j : ℕ) : odds (reference k i j)=k+i+j := by
  have hj : odds (List.replicate j true)=j := by
    simpa only [List.append_nil,odds,Nat.add_zero] using odds_prefix j []
  simp [reference,odds_prefix,odds,hj]
  omega

/-- The actual integer source and the 3-adic budget construct an integer
virtual source at H. No virtual parity or integrality premise is supplied. -/
theorem integer_cut_exists (w : List Bool) (k i j s n b : ℕ)
    (hlen : w.length=k+i+j+2) (hdiv : (3:ℕ)^s ∣ n)
    (hbudget : odds w≤k+i+j+s)
    (hmeet : run w (b:ℚ)=run (reference k i j) (n:ℚ)) :
    ∃ u : ℤ, run w (u:ℚ)=run (reference k i j) 0 ∧
      (3:ℚ)^(odds w)*((b:ℚ)-(u:ℚ))=3^(k+i+j)*(n:ℚ) := by
  have hpow : (3:ℕ)^(odds w) ∣ 3^(k+i+j)*n := by
    obtain ⟨t,ht⟩ := hdiv
    rw [ht,←Nat.mul_assoc,←pow_add]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 hbudget) t
  obtain ⟨z,hz⟩ := hpow
  let u : ℤ := (b:ℤ)-(z:ℤ)
  have hu : (b:ℚ)-(u:ℚ)=(z:ℚ) := by simp [u]
  have hc : (3:ℚ)^(odds w)*((b:ℚ)-(u:ℚ))=3^(k+i+j)*(n:ℚ) := by
    rw [hu]
    exact_mod_cast hz.symm
  refine ⟨u,?_,hc⟩
  have hw := word_difference w (b:ℚ) (u:ℚ)
  have hr := word_difference (reference k i j) (n:ℚ) 0
  rw [hlen,hmeet] at hw
  rw [reference_length,reference_odds,sub_zero] at hr
  have hpos : (0:ℚ)<2^(k+i+j+2) := by positivity
  nlinarith

private theorem profile_lt_three (k i : ℕ) (hk : 2 ≤ k) (hi : 1 ≤ i) :
    profile k i<3 := by
  have hR : (0:ℚ)≤R := by norm_num [R]
  have hR1 : R≤1 := by norm_num [R]
  have hk' := pow_le_pow_of_le_one hR hR1 hk
  have hki : 3≤k+i := by omega
  have hki' := pow_le_pow_of_le_one hR hR1 hki
  norm_num [R] at hk' hki'
  dsimp [profile,R]
  nlinarith

theorem at_least_two_evens (w : List Bool) (k i j : ℕ)
    (hk : 2 ≤ k) (hi : 1 ≤ i) (hlen : w.length=k+i+j+2) (u : ℤ)
    (hmeet : run w (u:ℚ)=run (reference k i j) 0) : 2≤evens w := by
  have hu := reference_clock_integer_cut w k i j hk hi hlen u hmeet
  have he := nine_cleared_word_identity w (k+i+j) (profile k i) (u:ℚ) hlen
    (by rw [hmeet,reference_value])
  have hpos : (0:ℚ)≤weighted (evens w) (exponent w) := by
    unfold weighted
    apply sum_nonneg
    intro t ht
    have hR : (0:ℚ)≤R := by norm_num [R]
    positivity
  have huq : (0:ℚ)≤(u:ℚ) := by exact_mod_cast hu
  have hp := profile_lt_three k i hk hi
  by_contra! hq
  have hcases : evens w=0 ∨ evens w=1 := by omega
  rcases hcases with heven|heven
  · rw [heven] at he hpos
    norm_num at he
    linarith
  · rw [heven] at he hpos
    norm_num at he
    linarith

/-- Equal-clock smaller visitors require more than p+s odd letters.
This is a rational-word theorem and therefore applies in particular to
actual shortcut words, without cycle-only assumptions. -/
theorem equal_clock_odd_obstruction (w : List Bool) (k i j s n b : ℕ)
    (hk : 2 ≤ k) (hi : 1 ≤ i) (hlen : w.length=k+i+j+2)
    (hdiv : (3:ℕ)^s ∣ n) (hbn : b<n)
    (hmeet : run w (b:ℚ)=run (reference k i j) (n:ℚ)) :
    k+i+j+s<odds w := by
  by_contra! hbudget
  obtain ⟨u,hum,huc⟩ := integer_cut_exists w k i j s n b hlen hdiv hbudget hmeet
  have hu := reference_clock_integer_cut w k i j hk hi hlen u hum
  have he := at_least_two_evens w k i j hk hi hlen u hum
  have ha : odds w≤k+i+j := by have := counts w;omega
  have hcoef : (3:ℚ)^(odds w)≤3^(k+i+j) := pow_le_pow_right₀ (by norm_num) ha
  have hbq : (0:ℚ)≤(b:ℚ) := by positivity
  have hbnq : (b:ℚ)<(n:ℚ) := by exact_mod_cast hbn
  have huq : (0:ℚ)≤(u:ℚ) := by exact_mod_cast hu
  have hmul := mul_le_mul_of_nonneg_right hcoef hbq
  have hstrict := mul_lt_mul_of_pos_left hbnq (by positivity : (0:ℚ)<3^(k+i+j))
  have ha0 : (0:ℚ)<3^(odds w) := by positivity
  nlinarith

#print axioms word_difference
#print axioms integer_cut_exists
#print axioms at_least_two_evens
#print axioms equal_clock_odd_obstruction
end
end CollatzConjecture.TwoSeparatedEqualClock


/-! Component TwoSeparatedVirtual; original SHA256 00fc42257e65b2bc38ff53594c1cae297bbfcde1bfdefd42534e1d2744dfec11. Whole body retained. -/

/-! Elementary integer virtual-source bridge for the existing all-clock
two-separated-halving argument. Original mathematics: kolpakovalexander,
c-delort and Ullrich; exact-clock preparation retained from C1.
No native submission, population computation, or global Collatz claim. -/
namespace CollatzConjecture.TwoSeparatedVirtual
open TwoSeparatedIntegerCut TwoSeparatedWordCut TwoSeparatedEqualClock
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def IntegralRun (w : List Bool) (x : ℚ) : Prop :=
  ∀ t ≤ w.length, ∃ z : ℤ, run (w.take t) x = (z:ℚ)

theorem run_append (v w : List Bool) (x : ℚ) :
    run (v++w) x=run w (run v x) := by
  induction v generalizing x with
  | nil => rfl
  | cons b v ih => cases b <;> simp only [List.cons_append,run,ih]

theorem odds_append (v w : List Bool) : odds (v++w)=odds v+odds w := by
  induction v with
  | nil => simp only [List.nil_append,odds,zero_add]
  | cons b v ih =>
    cases b with
    | false => simpa only [List.cons_append,odds] using ih
    | true => simp only [List.cons_append,odds,ih];omega

theorem run_injective (w : List Bool) : Function.Injective (run w) := by
  intro x y h
  have hd := word_difference w x y
  rw [h,sub_self,mul_zero] at hd
  have hp : (0:ℚ)<3^(odds w) := by positivity
  nlinarith

theorem integralRun_initial {w : List Bool} {x : ℚ} (h : IntegralRun w x) :
    ∃ z : ℤ, x=(z:ℚ) := by
  simpa only [List.take_zero,run] using h 0 (Nat.zero_le _)

theorem integralRun_tail {b : Bool} {w : List Bool} {x : ℚ}
    (h : IntegralRun (b::w) x) :
    IntegralRun w (if b then (3*x+1)/2 else x/2) := by
  intro t ht
  obtain ⟨z,hz⟩ := h (t+1) (by simp only [List.length_cons];omega)
  refine ⟨z,?_⟩
  cases b <;> simpa only [List.take_succ_cons,run,Bool.false_eq_true,ite_false,ite_true] using hz

/-- An integral negative input cannot cross zero along an integral prefix.
No virtual rational parity assumption is inserted. -/
theorem nonnegative_of_integralRun {w : List Bool} {x : ℚ}
    (h : IntegralRun w x) (hend : 0≤run w x) : 0≤x := by
  induction w generalizing x with
  | nil => exact hend
  | cons b w ih =>
    have ht := integralRun_tail h
    have he : 0≤(if b then (3*x+1)/2 else x/2) := by
      apply ih ht
      cases b <;> simpa only [run,Bool.false_eq_true,ite_false,ite_true] using hend
    cases b with
    | false => simp only [Bool.false_eq_true,ite_false] at he;linarith
    | true =>
      simp only [ite_true] at he
      obtain ⟨z,hz⟩ := integralRun_initial h
      by_contra! hx
      have hzneg : z<0 := by exact_mod_cast (hz ▸ hx)
      have hzle : z≤-1 := by omega
      have hxle : x≤-1 := by rw [hz];exact_mod_cast hzle
      linarith

/-- If the remaining word has at least H letters, the exact 3-adic budget
is simply divisibility of a natural numerator. Its virtual source is an
integer without any p-adic completion or assumed integrality. -/
theorem integer_virtual_exists (w : List Bool) (k i j s n : ℕ) (b : ℤ)
    (hlen : k+i+j+2≤w.length) (hdiv : (3:ℕ)^s∣n)
    (hbudget : odds w≤k+i+j+s)
    (hmeet : run w (b:ℚ)=run (reference k i j) (n:ℚ)) :
    ∃ u : ℤ, run w (u:ℚ)=run (reference k i j) 0 ∧
      (3:ℚ)^(odds w)*((b:ℚ)-(u:ℚ))=
        3^(k+i+j)*2^(w.length-(k+i+j+2))*(n:ℚ) := by
  have hpow : (3:ℕ)^(odds w)∣3^(k+i+j)*n := by
    obtain ⟨t,ht⟩ := hdiv
    rw [ht,←Nat.mul_assoc,←pow_add]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 hbudget) t
  obtain ⟨z,hz⟩ := hpow
  let u : ℤ := b-(z*2^(w.length-(k+i+j+2)):ℕ)
  have hu : (b:ℚ)-(u:ℚ)=(z:ℚ)*2^(w.length-(k+i+j+2)) := by
    dsimp [u]
    push_cast
    ring
  have hzq : (3:ℚ)^(odds w)*(z:ℚ)=3^(k+i+j)*(n:ℚ) := by
    exact_mod_cast hz.symm
  have hc : (3:ℚ)^(odds w)*((b:ℚ)-(u:ℚ))=
      3^(k+i+j)*2^(w.length-(k+i+j+2))*(n:ℚ) := by
    rw [hu]
    calc
      _ = (3^(odds w)*(z:ℚ))*2^(w.length-(k+i+j+2)) := by ring
      _ = _ := by rw [hzq];ring
  refine ⟨u,?_,hc⟩
  have hw := word_difference w (b:ℚ) (u:ℚ)
  have hr := word_difference (reference k i j) (n:ℚ) 0
  rw [reference_length,reference_odds,sub_zero] at hr
  have htwo : (2:ℚ)^w.length=
      2^(k+i+j+2)*2^(w.length-(k+i+j+2)) := by
    rw [←pow_add,Nat.add_sub_of_le hlen]
  have hphysical : (2:ℚ)^w.length*
      (run w (b:ℚ)-run (reference k i j) 0)=
        3^(k+i+j)*2^(w.length-(k+i+j+2))*(n:ℚ) := by
    rw [htwo,hmeet]
    calc
      _ = 2^(w.length-(k+i+j+2))*
          (2^(k+i+j+2)*(run (reference k i j) (n:ℚ)-run (reference k i j) 0)) := by ring
      _ = _ := by rw [hr];ring
  have hp : (0:ℚ)<2^w.length := by positivity
  rw [hc] at hw
  nlinarith

/-- Every remaining suffix has the same natural three-power budget.
The endpoint equation then constructs the integer virtual state at each
prefix index before the terminal H-letter cut. -/
theorem virtual_prefix_integral (w : List Bool) (k i j s n : ℕ) (b : ℤ)
    (hlen : k+i+j+2≤w.length)
    (hdiv : (3:ℕ)^s∣n) (hbudget : odds w≤k+i+j+s)
    (hphysical : IntegralRun w (b:ℚ))
    (hmeet : run w (b:ℚ)=run (reference k i j) (n:ℚ))
    (u : ℚ) (hvirtual : run w u=run (reference k i j) 0)
    (t : ℕ) (ht : t≤w.length-(k+i+j+2)) :
    ∃ z : ℤ, run (w.take t) u=(z:ℚ) := by
  have hdecomp : w.take t++w.drop t=w := List.take_append_drop t w
  have htlen : t≤w.length := ht.trans (Nat.sub_le _ _)
  obtain ⟨bt,hbt⟩ := hphysical t htlen
  have htail : k+i+j+2≤(w.drop t).length := by
    rw [List.length_drop]
    omega
  have htailbudget : odds (w.drop t)≤k+i+j+s := by
    have hs : odds (w.take t)+odds (w.drop t)=odds w := by
      rw [←odds_append,hdecomp]
    omega
  have htailmeet : run (w.drop t) (bt:ℚ)=run (reference k i j) (n:ℚ) := by
    rw [←hbt,←run_append,hdecomp]
    exact hmeet
  obtain ⟨z,hz,_⟩ := integer_virtual_exists (w.drop t) k i j s n bt
    htail hdiv htailbudget htailmeet
  refine ⟨z,?_⟩
  apply run_injective (w.drop t)
  rw [←run_append,hdecomp,hvirtual]
  exact hz.symm

/-- Long clocks have an integer nonnegative virtual source and a fully
integral prefix through the H-cut. All integrality comes from the physical
integer trajectory plus the stated odd budget, not virtual parity. -/
theorem long_virtual_source (w : List Bool) (k i j s n b : ℕ)
    (hk : 2 ≤ k) (hi : 1 ≤ i) (hlen : k+i+j+2≤w.length)
    (hdiv : (3:ℕ)^s∣n) (hbudget : odds w≤k+i+j+s)
    (hphysical : IntegralRun w (b:ℚ))
    (hmeet : run w (b:ℚ)=run (reference k i j) (n:ℚ)) :
    ∃ u : ℤ, 0≤u ∧ run w (u:ℚ)=run (reference k i j) 0 ∧
      IntegralRun (w.take (w.length-(k+i+j+2))) (u:ℚ) ∧
      (3:ℚ)^(odds w)*((b:ℚ)-(u:ℚ))=
        3^(k+i+j)*2^(w.length-(k+i+j+2))*(n:ℚ) := by
  obtain ⟨u,hu,hcoef⟩ := integer_virtual_exists w k i j s n (b:ℤ)
    hlen hdiv hbudget (by simpa only [Int.cast_natCast] using hmeet)
  let r := w.length-(k+i+j+2)
  have hr : r≤w.length := Nat.sub_le _ _
  have hint : IntegralRun (w.take r) (u:ℚ) := by
    intro t ht
    have htr : t≤r := ht.trans (by simp only [List.length_take];exact Nat.min_le_left _ _)
    obtain ⟨z,hz⟩ := virtual_prefix_integral w k i j s n (b:ℤ) hlen hdiv hbudget
      (by simpa only [Int.cast_natCast] using hphysical)
      (by simpa only [Int.cast_natCast] using hmeet) (u:ℚ) hu t htr
    refine ⟨z,?_⟩
    simpa only [List.take_take,min_eq_left htr] using hz
  obtain ⟨cut,hcut0⟩ := hint r (by
    simp only [List.length_take,min_eq_left hr]
    exact le_rfl)
  have hcut : run (w.take r) (u:ℚ)=(cut:ℚ) := by
    simpa only [List.take_take,min_self] using hcut0
  have htail : (w.drop r).length=k+i+j+2 := by
    rw [List.length_drop]
    dsimp [r]
    omega
  have htailmeet : run (w.drop r) (cut:ℚ)=run (reference k i j) 0 := by
    rw [←hcut,←run_append,List.take_append_drop]
    exact hu
  have hcutpos := reference_clock_integer_cut (w.drop r) k i j hk hi htail cut htailmeet
  have huq : (0:ℚ)≤(u:ℚ) := nonnegative_of_integralRun hint (by
    rw [hcut]
    exact_mod_cast hcutpos)
  refine ⟨u,by exact_mod_cast huq,hu,hint,?_⟩
  simpa only [Int.cast_natCast] using hcoef

#print axioms integer_virtual_exists
#print axioms virtual_prefix_integral
#print axioms long_virtual_source

end
end CollatzConjecture.TwoSeparatedVirtual


/-! Component TwoSeparatedShortVirtual; original SHA256 46078024bb1d67881b32346a6658d51a9af63eca103168e4a9bf671169577898. Whole body retained. -/

/-! Short-clock virtual-source construction by an even prefix at the
reference clock. No virtual parity is assumed. Original all-clock idea:
kolpakovalexander; exact-clock formalization:C1; elementary assembly:C3.
GPT-6.1-Sol. -/
namespace CollatzConjecture.TwoSeparatedShortVirtual
open TwoSeparatedIntegerCut TwoSeparatedWordCut TwoSeparatedEqualClock
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private instance : Fact (Nat.Prime 2) := ⟨by decide⟩

theorem run_even_prefix (d : ℕ) (w : List Bool) (x : ℚ) :
    run (List.replicate d false++w) x=run w (x/2^d) := by
  induction d generalizing x with
  | zero => simp
  | succ d ih =>
    simp only [List.replicate_succ,List.cons_append,run,ih,pow_succ]
    congr 1
    field_simp

theorem odds_even_prefix (d : ℕ) (w : List Bool) :
    odds (List.replicate d false++w)=odds w := by
  induction d with
  | zero => simp
  | succ d ih => simpa only [List.replicate_succ,List.cons_append,odds] using ih

theorem norm_two_pow (d : ℕ) : padicNorm 3 ((2:ℚ)^d)=1 := by
  have h2 : padicNorm 3 (2:ℚ)=1 :=
    padicNorm.padicNorm_of_prime_of_ne (by decide : (3:ℕ)≠2)
  induction d with
  | zero => simp
  | succ d ih => simp only [pow_succ,padicNorm.mul,ih,h2,mul_one]

/-- Padding the REAL incoming source by powers of two gives a genuine
integer H-cut. Dividing the resulting virtual source back preserves sign
and integrality at three; parity before the cut is never asserted. -/
theorem short_virtual_source (w : List Bool) (k i j s n b : ℕ)
    (hk : 2 ≤ k) (hi : 1 ≤ i) (hlen : w.length < k+i+j+2)
    (hdiv : (3:ℕ)^s ∣ n) (hbudget : odds w ≤ k+i+j+s)
    (hmeet : run w (b:ℚ)=run (reference k i j) (n:ℚ)) :
    ∃ u : ℚ,0≤u ∧ padicNorm 3 u≤1 ∧
      run w u=run (reference k i j) 0 := by
  let d := k+i+j+2-w.length
  let v := List.replicate d false++w
  have hvlen : v.length=k+i+j+2 := by
    simp only [v,List.length_append,List.length_replicate]
    dsimp [d]
    omega
  have hvo : odds v=odds w := odds_even_prefix d w
  have hvphys : run v ((2^d*b:ℕ):ℚ)=run (reference k i j) (n:ℚ) := by
    rw [show v=List.replicate d false++w from rfl,run_even_prefix]
    have he : (((2^d*b:ℕ):ℚ)/(2:ℚ)^d)=(b:ℚ) := by
      push_cast
      field_simp
    rwa [he]
  obtain ⟨u,hu,huc⟩ := integer_cut_exists v k i j s n (2^d*b)
    hvlen hdiv (by simpa only [hvo] using hbudget) hvphys
  have hup : 0≤u := reference_clock_integer_cut v k i j hk hi hvlen u hu
  refine ⟨(u:ℚ)/2^d,by positivity,?_,?_⟩
  · rw [padicNorm.div,norm_two_pow,div_one]
    exact padicNorm.of_int (p:=3) u
  · simpa only [v,run_even_prefix] using hu

#print axioms run_even_prefix
#print axioms short_virtual_source
end
end CollatzConjecture.TwoSeparatedShortVirtual


/-! Component TwoSeparatedShortClocks; original SHA256 3f7cbb3c97268b0160fc390cdd82302e115fd393b06d9c8ae886d3309de06bb3. Whole body retained. -/

/-! Short-clock algebra for the two-separated-halving obstruction.
Original argument: kolpakovalexander; c-delort/Ullrich and C1 preparation.
This module is local supporting work on the one held all-clock task.
No virtual parity, cycle, convergence, or finite-census hypothesis is used. -/
namespace CollatzConjecture.TwoSeparatedShortClocks
open Finset TwoSeparatedIntegerCut TwoSeparatedWordCut
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private instance : Fact (Nat.Prime 2) := ⟨by decide⟩

def gain (w : List Bool) : ℚ := 3^(odds w)/2^w.length

theorem norm_pow (x : ℚ) (n : ℕ) :
    padicNorm 3 (x^n)=(padicNorm 3 x)^n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [pow_succ,padicNorm.mul,ih]

theorem norm_two : padicNorm 3 (2:ℚ)=1 :=
  padicNorm.padicNorm_of_prime_of_ne (by decide : (3:ℕ)≠2)

theorem norm_three : padicNorm 3 (3:ℚ)=1/3 := by
  simpa using (padicNorm.padicNorm_p_of_prime (p:=3))

theorem norm_R_pow (n : ℕ) : padicNorm 3 (R^n)=3^n := by
  rw [norm_pow]
  have h : padicNorm 3 R=3 := by
    rw [R,padicNorm.div,norm_two,norm_three]
    norm_num
  rw [h]

theorem norm_one_add_R (k : ℕ) (hk : 0<k) :
    padicNorm 3 (1+R^k)=3^k := by
  have h1 : (1:ℚ)<3^k := by
    simpa using pow_lt_pow_right₀ (by norm_num : (1:ℚ)<3) hk
  rw [padicNorm.add_eq_max_of_ne (by simpa only [padicNorm.one,norm_R_pow] using h1.ne),
    padicNorm.one,norm_R_pow,max_eq_right h1.le]

theorem norm_profile (k i : ℕ) (hk : 0<k) (hi : 0 < i) :
    padicNorm 3 (profile k i)=3^(k+i) := by
  have ha := norm_one_add_R k hk
  have h2 : (3:ℚ)^k<3^(k+i) :=
    pow_lt_pow_right₀ (by norm_num) (by omega)
  have hb : padicNorm 3 (2*R^(k+i))=3^(k+i) := by
    rw [padicNorm.mul,norm_two,norm_R_pow,one_mul]
  unfold profile
  rw [padicNorm.add_eq_max_of_ne (by rw [ha,hb];exact h2.ne),ha,hb,max_eq_right h2.le]

theorem norm_add_one_le {u : ℚ} (hu : padicNorm 3 u≤1) :
    padicNorm 3 (u+1)≤1 :=
  padicNorm.nonarchimedean.trans (max_le hu (by simp))

/-- A large p-adic term cannot cancel against a term of norm at most one.
This is the unique-largest-denominator step of the written proof. -/
theorem large_norm_eq {x y z : ℚ} (hx : 1<padicNorm 3 x)
    (hz : padicNorm 3 z≤1) (he : x=z+y) :
    padicNorm 3 x=padicNorm 3 y := by
  have hle : padicNorm 3 x ≤ max (padicNorm 3 z) (padicNorm 3 y) := by
    rw [he]
    exact padicNorm.nonarchimedean
  have hy : 1<padicNorm 3 y := by
    by_contra! hy
    have hm := max_le hz hy
    linarith
  have hzy : padicNorm 3 z<padicNorm 3 y := lt_of_le_of_lt hz hy
  rw [he,padicNorm.add_eq_max_of_ne hzy.ne,max_eq_right hzy.le]

theorem reference_norm_cancel (k i j : ℕ) (hk : 0<k) (hi : 0 < i) :
    padicNorm 3 (run (reference k i j) 0+1)*(3:ℚ)^j=1 := by
  rw [reference_value,padicNorm.mul,padicNorm.div,norm_pow,norm_pow,
    norm_three,norm_two,one_pow,div_one,norm_profile k i hk hi]
  calc
    (1/3:ℚ)^(k+i+j)*3^(k+i)*3^j=
        (1/3:ℚ)^(k+i+j)*3^(k+i+j) := by rw [pow_add];ring
    _ = ((1/3:ℚ)*3)^(k+i+j) := (mul_pow _ _ _).symm
    _ = 1 := by norm_num

theorem gain_alt (w : List Bool) :
    gain w=(3/2:ℚ)^(odds w)/(2:ℚ)^(evens w) := by
  unfold gain
  rw [←counts w,pow_add,div_mul_eq_div_div,div_pow]

theorem reference_gain (p : ℕ) :
    (3/2:ℚ)^p/4=(3:ℚ)^p/2^(p+2) := by
  rw [div_pow,pow_add]
  norm_num
  ring

theorem two_evens_gain_le (w : List Bool) (p : ℕ)
    (hc : odds w≤p) (hq : 2≤evens w) : gain w≤(3/2:ℚ)^p/4 := by
  rw [gain_alt]
  have hnum : (3/2:ℚ)^(odds w)≤(3/2:ℚ)^p :=
    pow_le_pow_right₀ (by norm_num) hc
  have hden : (4:ℚ)≤2^(evens w) := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) hq
    norm_num at h
    exact h
  apply (div_le_div_iff₀ (by positivity : (0:ℚ)<2^(evens w)) (by norm_num : (0:ℚ)<4)).2
  have hpos : (0:ℚ)≤(3/2:ℚ)^p := by positivity
  nlinarith

theorem weighted_zero (w : List Bool) (hq : evens w=0) :
    weighted (evens w) (exponent w)=0 := by simp [hq,weighted]

theorem weighted_one (w : List Bool) (hq : evens w=1) :
    weighted (evens w) (exponent w)=R^(exponent w 0) := by
  simp [hq,weighted]

theorem no_even_length_le (w : List Bool) (k i j : ℕ) (u : ℚ)
    (hk : 0<k) (hi : 0 < i) (hu : padicNorm 3 u≤1)
    (hq : evens w=0) (hmeet : run w u=run (reference k i j) 0) :
    w.length≤j := by
  have hw := word_identity w u
  have hc : odds w=w.length := by have := counts w;omega
  rw [hq,weighted,range_zero,sum_empty,add_zero,hc,hmeet] at hw
  have hn := congrArg (padicNorm 3) hw
  simp only [padicNorm.mul,norm_pow,norm_two,one_pow,one_mul,norm_three] at hn
  have hj := reference_norm_cancel k i j hk hi
  have hup := norm_add_one_le hu
  have hp : (0:ℚ)<(1/3:ℚ)^w.length := by positivity
  have hm := mul_le_mul_of_nonneg_left hup hp.le
  rw [←hn] at hm
  have hm' := mul_le_mul_of_nonneg_right hm (by positivity : (0:ℚ)≤3^j)
  rw [hj] at hm'
  have hcancel : (1/3:ℚ)^w.length*(3:ℚ)^w.length=1 := by
    rw [←mul_pow]
    norm_num
  have hclear := mul_le_mul_of_nonneg_right hm' (by positivity : (0:ℚ)≤3^w.length)
  have hprod : ((1/3:ℚ)^w.length*3^j)*3^w.length=3^j := by
    nlinarith [hcancel]
  simp only [mul_one] at hclear
  rw [hprod,one_mul] at hclear
  exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℚ)<3)).mp hclear

theorem no_even_gain_le (w : List Bool) (k i j : ℕ) (u : ℚ)
    (hk : 0<k) (hi : 0 < i) (hK : 4≤k+i) (hu : padicNorm 3 u≤1)
    (hq : evens w=0) (hmeet : run w u=run (reference k i j) 0) :
    gain w≤(3/2:ℚ)^(k+i+j)/4 := by
  have hh := no_even_length_le w k i j u hk hi hu hq hmeet
  have hc : odds w≤j := by have := counts w;omega
  have hnum : (3/2:ℚ)^(odds w)≤(3/2:ℚ)^j :=
    pow_le_pow_right₀ (by norm_num) hc
  have hKpow : (81/16:ℚ)≤(3/2:ℚ)^(k+i) := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤3/2) hK
    norm_num at h
    exact h
  have hp : (0:ℚ)<(3/2:ℚ)^j := by positivity
  rw [gain_alt,hq,pow_zero,div_one,show k+i+j=j+(k+i) by omega,pow_add]
  apply (le_div_iff₀ (by norm_num : (0:ℚ)<4)).2
  nlinarith

theorem half_profile_impossible (k i a : ℕ) (u : ℚ)
    (hk : 2≤k) (hi : 1 ≤ i) (hu : padicNorm 3 u≤1)
    (he : u+1=profile k i/2-R^a) : False := by
  have hpn : padicNorm 3 (profile k i/2)=(3:ℚ)^(k+i) := by
    rw [padicNorm.div,norm_profile k i (by omega) (by omega),norm_two,div_one]
  have hp : (1:ℚ)<3^(k+i) := by
    simpa using pow_lt_pow_right₀ (by norm_num : (1:ℚ)<3) (by omega : 0<k+i)
  have haEq := large_norm_eq (by rwa [hpn]) (norm_add_one_le hu)
    (show profile k i/2=(u+1)+R^a by linarith)
  rw [hpn,norm_R_pow] at haEq
  have ha : a=k+i := by
    have h₁ := (pow_le_pow_iff_right₀ (by norm_num : (1:ℚ)<3)).mp haEq.le
    have h₂ := (pow_le_pow_iff_right₀ (by norm_num : (1:ℚ)<3)).mp haEq.ge
    omega
  rw [ha] at he
  have he' : u+1=(1+R^k)/2 := by unfold profile at he;linarith
  have hn : padicNorm 3 (u+1)=(3:ℚ)^k := by
    rw [he',padicNorm.div,norm_one_add_R k (by omega),norm_two,div_one]
  have hup := norm_add_one_le hu
  have hbig : (1:ℚ)<3^k := by
    simpa using pow_lt_pow_right₀ (by norm_num : (1:ℚ)<3) (by omega : 0<k)
  linarith

theorem norm_four : padicNorm 3 (4:ℚ)=1 := by
  rw [show (4:ℚ)=2^2 by norm_num,norm_pow,norm_two]
  norm_num

theorem three_quarter_profile_impossible (k i a : ℕ) (u : ℚ)
    (hk : 2≤k) (hi : 1 ≤ i) (hu : padicNorm 3 u≤1)
    (he : u+1=3*profile k i/4-R^a) : False := by
  have hK : k+i=(k+i-1)+1 := by omega
  have hpn : padicNorm 3 (3*profile k i/4)=(3:ℚ)^(k+i-1) := by
    rw [padicNorm.div,padicNorm.mul,norm_three,norm_profile k i (by omega) (by omega),
      norm_four,div_one]
    have hp : (3:ℚ)^(k+i)=3^(k+i-1)*3 := by
      calc
        (3:ℚ)^(k+i)=3^((k+i-1)+1) := congrArg (fun e => (3:ℚ)^e) hK
        _ = _ := pow_succ _ _
    rw [hp]
    ring
  have hp : (1:ℚ)<3^(k+i-1) := by
    simpa using pow_lt_pow_right₀ (by norm_num : (1:ℚ)<3) (by omega : 0<k+i-1)
  have haEq := large_norm_eq (by rwa [hpn]) (norm_add_one_le hu)
    (show 3*profile k i/4=(u+1)+R^a by linarith)
  rw [hpn,norm_R_pow] at haEq
  have ha : a=k+i-1 := by
    have h₁ := (pow_le_pow_iff_right₀ (by norm_num : (1:ℚ)<3)).mp haEq.le
    have h₂ := (pow_le_pow_iff_right₀ (by norm_num : (1:ℚ)<3)).mp haEq.ge
    omega
  have hcancel : (3:ℚ)/2*R^(k+i)=R^(k+i-1) := by
    have hR : R^(k+i)=R^(k+i-1)*R := by
      calc
        R^(k+i)=R^((k+i-1)+1) := congrArg (fun e => R^e) hK
        _ = _ := pow_succ _ _
    rw [hR]
    norm_num [R]
    ring
  rw [ha] at he
  have he' : u+1=3*(1+R^k)/4 := by unfold profile at he;nlinarith [hcancel]
  have hn : padicNorm 3 (u+1)*3=(3:ℚ)^k := by
    rw [he',padicNorm.div,padicNorm.mul,norm_three,norm_one_add_R k (by omega),norm_four]
    ring
  have hup := norm_add_one_le hu
  have hbig : (9:ℚ)≤3^k := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤3) hk
    norm_num at h
    exact h
  linarith

theorem one_even_half_identity (w : List Bool) (k i j : ℕ) (u : ℚ)
    (hq : evens w=1) (hc : odds w=k+i+j)
    (hmeet : run w u=run (reference k i j) 0) :
    u+1=profile k i/2-R^(exponent w 0) := by
  have h := word_identity w u
  rw [hmeet,reference_value,weighted_one w hq] at h
  have hlen : w.length=k+i+j+1 := by have := counts w;omega
  rw [hlen,hc] at h
  have hf : (2:ℚ)^(k+i+j+1)*
      (3^(k+i+j)/2^(k+i+j+2)*profile k i)=
      3^(k+i+j)*(profile k i/2) := by
    rw [pow_add (2:ℚ) (k+i+j) 1,pow_add (2:ℚ) (k+i+j) 2]
    norm_num
    field_simp
    ring
  rw [hf] at h
  have hh := mul_left_cancel₀ (pow_ne_zero (k+i+j) (by norm_num : (3:ℚ)≠0)) h
  linarith

theorem one_even_three_quarter_identity (w : List Bool) (k i j : ℕ) (u : ℚ)
    (hq : evens w=1) (hc : k+i+j=odds w+1)
    (hmeet : run w u=run (reference k i j) 0) :
    u+1=3*profile k i/4-R^(exponent w 0) := by
  have h := word_identity w u
  rw [hmeet,reference_value,weighted_one w hq] at h
  have hlen : w.length=odds w+1 := by have := counts w;omega
  rw [hlen,hc] at h
  have hf : (2:ℚ)^(odds w+1)*
      (3^(odds w+1)/2^(odds w+1+2)*profile k i)=
      3^(odds w)*(3*profile k i/4) := by
    rw [show odds w+1+2=odds w+3 by omega,
      pow_add (2:ℚ) (odds w) 1,pow_add (2:ℚ) (odds w) 3,pow_succ (3:ℚ)]
    norm_num
    field_simp
    ring
  rw [hf] at h
  have hh := mul_left_cancel₀ (pow_ne_zero (odds w) (by norm_num : (3:ℚ)≠0)) h
  linarith

theorem one_even_gain_le (w : List Bool) (k i j : ℕ) (u : ℚ)
    (hk : 2≤k) (hi : 1 ≤ i) (hu : padicNorm 3 u≤1)
    (hq : evens w=1) (hlen : w.length<k+i+j+2)
    (hmeet : run w u=run (reference k i j) 0) :
    gain w≤(3/2:ℚ)^(k+i+j)/4 := by
  have hc : odds w≤k+i+j := by have := counts w;omega
  by_cases hgap : odds w+2≤k+i+j
  · have hp := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤3/2) hgap
    rw [pow_add (3/2:ℚ) (odds w) 2] at hp
    norm_num at hp
    rw [gain_alt,hq,pow_one]
    apply (div_le_div_iff₀ (by norm_num : (0:ℚ)<2) (by norm_num : (0:ℚ)<4)).2
    have hpos : (0:ℚ)<(3/2:ℚ)^(odds w) := by positivity
    nlinarith
  · have heq : odds w=k+i+j ∨ k+i+j=odds w+1 := by omega
    rcases heq with heq|heq
    · exact (half_profile_impossible k i (exponent w 0) u hk hi hu
        (one_even_half_identity w k i j u hq heq hmeet)).elim
    · exact (three_quarter_profile_impossible k i (exponent w 0) u hk hi hu
        (one_even_three_quarter_identity w k i j u hq heq hmeet)).elim

/-- All shorter incoming clocks have gain at most the reference gain.
The physical/virtual construction supplies the stated integrality at3. -/
theorem short_clock_gain_le (w : List Bool) (k i j : ℕ) (u : ℚ)
    (hk : 2≤k) (hi : 1 ≤ i) (hK : 4≤k+i)
    (hu : padicNorm 3 u≤1) (hlen : w.length<k+i+j+2)
    (hmeet : run w u=run (reference k i j) 0) :
    gain w≤(3:ℚ)^(k+i+j)/2^(k+i+j+2) := by
  rw [←reference_gain]
  by_cases hq0 : evens w=0
  · exact no_even_gain_le w k i j u (by omega) (by omega) hK hu hq0 hmeet
  · by_cases hq1 : evens w=1
    · exact one_even_gain_le w k i j u hk hi hu hq1 hlen hmeet
    · apply two_evens_gain_le w (k+i+j)
      · have := counts w;omega
      · omega

#print axioms short_clock_gain_le
end
end CollatzConjecture.TwoSeparatedShortClocks


/-! Component TwoSeparatedLongGain; original SHA256 926ba4b568c059b73460a662e748fead6d9b547f6c8e770c18bb95569c19e187. Whole body retained. -/

/-!
Long-clock gain exclusion for the existing two-separated-halving argument.
Mathematics: kolpakovalexander, c-delort and Ullrich; exact cut/word preparation
is reused unchanged from C1. This file gives a shorter gain split: the full
weighted word identity forces the nonnegative integer virtual source to zero.
No new Collatz route, coverage assertion, or native verdict is claimed here.
GPT-6.1-Sol.
-/
namespace CollatzConjecture.TwoSeparatedLongGain
open Finset TwoSeparatedIntegerCut TwoSeparatedWordCut TwoSeparatedEqualClock
noncomputable section
set_option maxHeartbeats 3000000

def gain (w : List Bool) : ℚ := 3^(odds w)/2^w.length

def IntegralRun (w : List Bool) (x : ℚ) : Prop :=
  ∀ t ≤ w.length, ∃ z : ℤ, run (w.take t) x = (z:ℚ)

theorem run_append (v w : List Bool) (x : ℚ) :
    run (v++w) x=run w (run v x) := by
  induction v generalizing x with
  | nil => rfl
  | cons b v ih => cases b <;> simp only [List.cons_append,run,ih]

theorem odds_append (v w : List Bool) : odds (v++w)=odds v+odds w := by
  induction v with
  | nil => simp [odds]
  | cons b v ih =>
    cases b with
    | false => simpa only [List.cons_append,odds] using ih
    | true => simp only [List.cons_append,odds,ih]; omega

theorem gain_positive (w : List Bool) : 0<gain w := by unfold gain; positivity

theorem weighted_nonnegative (w : List Bool) :
    0≤weighted (evens w) (exponent w) := by
  unfold weighted
  apply sum_nonneg
  intro t ht
  have hR : (0:ℚ)≤R := by norm_num [R]
  positivity

theorem word_identity_gain (w : List Bool) (x : ℚ) :
    run w x+1=gain w*(x+1+weighted (evens w) (exponent w)) := by
  have h := word_identity w x
  have hp : (2:ℚ)^w.length≠0 := by positivity
  unfold gain
  field_simp
  nlinarith

theorem word_difference_gain (w : List Bool) (x y : ℚ) :
    run w x-run w y=gain w*(x-y) := by
  have h := word_difference w x y
  have hp : (2:ℚ)^w.length≠0 := by positivity
  unfold gain
  field_simp
  nlinarith

theorem gain_reference (k i j : ℕ) :
    gain (reference k i j)=(3:ℚ)^(k+i+j)/2^(k+i+j+2) := by
  simp only [gain,reference_odds,reference_length]

/-- A smaller physical source with a nonnegative virtual source must have
a gain strictly larger than the reference gain. No clock equality is used. -/
theorem gain_strict_of_smaller (w : List Bool) (k i j : ℕ) (b n u : ℚ)
    (hb : 0≤b) (hbn : b<n) (hu : 0≤u)
    (hmeet : run w b=run (reference k i j) n)
    (hvirtual : run w u=run (reference k i j) 0) :
    (3:ℚ)^(k+i+j)/2^(k+i+j+2)<gain w := by
  have hw := word_difference_gain w b u
  have hr := word_difference_gain (reference k i j) n 0
  rw [hmeet,hvirtual] at hw
  rw [gain_reference,sub_zero] at hr
  have he : gain w*(b-u)=((3:ℚ)^(k+i+j)/2^(k+i+j+2))*n := hw.symm.trans hr
  have hg := gain_positive w
  have hgpos : (0:ℚ)<(3:ℚ)^(k+i+j)/2^(k+i+j+2) := by positivity
  by_contra! hn
  have hmul := mul_le_mul_of_nonneg_right hn hb
  have hstrict := mul_lt_mul_of_pos_left hbn hgpos
  have hunon : 0≤gain w*u := mul_nonneg hg.le hu
  nlinarith

theorem profile_lt_two (k i : ℕ) (hk : 2≤k) (hki : 4≤k+i) : profile k i<2 := by
  have hR : (0:ℚ)≤R := by norm_num [R]
  have hR1 : R≤1 := by norm_num [R]
  have hk' := pow_le_pow_of_le_one hR hR1 hk
  have hki' := pow_le_pow_of_le_one hR hR1 hki
  norm_num [R] at hk' hki'
  dsimp [profile,R]
  linarith

theorem integralRun_tail (b : Bool) (w : List Bool) (x : ℚ)
    (h : IntegralRun (b::w) x) :
    IntegralRun w (if b then (3*x+1)/2 else x/2) := by
  intro t ht
  have hw := h (t+1) (by simp only [List.length_cons];omega)
  cases b <;> simpa only [Bool.false_eq_true,ite_false,ite_true,List.take_succ_cons,run] using hw

theorem half_not_integer : ¬∃ z : ℤ, (1/2:ℚ)=(z:ℚ) := by
  rintro ⟨z,hz⟩
  have hq : (2:ℚ)*(z:ℚ)=1 := by linarith
  have hi : (2:ℤ)*z=1 := by exact_mod_cast hq
  omega

theorem integral_zero_prefix (w : List Bool) (h : IntegralRun w 0) :
    run w 0=0 ∧ odds w=0 := by
  induction w with
  | nil => simp [run,odds]
  | cons b w ih =>
    cases b with
    | false =>
      have ht := integralRun_tail false w 0 h
      have ht' : IntegralRun w 0 := by simpa using ht
      simpa [run,odds] using ih ht'
    | true =>
      have hz := h 1 (by simp)
      have hz' : ∃ z:ℤ,(1/2:ℚ)=(z:ℚ) := by
        simpa [run] using hz
      exact (half_not_integer hz').elim

theorem gain_bound_of_counts (w : List Bool) (p H : ℕ)
    (ho : odds w≤p) (hl : H≤w.length) : gain w≤(3:ℚ)^p/2^H := by
  have hnum : (3:ℚ)^(odds w)≤3^p := pow_le_pow_right₀ (by norm_num) ho
  have hden : (2:ℚ)^H≤2^w.length := pow_le_pow_right₀ (by norm_num) hl
  have hpos : (0:ℚ)<2^H := by positivity
  unfold gain
  exact div_le_div₀ (by positivity) hnum hpos hden

/-- The stronger full word identity excludes the virtual source one;
only zero can accompany a gain larger than the reference gain. -/
theorem virtual_source_eq_zero (w : List Bool) (k i j : ℕ)
    (hk : 2≤k) (hki : 4≤k+i) (u : ℤ) (hu : 0≤u)
    (hmeet : run w (u:ℚ)=run (reference k i j) 0)
    (hgain : (3:ℚ)^(k+i+j)/2^(k+i+j+2)<gain w) : u=0 := by
  have hp := profile_lt_two k i hk hki
  have hw := word_identity_gain w (u:ℚ)
  have href := reference_value k i j
  rw [hmeet] at hw
  rw [hw] at href
  have hs := weighted_nonnegative w
  have hgpos : (0:ℚ)<(3:ℚ)^(k+i+j)/2^(k+i+j+2) := by positivity
  have hg := gain_positive w
  by_contra hne
  have hu1 : (1:ℤ)≤u := by omega
  have huq : (1:ℚ)≤(u:ℚ) := by exact_mod_cast hu1
  have hsum : (2:ℚ)≤(u:ℚ)+1+weighted (evens w) (exponent w) := by linarith
  have hprod := mul_le_mul_of_nonneg_left hsum hg.le
  have hrefbound := mul_lt_mul_of_pos_left hp hgpos
  nlinarith

/-- Long incoming clocks cannot beat the reference gain once the odd budget
has supplied an integral, nonnegative virtual source and integral prefix. -/
theorem long_gain_le_reference (pre tail : List Bool) (k i j : ℕ)
    (hk : 2 ≤ k) (hi : 1 ≤ i) (hki : 4 ≤ k+i)
    (hlen : tail.length=k+i+j+2) (u : ℤ) (hu : 0≤u)
    (hint : IntegralRun pre (u:ℚ))
    (hmeet : run (pre++tail) (u:ℚ)=run (reference k i j) 0) :
    gain (pre++tail)≤(3:ℚ)^(k+i+j)/2^(k+i+j+2) := by
  by_contra! hg
  have hu0 := virtual_source_eq_zero (pre++tail) k i j hk hki u hu hmeet hg
  subst u
  simp only [Int.cast_zero] at hint hmeet
  obtain ⟨hp0,hpo⟩ := integral_zero_prefix pre hint
  have hm : run tail (0:ℚ)=run (reference k i j) 0 := by
    simpa only [run_append,hp0] using hmeet
  have hq := at_least_two_evens tail k i j hk hi hlen (0:ℤ) (by simpa using hm)
  have ho : odds (pre++tail)≤k+i+j := by
    have hc := counts tail
    rw [odds_append,hpo]
    omega
  have hl : k+i+j+2≤(pre++tail).length := by simp only [List.length_append,hlen];omega
  exact (not_lt_of_ge (gain_bound_of_counts (pre++tail) (k+i+j) (k+i+j+2) ho hl)) hg

#print axioms virtual_source_eq_zero
#print axioms integral_zero_prefix
#print axioms word_difference_gain
#print axioms gain_strict_of_smaller
#print axioms long_gain_le_reference
end
end CollatzConjecture.TwoSeparatedLongGain


/-! Component TwoSeparatedActualWords; original SHA256 7c54d038af1bbfcd8d1efc0936049a3c112747fffaa1088ff20efaa4619022ee. Whole body retained. -/

/-! Actual natural shortcut trajectories as the exact rational words used
in the two-separated-halving proof. Canonical map/odd-count authors and
kolpakovalexander/c-delort/Ullrich retain credit. No virtual parity is assumed.
GPT-6.1-Sol. -/
namespace CollatzConjecture.TwoSeparatedActualWords
open Function TwoSeparatedWordCut
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

def trace : ℕ → ℕ → List Bool
  | 0, _ => []
  | h+1, n => (if Even n then false else true) :: trace h (shortcutStep n)

theorem trace_length (h n : ℕ) : (trace h n).length=h := by
  induction h generalizing n with
  | zero => rfl
  | succ h ih => simp only [trace,List.length_cons,ih]

theorem step_cast_even {n : ℕ} (he : Even n) :
    (shortcutStep n : ℚ)=(n:ℚ)/2 := by
  have hp : n%2=0 := Nat.even_iff.mp he
  have hs : 2*shortcutStep n=n := by
    simp only [shortcutStep,ite_eq_left he]
    omega
  have hc : (2:ℚ)*(shortcutStep n:ℚ)=(n:ℚ) := by exact_mod_cast hs
  linarith

theorem step_cast_odd {n : ℕ} (he : ¬Even n) :
    (shortcutStep n : ℚ)=(3*(n:ℚ)+1)/2 := by
  have hp : n%2=1 := by rw [Nat.even_iff] at he;omega
  have hs : 2*shortcutStep n=3*n+1 := by
    simp only [shortcutStep,ite_eq_right he]
    omega
  have hc : (2:ℚ)*(shortcutStep n:ℚ)=3*(n:ℚ)+1 := by exact_mod_cast hs
  linarith

theorem run_trace (h n : ℕ) :
    run (trace h n) (n:ℚ)=(shortcutStep^[h] n:ℚ) := by
  induction h generalizing n with
  | zero => rfl
  | succ h ih =>
    by_cases he : Even n
    · simpa only [trace,ite_eq_left he,run,←step_cast_even he,iterate_succ_apply]
        using ih (shortcutStep n)
    · simpa only [trace,ite_eq_right he,run,←step_cast_odd he,iterate_succ_apply]
        using ih (shortcutStep n)

theorem odds_trace (h n : ℕ) : odds (trace h n)=shortcutOddCount h n := by
  induction h generalizing n with
  | zero => rfl
  | succ h ih =>
    by_cases he : Even n <;> simp [trace,odds,shortcutOddCount,he,ih]

theorem trace_take (h t n : ℕ) (ht : t≤h) :
    (trace h n).take t=trace t n := by
  induction t generalizing h n with
  | zero => simp [trace]
  | succ t ih =>
    cases h with
    | zero => omega
    | succ h =>
      simp only [trace,List.take_succ_cons]
      rw [ih h (shortcutStep n) (by omega)]

theorem trace_prefix_integral (h n t : ℕ) (ht : t≤(trace h n).length) :
    ∃ z : ℤ, run ((trace h n).take t) (n:ℚ)=(z:ℚ) := by
  have hth : t≤h := by rwa [trace_length] at ht
  refine ⟨(shortcutStep^[t] n:ℤ),?_⟩
  rw [trace_take h t n hth,run_trace]
  norm_cast

#print axioms run_trace
#print axioms odds_trace
#print axioms trace_prefix_integral
end
end CollatzConjecture.TwoSeparatedActualWords


/-! Component TwoSeparatedAllClocks; original SHA256 2c1c961b03378b12dffa506b599615399fab0c7208cc0ed8c775ddeae77811ae. Whole body retained. -/

/-!
All incoming clocks for the two-separated-halving obstruction.
Original argument:kolpakovalexander, with c-delort/Ullrich context.
The C1 integer/word/exact-clock modules are reused unchanged. C3's team
uses direct natural divisibility for virtual states and a shifted-identity
zero-source simplification. No finite computation or global Collatz
hypothesis enters the theorem. GPT-6.1-Sol.
-/
namespace CollatzConjecture.TwoSeparatedAllClocks
open Function TwoSeparatedWordCut TwoSeparatedActualWords
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

/-- An actual integral incoming trajectory, at ANY clock, needs more than
p+s odd letters to reach this reference endpoint from a smaller start.
Only the stated finite reference word has two separated even letters;
the incoming word has unrestricted length and parity pattern. -/
theorem integral_word_odd_obstruction (w : List Bool) (k i j s n b : ℕ)
    (hk : 2 ≤ k) (hi : 1 ≤ i) (hki : 4 ≤ k+i)
    (hdiv : (3:ℕ)^s ∣ n) (hbn : b < n)
    (hphysical : TwoSeparatedVirtual.IntegralRun w (b:ℚ))
    (hmeet : run w (b:ℚ)=run (reference k i j) (n:ℚ)) :
    k+i+j+s < odds w := by
  by_contra! hbudget
  by_cases hshort : w.length < k+i+j+2
  · obtain ⟨u,hu,hnorm,hvirtual⟩ := TwoSeparatedShortVirtual.short_virtual_source
      w k i j s n b hk hi hshort hdiv hbudget hmeet
    have hg := TwoSeparatedLongGain.gain_strict_of_smaller w k i j
      (b:ℚ) (n:ℚ) u (by positivity) (by exact_mod_cast hbn) hu hmeet hvirtual
    have hl := TwoSeparatedShortClocks.short_clock_gain_le w k i j u
      hk hi hki hnorm hshort hvirtual
    have hl' : TwoSeparatedLongGain.gain w ≤
        (3:ℚ)^(k+i+j)/2^(k+i+j+2) := hl
    exact (not_lt_of_ge hl') hg
  · have hlong : k+i+j+2 ≤ w.length := by omega
    obtain ⟨u,hu,hvirtual,hint,_hcoef⟩ := TwoSeparatedVirtual.long_virtual_source
      w k i j s n b hk hi hlong hdiv hbudget hphysical hmeet
    let r := w.length-(k+i+j+2)
    have htail : (w.drop r).length=k+i+j+2 := by
      rw [List.length_drop]
      dsimp [r]
      omega
    have hpre : TwoSeparatedLongGain.IntegralRun (w.take r) (u:ℚ) := hint
    have hv : run (w.take r++w.drop r) (u:ℚ)=run (reference k i j) 0 := by
      rwa [List.take_append_drop]
    have hl := TwoSeparatedLongGain.long_gain_le_reference (w.take r) (w.drop r)
      k i j hk hi hki htail u hu hpre hv
    have hl' : TwoSeparatedLongGain.gain w ≤
        (3:ℚ)^(k+i+j)/2^(k+i+j+2) := by
      simpa only [List.take_append_drop] using hl
    have hg := TwoSeparatedLongGain.gain_strict_of_smaller w k i j
      (b:ℚ) (n:ℚ) (u:ℚ) (by positivity) (by exact_mod_cast hbn)
      (by exact_mod_cast hu) hmeet hvirtual
    exact (not_lt_of_ge hl') hg

/-- The actual shortcut statement requested by the shared research task.
The outgoing-word condition is actual parity-trace equality. The incoming
clock h is unrestricted, and its odd count is the canonical project count.
No cycle, range, convergence, no-merger or supplied integrality premise. -/
theorem shortcut_all_clock_odd_obstruction (k i j s n b h : ℕ)
    (hk : 2 ≤ k) (hi : 1 ≤ i) (hki : 4 ≤ k+i)
    (hdiv : (3:ℕ)^s ∣ n) (hbn : b < n)
    (hword : trace (k+i+j+2) n=reference k i j)
    (hmeet : shortcutStep^[h] b=shortcutStep^[k+i+j+2] n) :
    k+i+j+s < shortcutOddCount h b := by
  have hint : TwoSeparatedVirtual.IntegralRun (trace h b) (b:ℚ) := by
    intro t ht
    exact trace_prefix_integral h b t ht
  have hm : run (trace h b) (b:ℚ)=run (reference k i j) (n:ℚ) := by
    calc
      _ = (shortcutStep^[h] b:ℚ) := run_trace h b
      _ = (shortcutStep^[k+i+j+2] n:ℚ) := by exact_mod_cast hmeet
      _ = _ := by rw [←hword,run_trace]
  have ho := integral_word_odd_obstruction (trace h b) k i j s n b
    hk hi hki hdiv hbn hint hm
  simpa only [odds_trace] using ho

/-- The bound is attained one odd letter later by the existing control. -/
theorem sharpness_59_39 :
    trace 6 59=reference 2 2 0 ∧ shortcutStep^[7] 39=shortcutStep^[6] 59 ∧
    shortcutOddCount 7 39=5 ∧ 39<59 := by decide +kernel

/-- Removing k+i>=4 would be false; this is the recorded boundary case. -/
theorem excluded_boundary_2187 :
    trace 5 2187=reference 2 1 0 ∧ shortcutStep^[5] 2187=1846 ∧
    1846<2187 ∧ shortcutOddCount 0 1846=0 := by decide +kernel

#print axioms integral_word_odd_obstruction
#print axioms shortcut_all_clock_odd_obstruction
#print axioms sharpness_59_39
#print axioms excluded_boundary_2187
end
end CollatzConjecture.TwoSeparatedAllClocks


/-! Strengthened positive-three-depth result: same all-clock hypotheses, s>=1 implies p+s+1<incoming odd count. Original packet remains unchanged. -/

/-! Added component TwoSeparatedOneDeficit; raw source SHA256 f9e6af8eac702740defab8b321f3df9faf4d87321a8fb1142b784ed5e8ef6875. -/

/-!
One-deficit strengthening of the same two-separated-halving obstruction.
The completed original modules remain unchanged. The gain argument below
allows one initial inverse odd letter before the integral virtual prefix.
It is supporting local mathematics, not a native or global Collatz claim.
Original obstruction/cut credit: kolpakovalexander, c-delort, Ullrich and C1.
GPT-6.1-Sol.
-/
namespace CollatzConjecture.TwoSeparatedOneDeficit
open Finset TwoSeparatedIntegerCut TwoSeparatedWordCut TwoSeparatedEqualClock
open TwoSeparatedLongGain
noncomputable section
set_option maxHeartbeats 3000000

theorem gain_true (w : List Bool) : gain (true::w)=(3/2:ℚ)*gain w := by
  simp only [gain,odds,List.length_cons,pow_succ]
  field_simp

theorem gain_false (w : List Bool) : gain (false::w)=(1/2:ℚ)*gain w := by
  simp only [gain,odds,List.length_cons,pow_succ]
  field_simp

theorem gain_append (v w : List Bool) : gain (v++w)=gain v*gain w := by
  simp only [gain,odds_append,List.length_append,pow_add]
  ring

theorem odd_half_not_integer (a : ℤ) (ha : a%2=1) :
    ¬∃ z : ℤ, (a:ℚ)/2=(z:ℚ) := by
  rintro ⟨z,hz⟩
  have hq : (2:ℚ)*(z:ℚ)=(a:ℚ) := by linarith
  have hi : (2:ℤ)*z=a := by exact_mod_cast hq
  omega

/-- Simultaneous bounds retain the state dependence needed at O(1)=2
and E(2)=1; a single bound of3/2 would not close the induction. -/
theorem integral_small_prefix (w : List Bool) :
    (IntegralRun w 1 → (run w 1=1 ∨ run w 1=2) ∧ gain w≤3/2) ∧
    (IntegralRun w 2 → (run w 2=1 ∨ run w 2=2) ∧ gain w≤1) := by
  induction w with
  | nil => norm_num [run,gain,odds]
  | cons b w ih =>
    cases b with
    | false =>
      constructor
      · intro h
        have hz := h 1 (by simp)
        have hz' : ∃ z:ℤ,(1/2:ℚ)=(z:ℚ) := by simpa [run] using hz
        exact (half_not_integer hz').elim
      · intro h
        have ht : IntegralRun w 1 := by simpa using integralRun_tail false w 2 h
        obtain ⟨he,hg⟩ := ih.1 ht
        refine ⟨by simpa [run] using he,?_⟩
        rw [gain_false]
        linarith
    | true =>
      constructor
      · intro h
        have ht := integralRun_tail true w 1 h
        norm_num at ht
        obtain ⟨he,hg⟩ := ih.2 ht
        refine ⟨by simpa only [run,show (3*(1:ℚ)+1)/2=2 by norm_num] using he,?_⟩
        rw [gain_true]
        linarith
      · intro h
        have hz := h 1 (by simp)
        have hz' : ∃ z:ℤ,(7/2:ℚ)=(z:ℚ) := by norm_num [run] at hz;exact hz
        exact (odd_half_not_integer 7 (by decide) hz').elim

theorem integral_one_prefix (w : List Bool) (h : IntegralRun w 1) :
    (run w 1=1 ∨ run w 1=2) ∧ gain w≤3/2 :=
  (integral_small_prefix w).1 h

theorem source_lt_one (w : List Bool) (k i j : ℕ)
    (hk : 2≤k) (hki : 4≤k+i) (u : ℚ)
    (hmeet : run w u=run (reference k i j) 0)
    (hgain : (3:ℚ)^(k+i+j)/2^(k+i+j+2)<gain w) : u<1 := by
  have hp := profile_lt_two k i hk hki
  have hw := word_identity_gain w u
  have href := reference_value k i j
  rw [hmeet] at hw
  rw [hw] at href
  have hs := weighted_nonnegative w
  have hgpos : (0:ℚ)<(3:ℚ)^(k+i+j)/2^(k+i+j+2) := by positivity
  have hg := gain_positive w
  by_contra! hu
  have hsum : (2:ℚ)≤u+1+weighted (evens w) (exponent w) := by linarith
  have hprod := mul_le_mul_of_nonneg_left hsum hg.le
  have hrefbound := mul_lt_mul_of_pos_left hp hgpos
  nlinarith

theorem reference_suffix_three_evens (tail : List Bool) (k i j : ℕ)
    (hk : 2≤k) (hi : 1 ≤ i) (hki : 4≤k+i)
    (hlen : tail.length=k+i+j+2) (z : ℤ) (hz : 1≤z)
    (hmeet : run tail (z:ℚ)=run (reference k i j) 0) : 3≤evens tail := by
  have hq := at_least_two_evens tail k i j hk hi hlen z hmeet
  have hP := profile_lt_two k i hk hki
  by_contra! hn
  have heq : evens tail=2 := by omega
  have he := nine_cleared_word_identity tail (k+i+j) (profile k i) (z:ℚ) hlen
    (by rw [hmeet,reference_value])
  rw [heq] at he
  norm_num at he
  have hs := weighted_nonnegative tail
  have hzq : (1:ℚ)≤(z:ℚ) := by exact_mod_cast hz
  rw [heq] at hs
  nlinarith

theorem suffix_gain_le_third (tail : List Bool) (p : ℕ)
    (hp : 1≤p) (hlen : tail.length=p+2) (hq : 3≤evens tail) :
    gain tail≤((3:ℚ)^p/2^(p+2))/3 := by
  have hc := counts tail
  have ho : odds tail≤p-1 := by omega
  have hb := gain_bound_of_counts tail (p-1) (p+2) ho (by omega)
  have he : (3:ℚ)^(p-1)/2^(p+2)=((3:ℚ)^p/2^(p+2))/3 := by
    have he' : (3:ℚ)^p=3^(p-1)*3 := by
      have hp' : p=(p-1)+1 := by omega
      calc
        _ = (3:ℚ)^((p-1)+1) := congrArg (fun n:ℕ => (3:ℚ)^n) hp'
        _ = _ := by rw [pow_succ]
    rw [he']
    field_simp
  rwa [he] at hb

/-- If one initial inverse odd letter precedes an integral virtual tail,
any incoming word beating the reference gain uses at most p+1 odd letters.
This is the new long-tail step for the one-deficit budget strengthening. -/
theorem one_deficit_long_tail (pre tail : List Bool) (k i j : ℕ)
    (hk : 2≤k) (hi : 1 ≤ i) (hki : 4≤k+i)
    (hlen : tail.length=k+i+j+2) (v : ℤ) (hv : 0≤v)
    (hint : IntegralRun pre (v:ℚ))
    (hmeet : run (true::(pre++tail)) ((2*(v:ℚ)-1)/3)=run (reference k i j) 0)
    (hgain : (3:ℚ)^(k+i+j)/2^(k+i+j+2)<gain (true::(pre++tail))) :
    odds (true::(pre++tail))≤k+i+j+1 := by
  have hsmall := source_lt_one (true::(pre++tail)) k i j hk hki ((2*(v:ℚ)-1)/3) hmeet hgain
  have hvq : (v:ℚ)<2 := by linarith
  have hvi : v<2 := by exact_mod_cast hvq
  have hcases : v=0 ∨ v=1 := by omega
  have htail : run tail (run pre (v:ℚ))=run (reference k i j) 0 := by
    simpa only [run,show (3*((2*(v:ℚ)-1)/3)+1)/2=(v:ℚ) by ring,run_append] using hmeet
  rcases hcases with hv0|hv1
  · subst v
    simp only [Int.cast_zero] at hint htail
    obtain ⟨hp0,hpo⟩ := integral_zero_prefix pre hint
    rw [hp0] at htail
    have hq := at_least_two_evens tail k i j hk hi hlen (0:ℤ) (by simpa using htail)
    have hc := counts tail
    rw [odds,odds_append,hpo]
    omega
  · subst v
    simp only [Int.cast_one] at hint htail
    obtain ⟨he,hgpre⟩ := integral_one_prefix pre hint
    have hq : 3≤evens tail := by
      rcases he with he1|he2
      · rw [he1] at htail
        exact reference_suffix_three_evens tail k i j hk hi hki hlen 1 (by norm_num) (by simpa using htail)
      · rw [he2] at htail
        exact reference_suffix_three_evens tail k i j hk hi hki hlen 2 (by norm_num) (by simpa using htail)
    have hgtail := suffix_gain_le_third tail (k+i+j) (by omega) hlen hq
    have hgp := gain_positive pre
    have hgt := gain_positive tail
    have hg : (0:ℚ)<(3:ℚ)^(k+i+j)/2^(k+i+j+2) := by positivity
    rw [gain_true,gain_append] at hgain
    have hprod := mul_le_mul hgpre hgtail hgt.le (by norm_num : (0:ℚ)≤3/2)
    nlinarith

#print axioms integral_one_prefix
#print axioms source_lt_one
#print axioms reference_suffix_three_evens
#print axioms one_deficit_long_tail
end
end CollatzConjecture.TwoSeparatedOneDeficit


/-! Added component TwoSeparatedDivisibleThree; raw source SHA256 42ac2b25341a3b323aae8b284bce4492463b3f20f41c69d524861d835b0ceaea. -/

/-! Candidate strengthening: a positive three-adic source depth costs one
more incoming odd departure than the original all-clock obstruction.
This file extends the same task; no earlier source is changed.
Original two-cut mathematics is credited in the imported modules.
GPT-6.1-Sol. -/
namespace CollatzConjecture.TwoSeparatedDivisibleThree
open Function TwoSeparatedWordCut TwoSeparatedActualWords
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem gain_strict_of_one_deficit (w : List Bool) (k i j : ℕ) (b n u : ℚ)
    (hn : 0 ≤ n) (hgap : b+1 ≤ n) (hu : -(1/3:ℚ) ≤ u)
    (hphysical : run w b=run (reference k i j) n)
    (hvirtual : run w u=run (reference k i j) 0) :
    (3:ℚ)^(k+i+j)/2^(k+i+j+2) < TwoSeparatedLongGain.gain w := by
  have hw := TwoSeparatedLongGain.word_difference_gain w b u
  have hr := TwoSeparatedLongGain.word_difference_gain (reference k i j) n 0
  rw [hphysical,hvirtual] at hw
  rw [TwoSeparatedLongGain.gain_reference,sub_zero] at hr
  have he : TwoSeparatedLongGain.gain w*(b-u)=
      ((3:ℚ)^(k+i+j)/2^(k+i+j+2))*n := hw.symm.trans hr
  have hdiff : b-u < n := by linarith
  have hg := TwoSeparatedLongGain.gain_positive w
  by_contra! hle
  have hmul := mul_le_mul_of_nonneg_right hle hn
  have hstrict := mul_lt_mul_of_pos_left hdiff hg
  nlinarith

theorem short_high_odd_impossible (w : List Bool) (p : ℕ)
    (hlen : w.length < p+2) (ho : p+1 ≤ odds w)
    (hg : TwoSeparatedShortClocks.gain w ≤ (3:ℚ)^p/2^(p+2)) : False := by
  have hcount := counts w
  have hl : w.length=p+1 := by omega
  have ha : odds w=p+1 := by omega
  have he : TwoSeparatedShortClocks.gain w=6*((3:ℚ)^p/2^(p+2)) := by
    unfold TwoSeparatedShortClocks.gain
    rw [hl,ha,pow_succ (3:ℚ),pow_add (2:ℚ) p 1,pow_add (2:ℚ) p 2]
    norm_num
    field_simp; ring
  rw [he] at hg
  have hp : (0:ℚ)<(3:ℚ)^p/2^(p+2) := by positivity
  nlinarith

theorem trace_meeting (k i j n b h : ℕ)
    (hword : trace (k+i+j+2) n=reference k i j)
    (hmeet : shortcutStep^[h] b=shortcutStep^[k+i+j+2] n) :
    run (trace h b) (b:ℚ)=run (reference k i j) (n:ℚ) := by
  calc
    _ = (shortcutStep^[h] b:ℚ) := run_trace h b
    _ = (shortcutStep^[k+i+j+2] n:ℚ) := by exact_mod_cast hmeet
    _ = _ := by rw [←hword,run_trace]

/-- A positive source three-depth excludes also the first odd count beyond
the earlier p+s barrier. Both clocks and incoming parity words are free. -/
theorem strengthened_odd_obstruction (k i j s n : ℕ)
    (hk : 2 ≤ k) (hi : 1 ≤ i) (hki : 4 ≤ k+i) (hs : 1 ≤ s)
    (hdiv : (3:ℕ)^s ∣ n)
    (hword : trace (k+i+j+2) n=reference k i j)
    (h b : ℕ) (hbn : b < n)
    (hmeet : shortcutStep^[h] b=shortcutStep^[k+i+j+2] n) :
    k+i+j+s+1 < shortcutOddCount h b := by
  induction h generalizing b with
  | zero =>
    have hb := TwoSeparatedAllClocks.shortcut_all_clock_odd_obstruction
      k i j s n b 0 hk hi hki hdiv hbn hword hmeet
    simp only [shortcutOddCount] at hb
    omega
  | succ h ih =>
    have htailmeet : shortcutStep^[h] (shortcutStep b)=shortcutStep^[k+i+j+2] n := by
      simpa only [iterate_succ_apply] using hmeet
    by_cases he : Even b
    · have hbn' : shortcutStep b < n := by
        simp only [shortcutStep,ite_eq_left he]
        exact lt_of_le_of_lt (Nat.div_le_self b 2) hbn
      have hb := ih (shortcutStep b) hbn' htailmeet
      simpa only [shortcutOddCount,ite_eq_left he,Nat.add_zero] using hb
    · have hbase := TwoSeparatedAllClocks.shortcut_all_clock_odd_obstruction
        k i j s n b (h+1) hk hi hki hdiv hbn hword hmeet
      by_contra! hbound
      have hceq : shortcutOddCount (h+1) b=k+i+j+s+1 := by omega
      have htc : shortcutOddCount h (shortcutStep b)=k+i+j+s := by
        simp only [shortcutOddCount,ite_eq_right he] at hceq
        omega
      let w := trace h (shortcutStep b)
      have ho : odds w=k+i+j+s := by simp only [w,odds_trace,htc]
      have hphys : run w (shortcutStep b:ℚ)=run (reference k i j) (n:ℚ) :=
        trace_meeting k i j n (shortcutStep b) h hword htailmeet
      have hint : TwoSeparatedVirtual.IntegralRun w (shortcutStep b:ℚ) := by
        intro t ht
        exact trace_prefix_integral h (shortcutStep b) t ht
      by_cases hshort : w.length < k+i+j+2
      · obtain ⟨v,_hv,hvnorm,hvmeet⟩ := TwoSeparatedShortVirtual.short_virtual_source
          w k i j s n (shortcutStep b) hk hi hshort hdiv (by omega) hphys
        have hg := TwoSeparatedShortClocks.short_clock_gain_le w k i j v
          hk hi hki hvnorm hshort hvmeet
        exact short_high_odd_impossible w (k+i+j) hshort (by omega) hg
      · have hlong : k+i+j+2 ≤ w.length := by omega
        obtain ⟨v,hv,hvmeet,hvint,_⟩ := TwoSeparatedVirtual.long_virtual_source
          w k i j s n (shortcutStep b) hk hi hlong hdiv (by omega) hint hphys
        let u : ℚ := (2*(v:ℚ)-1)/3
        have huv : (3*u+1)/2=(v:ℚ) := by dsimp [u];ring
        have hvirt : run (true::w) u=run (reference k i j) 0 := by
          simp only [run,huv]
          exact hvmeet
        have htrace : trace (h+1) b=true::w := by simp only [trace,ite_eq_right he,w]
        have hwphys : run (true::w) (b:ℚ)=run (reference k i j) (n:ℚ) := by
          rw [←htrace]
          exact trace_meeting k i j n b (h+1) hword hmeet
        have hu : -(1/3:ℚ) ≤ u := by
          have hvq : (0:ℚ) ≤ (v:ℚ) := by exact_mod_cast hv
          dsimp [u]
          linarith
        have hgain := gain_strict_of_one_deficit (true::w) k i j (b:ℚ) (n:ℚ) u
          (by positivity) (by exact_mod_cast Nat.succ_le_of_lt hbn) hu hwphys hvirt
        let r := w.length-(k+i+j+2)
        have hlen : (w.drop r).length=k+i+j+2 := by
          rw [List.length_drop]
          dsimp [r]
          omega
        have hip : TwoSeparatedLongGain.IntegralRun (w.take r) (v:ℚ) := hvint
        have hvm : run (true::(w.take r++w.drop r)) ((2*(v:ℚ)-1)/3)=
            run (reference k i j) 0 := by
          simpa only [List.take_append_drop] using hvirt
        have hgg : (3:ℚ)^(k+i+j)/2^(k+i+j+2) <
            TwoSeparatedLongGain.gain (true::(w.take r++w.drop r)) := by
          simpa only [List.take_append_drop] using hgain
        have hz := TwoSeparatedOneDeficit.one_deficit_long_tail (w.take r) (w.drop r)
          k i j hk hi hki hlen v hv hip hvm hgg
        simp only [List.take_append_drop,odds] at hz
        omega

#print axioms gain_strict_of_one_deficit
#print axioms short_high_odd_impossible
#print axioms strengthened_odd_obstruction
end
end CollatzConjecture.TwoSeparatedDivisibleThree
