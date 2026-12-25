import Collatz.Community.Ledger.SymbolicAffineFairBits
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace CollatzConjecture.SymbolicAffinePotential
open SymbolicAffineFairBits
noncomputable section
set_option maxHeartbeats 5000000

def carry (s : State) : ℝ := (s.2:ℝ)/(3:ℝ)^s.1
def V (s : State) : ℝ := Real.sqrt |carry s|
def alpha : ℝ := 91/128
def beta : ℝ := 157/128
def rho : ℝ := 31/32

theorem V_nonneg (s : State) : 0≤V s := Real.sqrt_nonneg _

private theorem half_cast (e : ℤ) (he : e%2=0) : ((e/2:ℤ):ℝ)=(e:ℝ)/2 := by
  have h : 2*(e/2)=e := by omega
  have h' : (2:ℝ)*((e/2:ℤ):ℝ)=(e:ℝ) := by exact_mod_cast h
  linarith

private theorem sqrt_upper {x r : ℝ} (hx : 0≤x) (hr : 0≤r) (hs : x≤r^2) :
    Real.sqrt x≤r := by
  by_contra! h
  have hh := mul_pos (sub_pos.mpr h) (show 0<Real.sqrt x+r by linarith [Real.sqrt_nonneg x])
  nlinarith [Real.sq_sqrt hx]

private theorem sqrt_sum_bound (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
    Real.sqrt (x+y)≤Real.sqrt x+Real.sqrt y := by
  apply sqrt_upper (add_nonneg hx hy) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  nlinarith [Real.sq_sqrt hx,Real.sq_sqrt hy,mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

private theorem bound (x a k r : ℝ) (hr : 0≤r) (ha : |a|≤r^2) (hk : |k|≤1) :
    Real.sqrt |a*x+k|≤r*Real.sqrt |x|+1 := by
  have h := abs_add_le (a*x) k
  rw [abs_mul] at h
  have hm := mul_le_mul_of_nonneg_right ha (abs_nonneg x)
  calc
    _ ≤ Real.sqrt (|a| * |x|+|k|) := Real.sqrt_le_sqrt h
    _ ≤ Real.sqrt (|a| * |x|)+Real.sqrt |k| :=
      sqrt_sum_bound _ _ (mul_nonneg (abs_nonneg a) (abs_nonneg x)) (abs_nonneg k)
    _ ≤ _ := by
      rw [Real.sqrt_mul (abs_nonneg a)]
      have h1 := mul_le_mul_of_nonneg_right (sqrt_upper (abs_nonneg a) hr ha) (Real.sqrt_nonneg |x|)
      have h2 := sqrt_upper (abs_nonneg k) (show (0:ℝ)≤1 by norm_num)
        (by simpa using hk)
      linarith

open private odd_pow from Collatz.Community.Ledger.SymbolicAffineMerger

/-- Exact normalized carry on simultaneous even ticks. -/
theorem carry_EE (q : ℕ) (e : ℤ) (he : e%2=0) :
    carry (next (q,e) false)=carry (q,e)/2 := by
  simp only [next,Prod.snd,Prod.fst,he,if_true,Bool.false_eq_true,if_false,carry]
  rw [half_cast e he]
  ring

/-- Exact normalized carry on simultaneous odd ticks. -/
theorem carry_OO (q : ℕ) (e : ℤ) (he : e%2=0) :
    carry (next (q,e) true)=(3/2:ℝ)*carry (q,e)+(1/(3:ℝ)^q-1)/2 := by
  have hpar := odd_pow q
  have h : (3*e+1-(3:ℤ)^q)%2=0 := by omega
  simp only [next,Prod.snd,Prod.fst,he,if_true,carry]
  rw [half_cast _ h]
  push_cast
  have hp : (3:ℝ)^q≠0 := by positivity
  field_simp
  <;> ring

/-- Exact upward jump from the even base, odd crossed arm. -/
theorem carry_EO (q : ℕ) (e : ℤ) (he : e%2=1) :
    carry (next (q,e) false)=carry (q,e)/2+1/(2*(3:ℝ)^(q+1)) := by
  have h : (3*e+1)%2=0 := by omega
  simp only [next,Prod.snd,Prod.fst,he,one_ne_zero,if_false,Bool.false_eq_true,carry]
  rw [half_cast _ h]
  push_cast
  rw [pow_succ]
  have hp : (3:ℝ)^q≠0 := by positivity
  field_simp
  <;> ring

/-- Exact downward jump from the odd base, even crossed arm. -/
theorem carry_OE (q : ℕ) (e : ℤ) (he : e%2=1) :
    carry (next (q+1,e) true)=(3/2:ℝ)*carry (q+1,e)-1/2 := by
  have hpar := odd_pow q
  have h : (e-(3:ℤ)^q)%2=0 := by omega
  simp only [next,Prod.snd,Prod.fst,he,one_ne_zero,if_false,if_true,Nat.succ_ne_zero,
    Nat.add_sub_cancel,carry]
  rw [half_cast _ h]
  push_cast
  rw [pow_succ]
  have hp : (3:ℝ)^q≠0 := by positivity
  field_simp
  <;> ring

/-- At exponent zero the odd/even jump swaps the arms. -/
theorem carry_swap (e : ℤ) (he : e%2=1) :
    carry (next (0,e) true)= -carry (0,e)/2+1/6 := by
  have h : (1-3*e)%2=0 := by omega
  simp only [next,Prod.snd,Prod.fst,he,one_ne_zero,if_false,if_true,carry,pow_zero,pow_one,div_one]
  rw [half_cast _ h]
  push_cast
  ring

/-- All even-base choices obey the normalized square-root drift
with the rational upper bound alpha≥sqrt(1/2). -/
theorem even_bit (s : State) : V (next s false)≤alpha*V s+1 := by
  rcases s with ⟨q,e⟩
  unfold V
  by_cases he : e%2=0
  · rw [carry_EE q e he,show carry (q,e)/2=(1/2:ℝ)*carry (q,e)+0 by ring]
    exact bound _ _ _ _ (by norm_num [alpha]) (by norm_num [alpha]) (by norm_num)
  · have ho : e%2=1 := by omega
    rw [carry_EO q e ho,show carry (q,e)/2=(1/2:ℝ)*carry (q,e) by ring]
    apply bound _ _ _ _ (by norm_num [alpha]) (by norm_num [alpha])
    have hp : (1:ℝ)≤3^(q+1) := by exact one_le_pow₀ (by norm_num)
    have hpos : 0<(2:ℝ)*3^(q+1) := by positivity
    rw [abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ hpos).2
    linarith

/-- The swapped jump has the same alpha bound, not beta. -/
theorem swap_bit (e : ℤ) (he : e%2=1) :
    V (next (0,e) true)≤alpha*V (0,e)+1 := by
  unfold V
  rw [carry_swap e he,show -carry (0,e)/2=(-1/2:ℝ)*carry (0,e) by ring]
  exact bound _ _ _ _ (by norm_num [alpha]) (by norm_num [alpha]) (by norm_num)

theorem odd_bit (s : State) : V (next s true)≤beta*V s+1 := by
  rcases s with ⟨q,e⟩
  by_cases he : e%2=0
  · unfold V
    rw [carry_OO q e he]
    apply bound _ _ _ _ (by norm_num [beta]) (by norm_num [beta])
    have hp : (1:ℝ)≤3^q := one_le_pow₀ (by norm_num)
    have hpos : 0<(3:ℝ)^q := by positivity
    have hlo : 0≤1/(3:ℝ)^q := by positivity
    have hhi : 1/(3:ℝ)^q≤1 := (div_le_iff₀ hpos).2 (by simpa using hp)
    apply abs_le.mpr
    constructor <;> linarith
  · have ho : e%2=1 := by omega
    cases q with
    | zero =>
      have h := swap_bit e ho
      have hm := mul_le_mul_of_nonneg_right (show alpha≤beta by norm_num [alpha,beta])
        (V_nonneg (0,e))
      linarith
    | succ q =>
      unfold V
      rw [carry_OE q e ho,sub_eq_add_neg]
      exact bound _ _ _ _ (by norm_num [beta]) (by norm_num [beta]) (by norm_num)

theorem fair_drift (s : State) : (V (next s false)+V (next s true))/2≤rho*V s+1 := by
  have h0 := even_bit s
  have h1 := odd_bit s
  norm_num [alpha,beta,rho] at *
  linarith

/-- Fair bits at slope one with even offset need no additive
constant. This controls the deterministic wait before departure. -/
theorem zero_even_drift (e : ℤ) (he : e%2=0) :
    (V (next (0,e) false)+V (next (0,e) true))/2≤rho*V (0,e) := by
  unfold V
  rw [carry_EE 0 e he,carry_OO 0 e he]
  norm_num only [pow_zero,div_one,sub_self,zero_div,add_zero]
  rw [show carry (0,e)/2=(1/2:ℝ)*carry (0,e) by ring]
  rw [abs_mul,abs_mul,show |(1/2:ℝ)|=1/2 by norm_num,
    show |(3/2:ℝ)|=3/2 by norm_num,Real.sqrt_mul (by norm_num : (0:ℝ)≤1/2),
    Real.sqrt_mul (by norm_num : (0:ℝ)≤3/2)]
  have h1 : Real.sqrt (1/2:ℝ)≤alpha := sqrt_upper (by norm_num) (by norm_num [alpha]) (by norm_num [alpha])
  have h2 : Real.sqrt (3/2:ℝ)≤beta := sqrt_upper (by norm_num) (by norm_num [beta]) (by norm_num [beta])
  have h3 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg |carry (0,e)|)
  have h4 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg |carry (0,e)|)
  norm_num [alpha,beta,rho] at *
  linarith

/-- Exact normalized finite average over all length-n fair oriented
words, with repeated states counted by their distinct words. -/
def moment : ℕ → State → ℝ
  | 0,s => V s
  | n+1,s => (moment n (next s false)+moment n (next s true))/2

theorem moment_bound (n : ℕ) (s : State) :
    moment n s≤rho^n*V s+32*(1-rho^n) := by
  induction n generalizing s with
  | zero => simp [moment]
  | succ n ih =>
    have hn : 0≤rho^n := by unfold rho;positivity
    have h := mul_le_mul_of_nonneg_left (fair_drift s) hn
    have h0 := ih (next s false)
    have h1 := ih (next s true)
    simp only [moment,pow_succ]
    have hr : 32*rho=31 := by norm_num [rho]
    nlinarith
theorem moment_le_add (n : ℕ) (s : State) : moment n s≤V s+32 := by
  have h := moment_bound n s
  have hn : 0≤rho^n := by unfold rho;positivity
  have hle : rho^n≤1 := pow_le_one₀ (by norm_num [rho]) (by norm_num [rho])
  have hv := mul_le_mul_of_nonneg_right hle (V_nonneg s)
  linarith

/-- The exact rational constants still contract a complete
balanced jump excursion: alpha*beta < 7/8. -/
theorem constants : alpha*beta≤7/8 ∧ beta*34+1≤44 ∧ alpha*34+1≤44 := by
  norm_num [alpha,beta]

#print axioms fair_drift
#print axioms zero_even_drift
#print axioms moment_bound
#print axioms moment_le_add
#print axioms constants
end
end CollatzConjecture.SymbolicAffinePotential
