import Collatz.Community.Ledger.HybridLowerTiltPotentialNow

namespace CollatzConjecture.HybridLowerTiltLikelihoodNow
open SymbolicAffineFairBits HybridLowerTiltPotentialNow
noncomputable section
set_option maxHeartbeats 5000000

/-- Nonnegative bounded first-zero rewards stay nonnegative under
the finite directional weight, including unfinished words of reward zero. -/
theorem payoff_nonneg (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (f : State → ℝ) (hf : ∀ e : ℤ, 0 ≤ f (0,e))
    (n : ℕ) (s : State) : 0 ≤ firstZeroPayoff z f n s := by
  induction n generalizing s with
  | zero =>
    rcases s with ⟨q,e⟩
    cases q <;> simp [firstZeroPayoff,hf]
  | succ n ih =>
    rcases s with ⟨q,e⟩
    cases q with
    | zero => simpa [firstZeroPayoff] using hf e
    | succ q =>
      let s : State := (q+1,e)
      let w : ℝ := if s.2%2=0 then 1/2 else (1+z)/2
      have hw : 0≤w ∧ w≤1 := by
        dsimp only [w]
        split <;> constructor <;> linarith
      change 0 ≤ firstZeroPayoff z f (n+1) s
      have hstep : firstZeroPayoff z f (n+1) s =
          (1-w)*firstZeroPayoff z f n (next s false)+
            w*firstZeroPayoff z f n (next s true) := by
        simp [firstZeroPayoff,s,w]
      rw [hstep]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hw.2) (ih (next s false)))
        (mul_nonneg hw.1 (ih (next s true)))

/-- Finite change of weights via a two-child Cauchy inequality.
No path measures, limit arguments or independent waiting times.
On the entire first-hit event (or a fractional first-hit reward),
the fair payoff is at least the square of the tilted payoff
divided by (1+z^2)^n. -/
theorem payoff_cauchy (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (f : State → ℝ) (hf : ∀ e : ℤ, 0 ≤ f (0,e) ∧ f (0,e) ≤ 1)
    (n : ℕ) (s : State) :
    (firstZeroPayoff z f n s)^2 ≤ (1+z^2)^n * firstZeroPayoff 0 f n s := by
  have hp : 1 ≤ (1+z^2:ℝ) := by nlinarith [sq_nonneg z]
  induction n generalizing s with
  | zero =>
    rcases s with ⟨q,e⟩
    cases q with
    | zero =>
      simp only [firstZeroPayoff,Prod.fst,ite_true,pow_zero,one_mul]
      nlinarith [mul_nonneg (hf e).1 (sub_nonneg.mpr (hf e).2)]
    | succ q => simp [firstZeroPayoff]
  | succ n ih =>
    rcases s with ⟨q,e⟩
    cases q with
    | zero =>
      simp only [firstZeroPayoff,Prod.fst,ite_true]
      have hpow : 1 ≤ (1+z^2:ℝ)^(n+1) := one_le_pow₀ hp
      have hm := mul_le_mul_of_nonneg_right hpow (hf e).1
      nlinarith [mul_nonneg (hf e).1 (sub_nonneg.mpr (hf e).2)]
    | succ q =>
      let s : State := (q+1,e)
      let w : ℝ := if s.2%2=0 then 1/2 else (1+z)/2
      have hb : (1-w)^2+w^2 ≤ (1+z^2)/2 := by
        dsimp only [w]
        split <;> nlinarith [sq_nonneg z]
      have hstep : firstZeroPayoff z f (n+1) s =
          (1-w)*firstZeroPayoff z f n (next s false)+
            w*firstZeroPayoff z f n (next s true) := by
        simp [firstZeroPayoff,s,w]
      have hfair : firstZeroPayoff 0 f (n+1) s =
          (firstZeroPayoff 0 f n (next s false)+
            firstZeroPayoff 0 f n (next s true))/2 := by
        simp only [firstZeroPayoff,s,Prod.fst,Nat.succ_ne_zero,ite_false]
        split <;> ring
      let A := firstZeroPayoff z f n (next s false)
      let B := firstZeroPayoff z f n (next s true)
      let a := firstZeroPayoff 0 f n (next s false)
      let b := firstZeroPayoff 0 f n (next s true)
      have hA : A^2 ≤ (1+z^2)^n*a := ih (next s false)
      have hB : B^2 ≤ (1+z^2)^n*b := ih (next s true)
      have hab : A^2+B^2 ≤ (1+z^2)^n*(a+b) := by rw [mul_add]; linarith
      have hc : ((1-w)*A+w*B)^2 ≤ ((1-w)^2+w^2)*(A^2+B^2) := by
        nlinarith [sq_nonneg (w*A-(1-w)*B)]
      have hpos : 0≤(1+z^2)/2 := by positivity
      change (firstZeroPayoff z f (n+1) s)^2 ≤
        (1+z^2)^(n+1)*firstZeroPayoff 0 f (n+1) s
      rw [hstep,hfair]
      change ((1-w)*A+w*B)^2 ≤ (1+z^2)^(n+1)*((a+b)/2)
      calc
        _ ≤ ((1-w)^2+w^2)*(A^2+B^2) := hc
        _ ≤ ((1+z^2)/2)*(A^2+B^2) :=
          mul_le_mul_of_nonneg_right hb (by positivity)
        _ ≤ ((1+z^2)/2)*((1+z^2)^n*(a+b)) :=
          mul_le_mul_of_nonneg_left hab hpos
        _ = _ := by rw [pow_succ]; ring

theorem fair_payoff_lower (z : ℝ) (hz : 0≤z) (hz' : z≤1)
    (f : State → ℝ) (hf : ∀ e : ℤ, 0≤f (0,e) ∧ f (0,e)≤1)
    (n : ℕ) (s : State) (hh : 1/4 ≤ firstZeroPayoff z f n s) :
    1/(16*(1+z^2)^n) ≤ firstZeroPayoff 0 f n s := by
  have hpow : 0 < (1+z^2:ℝ)^n := by positivity
  have hc := payoff_cauchy z hz hz' f hf n s
  have hs : (1/16:ℝ) ≤ (firstZeroPayoff z f n s)^2 := by
    nlinarith [sq_nonneg (firstZeroPayoff z f n s-1/4)]
  have h := hs.trans hc
  apply (div_le_iff₀ (mul_pos (by norm_num) hpow)).2
  nlinarith

#print axioms payoff_cauchy
#print axioms fair_payoff_lower
end
end CollatzConjecture.HybridLowerTiltLikelihoodNow
