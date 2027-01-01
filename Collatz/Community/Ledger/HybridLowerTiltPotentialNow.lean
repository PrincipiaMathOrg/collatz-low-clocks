import Collatz.Community.Ledger.SymbolicPhysicalPotentialNow

namespace CollatzConjecture.HybridLowerTiltPotentialNow
open SymbolicAffineFairBits SymbolicAffinePotential
open SymbolicPhysicalPotentialNow SymbolicJumpSupermartingale
noncomputable section
set_option maxHeartbeats 5000000

/-- The returning-potential inequality survives a small directional
bias toward zero. The coefficients are the same certified upper
bounds as in the fair physical potential. -/
theorem biased_phi (j : ℕ) (v u d z : ℝ) (hv : 0 ≤ v)
    (hz : 0 ≤ z) (hz' : z ≤ 1/512)
    (hu : u ≤ a*v+D) (hd : d ≤ b*v+D) :
    ((1-z)/2)*phi (j+2) u + ((1+z)/2)*phi j d ≤ phi (j+1) v := by
  have h0 : 0 ≤ (1-z)/2 := by linarith
  have h1 : 0 ≤ (1+z)/2 := by linarith
  have hcoef : 0 ≤ r-((1-z)/2*a*r^2+(1+z)/2*b) := by
    norm_num [r,a,b]
    linarith
  have hconst : 0 ≤ (D*K-D)*((1-z)/2*r^2+(1+z)/2)-D*K*r := by
    norm_num [D,K,r]
    linarith
  calc
    _ ≤ ((1-z)/2)*phi (j+2) (a*v+D)+((1+z)/2)*phi j (b*v+D) :=
      add_le_add (mul_le_mul_of_nonneg_left (phi_mono (j+2) hu) h0)
        (mul_le_mul_of_nonneg_left (phi_mono j hd) h1)
    _ = phi (j+1) v - r^j *
        ((r-((1-z)/2*a*r^2+(1+z)/2*b))*v+
         ((D*K-D)*((1-z)/2*r^2+(1+z)/2)-D*K*r)) := by
      simp only [phi,pow_succ]
      ring
    _ ≤ _ := sub_le_self _ (mul_nonneg (pow_nonneg r_nonneg _)
      (add_nonneg (mul_nonneg hcoef hv) hconst))

/-- Only opposite-parity physical ticks are biased. Waiting ticks
keep exactly their checked fair probability. -/
theorem biased_pos_drift (s : State) (z : ℝ) (hq : 0 < s.1)
    (hz : 0 ≤ z) (hz' : z ≤ 1/512) :
    let w := if s.2 % 2 = 0 then (1/2 : ℝ) else (1+z)/2
    (1-w)*S (next s false)+w*S (next s true) ≤ S s := by
  rcases s with ⟨q,e⟩
  change 0<q at hq
  by_cases he : e%2=0
  · simp only [Prod.snd,he,if_true]
    have h := S_pos_drift (q,e) hq
    linarith
  · have ho : e%2=1 := by omega
    obtain ⟨j,rfl⟩ : ∃ j : ℕ, q=j+1 := ⟨q-1,by omega⟩
    have h0 : (next (j+1,e) false).1=j+2 := by simp [next,he]
    have h1 : (next (j+1,e) true).1=j := by simp [next,he]
    have hu := (U_bounds (next (j+1,e) false)).2
    have hd := (U_bounds (next (j+1,e) true)).2
    have hv0 := even_bit (j+1,e)
    have hv1 := odd_bit (j+1,e)
    have hh0 : U (next (j+1,e) false)≤a*V (j+1,e)+D := by
      norm_num [a,D,alpha] at *
      linarith
    have hh1 : U (next (j+1,e) true)≤b*V (j+1,e)+D := by
      norm_num [b,D,beta] at *
      linarith
    simp only [Prod.snd,he,if_false]
    rw [show 1-(1+z)/2=(1-z)/2 by ring]
    unfold S
    rw [h0,h1,U_odd (j+1) e ho]
    exact biased_phi j _ _ _ z (V_nonneg _) hz hz' hh0 hh1

/-- Finite weighted payoff at the first zero gap, assigning zero
to unfinished words. This stops immediately at zero (not at merger).
The bias is turned off by stopping, not by conditioning on survival. -/
def firstZeroPayoff (z : ℝ) (f : State → ℝ) : ℕ → State → ℝ
  | 0,s => if s.1=0 then f s else 0
  | n+1,s =>
    if s.1=0 then f s else
      let w := if s.2%2=0 then (1/2 : ℝ) else (1+z)/2
      (1-w)*firstZeroPayoff z f n (next s false)+
        w*firstZeroPayoff z f n (next s true)

/-- A uniform first-hit payoff bound, for arbitrary finite clock,
including a first-hit carry moment or a scaled large-carry indicator. -/
theorem firstZeroPayoff_le (z : ℝ) (hz : 0≤z) (hz' : z≤1/512)
    (f : State → ℝ) (hf : ∀ e : ℤ, f (0,e)≤V (0,e))
    (n : ℕ) (s : State) :
    firstZeroPayoff z f n s ≤ S s := by
  induction n generalizing s with
  | zero =>
    rcases s with ⟨q,e⟩
    cases q with
    | zero => simpa [firstZeroPayoff,S_zero] using hf e
    | succ q => simpa [firstZeroPayoff] using (S_bounds (q+1,e)).1
  | succ n ih =>
    rcases s with ⟨q,e⟩
    cases q with
    | zero => simpa [firstZeroPayoff,S_zero] using hf e
    | succ q =>
      let s : State := (q+1,e)
      let w : ℝ := if s.2%2=0 then 1/2 else (1+z)/2
      have hw : 0≤w ∧ w≤1 := by
        dsimp only [w]
        split <;> constructor <;> linarith
      have hl : firstZeroPayoff z f (n+1) s =
          (1-w)*firstZeroPayoff z f n (next s false)+
            w*firstZeroPayoff z f n (next s true) := by
        simp [firstZeroPayoff,s,w]
      change firstZeroPayoff z f (n+1) s ≤ S s
      rw [hl]
      exact (add_le_add
        (mul_le_mul_of_nonneg_left (ih (next s false)) (sub_nonneg.mpr hw.2))
        (mul_le_mul_of_nonneg_left (ih (next s true)) hw.1)).trans
          (biased_pos_drift s z (by simp [s]) hz hz')

theorem firstZeroMoment_bound (z : ℝ) (hz : 0≤z) (hz' : z≤1/512)
    (n : ℕ) (s : State) :
    firstZeroPayoff z V n s ≤ V s+9186 :=
  (firstZeroPayoff_le z hz hz' V (fun _ => le_rfl) n s).trans (S_bounds s).2

/-- Large signed offsets at the first zero gap have uniformly small
finite tilted mass. No union over the individual clock ticks is needed. -/
theorem firstZeroLarge_bound (z R : ℝ) (hz : 0≤z) (hz' : z≤1/512)
    (hR : 0<R) (n : ℕ) (s : State) :
    firstZeroPayoff z (fun x => if R<V x then R else 0) n s ≤ V s+9186 := by
  apply le_trans (firstZeroPayoff_le z hz hz' _ ?_ n s) (S_bounds s).2
  intro e
  split
  · linarith
  · exact V_nonneg _

#print axioms biased_phi
#print axioms biased_pos_drift
#print axioms firstZeroPayoff_le
#print axioms firstZeroMoment_bound
#print axioms firstZeroLarge_bound
end
end CollatzConjecture.HybridLowerTiltPotentialNow
