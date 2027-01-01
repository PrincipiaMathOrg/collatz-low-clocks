import Collatz.Ledger.HLRestartTies

/-!
# A quantitative price test for distinct odd visitors of equal score

Allow odd nonunits. At a common phase the difference of two equal-score
points is read from finite reciprocal sums. The initial terms cancel
exactly, and a later nonunit gap gives a strict lower bound on the
smaller correction.
-/

namespace CollatzConjecture.HLScopeTie

open HLPhaseBudget Function Erdos1135.Tao

variable {a i s t x y e : ℕ} {n d : Seq} {b c : ℤ} {A : ℝ}

def OddAt (a : ℕ) (b : ℤ) (n : Seq) (i x s : ℕ) :=
  Odd x ∧ Visit a (b+i) x (2^s*K (n i))

def Cap (n : Seq) (i : ℕ) (A : ℝ) := ∀ k, 3*cost n i k-1 ≤ A

theorem after (p : Point a c x) (u : HasUnboundedOrbit a) :
    ∃ N, ∀ k, N ≤ k → 1 < spend x k := by
  suffices ∀ t : ℕ, ¬ 2^t ∣ x+1 → ∃ N, ∀ k, N ≤ k → 1 < spend x k by
    exact this (x+1) (fun h => (Nat.lt_two_pow_self (n:=x+1)).not_ge
      (Nat.le_of_dvd (by omega) h))
  intro t
  induction t generalizing x c with
  | zero => simp
  | succ t ih =>
    intro no
    by_cases q : syracuseExponent x=1
    · have w := two_pow_syracuseExponent_mul_syracuse x
      rw [q,pow_one] at w
      have r : ¬ 2^t ∣ syracuse x+1 := by
        intro v
        apply no
        apply ((show Nat.Coprime 2 3 by decide).pow_left _).dvd_of_dvd_mul_left
        rw [show 3*(x+1)=2*(syracuse x+1) by omega,pow_succ']
        exact Nat.mul_dvd_mul_left _ v
      obtain ⟨N,z⟩ := ih p.next r
      refine ⟨N+1,?_⟩
      rintro (_|k) l
      · omega
      have h := p.spend_step u k
      rw [q,pow_one] at h
      change 1 < spend x (k+1)
      linarith [z k (by omega)]
    refine ⟨5,fun k g => ?_⟩
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' g
    have v : (4:ℝ) ≤ 2^syracuseExponent x := by
      have d : 2 ≤ syracuseExponent x := by have := syracuseExponent_pos_of_odd p.odd; omega
      rw [show (4:ℝ)=2^2 by norm_num]
      exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) d
    change 1 < spend x (l+4+1)
    linarith only [p.spend_step u (l+4),
      mul_le_mul v (p.next.four u l) (by norm_num) (by positivity)]

theorem Cap.floor (v : Cap n i A) (r : Row a b n d) : 2 < A := by
  obtain ⟨N,h⟩ := after (r.point i) r.escape
  have z : spend (n i) N ≤ cost n i N := r.budget (r.point i) N
  linarith only [z,h N le_rfl,v N]

theorem Cap.next (v : Cap n i A) (r : Row a b n d) :
    Cap n (i+1) (3*A/2^d i-1) := by
  intro k
  rw [sub_le_sub_iff_right]
  apply (le_div_iff₀ (by positivity : (0:ℝ) < 2^d i)).mpr
  linarith only [r.cost_step i k,v (k+1)]

theorem Cap.mono (v : Cap n i A) {B : ℝ} (l : A ≤ B) : Cap n i B :=
  fun k => (v k).trans l

theorem OddAt.next (p : OddAt a b n i x s) :
    Point a (b+↑(i+1)) (syracuse x) := by
  have h := (shortcutOddOffset_iff_of_iterate (syracuseExponent x)).2 p.2.1
  obtain ⟨v,q⟩ := shortcut_syracuse_return p.1
  rw [v,q] at h
  refine ⟨syracuse_odd _,syracuse_phase_unit _,?_⟩
  simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using h

theorem OddAt.pay (p : OddAt a b n i x s) (r : Row a b n d) :
    2^syracuseExponent x*K (syracuse x) = 2^(s+d i)*K (n (i+1)) := by
  rw [r.step,show K (syracuse x) = 3/(2:ℝ)^syracuseExponent x*K x from
    shortcutLimitScore_syracuse_eq p.1 (p.2.1.hasUnboundedOrbit r.escape),
    p.2.2,pow_add]
  field_simp

theorem OddAt.allow (p : OddAt a b n i x s) (r : Row a b n d) :
    syracuseExponent x ≤ s+d i := by
  have v := mul_le_mul_of_nonneg_left (r.least _ _ p.next)
    (by positivity : (0:ℝ) ≤ 2^syracuseExponent x)
  rw [p.pay r] at v
  exact (pow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).le_iff_le.mp
    (le_of_mul_le_mul_right v ((r.point _).score r.escape))

theorem OddAt.move (p : OddAt a b n i x s) (r : Row a b n d) (o : Odd y)
    (v : 2^e*y=3*x+1) (cost : e+t=s+d i) : At a b n (i+1) y t := by
  obtain ⟨he,hy⟩ := two_pow_mul_odd_cancel (syracuse_odd x) o
    ((two_pow_syracuseExponent_mul_syracuse x).trans v.symm)
  have w := p.pay r
  rw [he,hy,←cost,pow_add,mul_assoc] at w
  have z := p.next
  rw [hy] at z
  exact ⟨z,mul_left_cancel₀ (by positivity : (2:ℝ)^e ≠ 0) w⟩

theorem OddAt.binary (p : OddAt a b n i x 0) (r : Row a b n d) :
    syracuseExponent x ≤ 2 := by
  by_contra! bad
  have q : syracuseExponent x=3 ∧ d i=3 := by
    have := r.three i
    have := p.allow r
    omega
  have v := two_pow_syracuseExponent_mul_syracuse x
  rw [q.1] at v
  have z := ((p.move r (e:=3) (t:=0) (syracuse_odd x) v (by omega)).cap r).2 q.2
  norm_num at v
  omega

theorem oddAt (p : At a b n i x s) : OddAt a b n i x s :=
  ⟨p.1.odd,p.1.phase,p.2⟩

theorem separation (r : Row a b n d) (v : Cap n i A)
    (p : OddAt a b n i x s) (q : OddAt a b n i y s) :
    3*((y:ℝ)-x)+2^syracuseExponent y < 2^s*A := by
  obtain ⟨l,h⟩ := exists_syracuse_common_hit_of_same_oddOffset
    p.next.odd q.next.odd p.next.phase q.next.phase
  obtain ⟨N,z⟩ := after q.next r.escape
  let k := N+l
  have hit : syracuse^[k] (syracuse y)=syracuse^[k] (syracuse x) := by
    unfold k
    rw [iterate_add_apply,iterate_add_apply,h]
  have eq := shortcutLimitScore_syracuse_normalized_sub_of_common_hit q.next.odd p.next.odd
    (q.next.phase.hasUnboundedOrbit r.escape) (p.next.phase.hasUnboundedOrbit r.escape) hit
  rw [Finset.sum_sub_distrib] at eq
  let Y := syracuse y
  let X := syracuse x
  have rX : (2:ℝ)^syracuseExponent x*X=3*(x:ℝ)+1 := by
    exact_mod_cast two_pow_syracuseExponent_mul_syracuse x
  have rY : (2:ℝ)^syracuseExponent y*Y=3*(y:ℝ)+1 := by
    exact_mod_cast two_pow_syracuseExponent_mul_syracuse y
  have H : 2^syracuseExponent y*K Y=2^syracuseExponent x*K X :=
    (q.pay r).trans (p.pay r).symm
  have u := q.next.score r.escape
  have w := p.next.score r.escape
  have t := (r.point (i+1)).score r.escape
  have sub : 3*((y:ℝ)-x)=
      2^syracuseExponent x*spend X k-2^syracuseExponent y*spend Y k := by
    have a : (2:ℝ)^syracuseExponent y*K Y*(Y/K Y-X/K X)=3*((y:ℝ)-x) := by
      rw [mul_sub,show (2:ℝ)^syracuseExponent y*K Y*(Y/K Y)=2^syracuseExponent y*Y from
        by change 0 < K Y at u; field_simp,H]
      rw [show (2:ℝ)^syracuseExponent x*K X*(X/K X)=2^syracuseExponent x*X from
        by change 0 < K X at w; field_simp,rX,rY]
      ring
    rw [← a]
    unfold spend
    rw [eq,mul_sub,← mul_assoc,← mul_assoc,H]
  have b : 2^syracuseExponent x*spend X k ≤ (2:ℝ)^(s+d i)*cost n (i+1) k := by
    unfold spend
    rw [← mul_assoc,p.pay r,mul_assoc]
    exact mul_le_mul_of_nonneg_left (r.budget p.next k) (by positivity)
  have low : (2:ℝ)^syracuseExponent y < 2^syracuseExponent y*spend Y k :=
    lt_mul_of_one_lt_right (by positivity) (z k (by unfold k; omega))
  have c := mul_le_mul_of_nonneg_left (v (k+1)) (by positivity : (0:ℝ) ≤ 2^s)
  rw [r.cost_step,add_sub_cancel_left,← mul_assoc,← pow_add] at c
  linarith only [sub,b,low,c]

#print axioms after
#print axioms Cap.floor
#print axioms OddAt.binary
#print axioms separation

end CollatzConjecture.HLScopeTie
