import Mathlib
import Collatz.Community.Ledger.SparseBallotKernel
import Collatz.Community.Ledger.RowZeroBallotSurvival

/-! # Explicit row-zero ballot endpoint bound

The finite three-block decomposition is the one in SparseBallotKernel.
The two end blocks use RowZeroBallotSurvival with the tilted forward and
reversed increments. The middle block uses an explicit Stirling bound at
the binomial mode. This supplies the common endpoint kernel for tailA and tailW.
-/
namespace CollatzConjecture.RowZeroBallotTilt
open SparseBallot Real Finset

noncomputable def p : ℝ := Real.log 2 / Real.log 3
noncomputable def r : ℝ := Real.log 3 / Real.log 2
noncomputable def α : ℝ := r - 1
noncomputable def decay : ℝ := -Real.log α / r
noncomputable def ρ : ℝ := Real.exp (-(p * Real.log p + (1-p) * Real.log (1-p)))

theorem p_bounds : (6309/10000:ℝ) < p ∧ p < 631/1000 := by
  have d : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h₁ := Real.log_two_gt_d9
  have h₂ := Real.log_two_lt_d9
  have h₃ := Real.log_three_gt_d9
  have h₄ := Real.log_three_lt_d9
  constructor
  · exact (lt_div_iff₀ d).2 (by linarith)
  · exact (div_lt_iff₀ d).2 (by linarith)

theorem r_bounds : (1584/1000:ℝ) < r ∧ r < 1585/1000 := by
  have d : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₁ := Real.log_two_gt_d9
  have h₂ := Real.log_two_lt_d9
  have h₃ := Real.log_three_gt_d9
  have h₄ := Real.log_three_lt_d9
  constructor
  · exact (lt_div_iff₀ d).2 (by linarith)
  · exact (div_lt_iff₀ d).2 (by linarith)

theorem α_bounds : (584/1000:ℝ) < α ∧ α < 585/1000 := by
  unfold α
  constructor <;> linarith [r_bounds.1, r_bounds.2]

theorem p_pos : 0 < p := by linarith [p_bounds.1]
theorem p_lt_one : p < 1 := by linarith [p_bounds.2]
theorem r_pos : 0 < r := by linarith [r_bounds.1]
theorem α_pos : 0 < α := by linarith [α_bounds.1]
theorem q_pos : 0 < 1-p := by linarith [p_lt_one]

theorem rp : r*p = 1 := by
  unfold r p
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₃ : 0 < Real.log 3 := Real.log_pos (by norm_num)
  field_simp

theorem q_eq : 1-p = α*p := by unfold α; nlinarith [rp]

theorem exp_decayr : Real.exp (-decay*r) = α := by
  rw [show -decay*r = Real.log α by unfold decay; field_simp [r_pos.ne']]
  exact Real.exp_log α_pos

theorem decay_lower : (28/83:ℝ) ≤ decay := by
  have ht : (28/83:ℝ)*r ≤ 107/200 := by linarith [r_bounds.2]
  have e := Real.exp_bound' (x := (107/200:ℝ)) (by norm_num) (by norm_num) (n := 8) (by norm_num)
  have he : Real.exp (107/200:ℝ) < 200/117 := e.trans_lt (by norm_num [Finset.sum_range_succ])
  have hA : α * Real.exp ((28/83:ℝ)*r) ≤ 1 := by
    have c := (Real.exp_le_exp.mpr ht).trans he.le
    have b := mul_le_mul α_bounds.2.le c (Real.exp_pos _).le (by norm_num : (0:ℝ) ≤ 585/1000)
    norm_num at b
    exact b
  have hLog : Real.log α + (28/83:ℝ)*r ≤ 0 := by
    apply Real.exp_le_exp.mp
    rw [Real.exp_add, Real.exp_log α_pos, Real.exp_zero]
    exact hA
  exact (le_div_iff₀ r_pos).2 (by linarith)

theorem starter_exp : Real.exp (-decay*(83/4)) ≤ (913/1000000:ℝ) := by
  have h : -decay*(83/4) ≤ -7 := by linarith [decay_lower]
  apply (Real.exp_le_exp.mpr h).trans
  rw [Real.exp_neg, show Real.exp (7:ℝ) = (Real.exp 1)^7 by
    simpa using (Real.exp_nat_mul (7:ℕ) (1:ℝ))]
  apply (inv_le_comm₀ (pow_pos (Real.exp_pos 1) 7) (by norm_num)).mpr
  have b : (27182818/10000000:ℝ) ≤ Real.exp 1 :=
    (by norm_num : (27182818/10000000:ℝ) ≤ _).trans Real.exp_one_gt_d9.le
  exact (by norm_num : (913/1000000:ℝ)⁻¹ ≤ (27182818/10000000)^7).trans
    (pow_le_pow_left₀ (by norm_num) b 7)

end CollatzConjecture.RowZeroBallotTilt


namespace CollatzConjecture.RowZeroBallotEndpoint
open SparseBallot Real

theorem survive_eq (w : Walk) (n : ℕ) (x : ℝ) :
    w.survive n x = BernoulliPrefixSurvival.survive w.p w.right w.left n x := by
  induction n generalizing x with
  | zero =>
    by_cases hx : 0 ≤ x
    · simp [Walk.survive, BernoulliPrefixSurvival.survive, hx, not_lt.mpr hx]
    · simp [Walk.survive, BernoulliPrefixSurvival.survive, hx, not_le.mp hx]
  | succ n ih =>
    by_cases hx : 0 ≤ x
    · simp [Walk.survive, Walk.average, BernoulliPrefixSurvival.survive, hx, not_lt.mpr hx, ih, add_comm]
    · simp [Walk.survive, BernoulliPrefixSurvival.survive, hx, not_le.mp hx]

theorem sharp_survive (w : Walk) (v d u x : ℝ) (n : ℕ)
    (hv : 0 < v) (hd : 0 ≤ d) (hu : 0 ≤ u) (hx : 0 ≤ x)
    (ha : -d ≤ w.right ∧ w.right ≤ u) (hb : -d ≤ w.left ∧ w.left ≤ u)
    (var : w.variance = v) (hn : 0 < n) :
    w.survive n x ≤ (x+d)/√(n:ℝ)*(2/√v+u/(v*√(n:ℝ))) := by
  rw [survive_eq, ←BernoulliPrefixSurvival.productAverage_survive]
  apply RowZeroBallotSurvival.sharp_prefix_survival _ _ _ _ _ _ _ _ w.p_nonneg w.p_le_one
    hv hd hu hx ha hb _ _ hn
  · rw [add_comm]
    exact w.centered
  · rw [add_comm]
    exact var

end CollatzConjecture.RowZeroBallotEndpoint


namespace CollatzConjecture.RowZeroSharpBinomial
open SparseBallot Real

-- Mode and Stirling factorization follow SparseBallotBinomial.
private theorem binomial_succ {p : ℝ} {n k : ℕ} (hk : k < n) :
    ((k+1:ℕ):ℝ)*(1-p)*binomial p n (k+1)=((n-k:ℕ):ℝ)*p*binomial p n k := by
  have rem : n-k=(n-(k+1))+1 := by omega
  have choose : (n.choose (k+1):ℝ)*((k+1:ℕ):ℝ)=(n.choose k:ℝ)*((n-k:ℕ):ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n k
  unfold binomial
  conv_rhs =>
    enter [2,2]
    rw [rem,pow_succ]
  rw [pow_succ]
  linear_combination (p^k*p*(1-p)^(n-(k+1))*(1-p))*choose

private theorem binomial_step_le {p : ℝ} (hp : 0 < p) (h1 : p < 1) {n k : ℕ}
    (hk : k < n) (rise : (k:ℝ)+1 ≤ ((n:ℝ)+1)*p) :
    binomial p n k ≤ binomial p n (k+1) := by
  have dif : ((n-k:ℕ):ℝ)=(n:ℝ)-k := Nat.cast_sub hk.le
  have coeff : ((k+1:ℕ):ℝ)*(1-p) ≤ ((n-k:ℕ):ℝ)*p := by
    rw [dif]
    push_cast
    nlinarith
  have mul := mul_le_mul_of_nonneg_right coeff (binomial_nonneg p hp h1 n k)
  rw [←binomial_succ hk] at mul
  exact le_of_mul_le_mul_left mul (by positivity)

private theorem binomial_step_ge {p : ℝ} (hp : 0 < p) (h1 : p < 1) {n k : ℕ}
    (hk : k < n) (fall : ((n:ℝ)+1)*p ≤ (k:ℝ)+1) :
    binomial p n (k+1) ≤ binomial p n k := by
  have dif : ((n-k:ℕ):ℝ)=(n:ℝ)-k := Nat.cast_sub hk.le
  have coeff : ((n-k:ℕ):ℝ)*p ≤ ((k+1:ℕ):ℝ)*(1-p) := by
    rw [dif]
    push_cast
    nlinarith
  have mul := mul_le_mul_of_nonneg_right coeff (binomial_nonneg p hp h1 n k)
  rw [←binomial_succ hk] at mul
  exact le_of_mul_le_mul_left mul (by positivity)

private theorem binomial_mode (p : ℝ) (hp : 0 < p) (h1 : p < 1) (n : ℕ) :
    ∃ k ≤ n, |(k:ℝ)-p*n| ≤ 1 ∧ ∀ t, binomial p n t ≤ binomial p n k := by
  let k := ⌊((n:ℝ)+1)*p⌋₊
  have lower : (k:ℝ) ≤ ((n:ℝ)+1)*p := Nat.floor_le (by positivity)
  have upper : ((n:ℝ)+1)*p < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have kn : k ≤ n := by
    have size : ((n:ℝ)+1)*p < (n:ℝ)+1 := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left h1 (by positivity : 0 < (n:ℝ)+1)
    have cast : (k:ℝ) < ((n+1:ℕ):ℝ) := by push_cast; exact lower.trans_lt size
    exact Nat.lt_succ_iff.mp (by exact_mod_cast cast)
  refine ⟨k,kn,abs_le.mpr ⟨by nlinarith,by nlinarith⟩,?_⟩
  intro t
  by_cases big : n < t
  · rw [show binomial p n t=0 by simp [binomial,Nat.choose_eq_zero_of_lt big]]
    exact binomial_nonneg p hp h1 n k
  by_cases small : t ≤ k
  · have climb (d : ℕ) (bound : t+d ≤ k) : binomial p n t ≤ binomial p n (t+d) := by
      induction d with
      | zero => simp
      | succ d ih =>
        have cast : ((t+d+1:ℕ):ℝ) ≤ k := by exact_mod_cast bound
        have rise : ((t+d:ℕ):ℝ)+1 ≤ ((n:ℝ)+1)*p := by
          push_cast at cast ⊢
          exact cast.trans lower
        exact (ih (by omega)).trans (binomial_step_le hp h1 (by omega) rise)
    obtain ⟨d,eq⟩ := Nat.exists_eq_add_of_le small
    rw [eq]
    exact climb d (by omega)
  · have descend (d : ℕ) (bound : k+d ≤ n) : binomial p n (k+d) ≤ binomial p n k := by
      induction d with
      | zero => simp
      | succ d ih =>
        have cast : (k:ℝ) ≤ ((k+d:ℕ):ℝ) := by exact_mod_cast Nat.le_add_right k d
        have fall : ((n:ℝ)+1)*p ≤ ((k+d:ℕ):ℝ)+1 := by linarith
        exact (binomial_step_ge hp h1 (by omega) fall).trans (ih (by omega))
    obtain ⟨d,eq⟩ := Nat.exists_eq_add_of_le (show k ≤ t by omega)
    rw [eq]
    exact descend d (by omega)

private noncomputable def likelihoodFactor (p : ℝ) (n k : ℕ) : ℝ :=
  (p*n/k)^k*((1-p)*n/(n-k:ℕ))^(n-k)

private noncomputable def width (n k : ℕ) : ℝ := Real.sqrt ((n:ℝ)/(2*k*(n-k:ℕ)))

private theorem likelihoodFactor_pos {p : ℝ} (hp : 0 < p) (h1 : p < 1) {n k : ℕ}
    (kp : 0 < k) (kn : k < n) : 0 < likelihoodFactor p n k := by
  have lp : 0 < n-k := Nat.sub_pos_of_lt kn
  have np : 0 < n := by omega
  unfold likelihoodFactor
  positivity

private theorem likelihoodFactor_le_one {p : ℝ} (hp : 0 < p) (h1 : p < 1) {n k : ℕ}
    (kp : 0 < k) (kn : k < n) : likelihoodFactor p n k ≤ 1 := by
  have lp : 0 < n-k := Nat.sub_pos_of_lt kn
  have np : 0 < n := by omega
  have gp := likelihoodFactor_pos hp h1 kp kn
  have kpR : 0 < (k:ℝ) := by exact_mod_cast kp
  have lpR : 0 < (↑(n-k):ℝ) := by exact_mod_cast lp
  have a : 0 < p*n/k := by positivity
  have b : 0 < (1-p)*n/(↑(n-k):ℝ) := by positivity
  have one : Real.log (likelihoodFactor p n k) ≤ 0 := by
    unfold likelihoodFactor
    rw [Real.log_mul (pow_ne_zero _ a.ne') (pow_ne_zero _ b.ne'),Real.log_pow,Real.log_pow]
    have first := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos a) kpR.le
    have second := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos b) lpR.le
    have calc1 : (k:ℝ)*(p*n/k-1)=p*n-k := by field_simp
    have calc2 : (↑(n-k):ℝ)*((1-p)*n/(↑(n-k):ℝ)-1)=(1-p)*n-(↑(n-k):ℝ) := by field_simp
    rw [calc1] at first
    rw [calc2,Nat.cast_sub kn.le] at second
    rw [Nat.cast_sub kn.le]
    linarith
  simpa only [Real.exp_log gp,Real.exp_zero] using Real.exp_le_exp.mpr one

private theorem stirling_factor (n : ℕ) (hn : 0 < n) :
    (n.factorial:ℝ)=Stirling.stirlingSeq n*(Real.sqrt (2*n)*(n/Real.exp 1)^n) := by
  unfold Stirling.stirlingSeq
  have positive : 0 < Real.sqrt (2*(n:ℝ))*((n:ℝ)/Real.exp 1)^n := by positivity
  field_simp

private theorem binomial_stirling (p : ℝ) {n k : ℕ} (kp : 0 < k) (kn : k < n) :
    binomial p n k =
      (Stirling.stirlingSeq n/(Stirling.stirlingSeq k*Stirling.stirlingSeq (n-k)))*
      width n k*likelihoodFactor p n k := by
  let l := n-k
  have lp : 0 < l := Nat.sub_pos_of_lt kn
  have np : 0 < n := by omega
  have sum : k+l=n := by dsimp [l]; omega
  have ch : (n.choose k:ℝ)*(k.factorial:ℝ)*(l.factorial:ℝ)=(n.factorial:ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial kn.le
  have ratio (r : ℕ) (hr : 0 < r) (z : ℝ) :
      ((r:ℝ)/Real.exp 1)^r*(z*n/r)^r=((n:ℝ)/Real.exp 1)^r*z^r := by
    rw [←mul_pow,←mul_pow]
    congr 1
    field_simp
  have powers : ((n:ℝ)/Real.exp 1)^n*p^k*(1-p)^l=
      ((k:ℝ)/Real.exp 1)^k*((l:ℝ)/Real.exp 1)^l*
        ((p*n/k)^k*((1-p)*n/l)^l) := by
    conv_lhs =>
      enter [1,1,2]
      rw [←sum]
    rw [pow_add]
    rw [show ∀ a b c d : ℝ, a*b*(c*d)=(a*c)*(b*d) by intros; ring,ratio k kp,ratio l lp]
    ring
  have scale : width n k*Real.sqrt (2*(k:ℝ))*Real.sqrt (2*(l:ℝ))=Real.sqrt (2*(n:ℝ)) := by
    unfold width
    rw [←Real.sqrt_mul (by positivity),←Real.sqrt_mul (by positivity)]
    congr 1
    change ((n:ℝ)/(2*k*l))*(2*k)*(2*l)=2*n
    field_simp
  have fk : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have fl : (0:ℝ) < l.factorial := by exact_mod_cast Nat.factorial_pos l
  have sk : 0 < Stirling.stirlingSeq k := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero kp.ne'
    exact Stirling.stirlingSeq'_pos a
  have sl : 0 < Stirling.stirlingSeq l := by
    obtain ⟨a,eq⟩ := Nat.exists_eq_succ_of_ne_zero lp.ne'
    rw [eq]
    exact Stirling.stirlingSeq'_pos a
  unfold binomial likelihoodFactor
  change (n.choose k:ℝ)*p^k*(1-p)^l =
    Stirling.stirlingSeq n/(Stirling.stirlingSeq k*Stirling.stirlingSeq l)*
      width n k*((p*n/k)^k*((1-p)*n/l)^l)
  have bchoose : (n.choose k:ℝ)=(n.factorial:ℝ)/((k.factorial:ℝ)*(l.factorial:ℝ)) := by
    apply (eq_div_iff (mul_ne_zero fk.ne' fl.ne')).2
    simpa only [mul_assoc] using ch
  rw [bchoose,stirling_factor n np,stirling_factor k kp,stirling_factor l lp]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  -- The three exact factors respectively account for the Stirling constants, widths, and powers.
  field_simp
  linear_combination
    (Stirling.stirlingSeq n)*
      (Real.sqrt (2*(n:ℝ))*powers +
        ((k:ℝ)/Real.exp 1)^k*((l:ℝ)/Real.exp 1)^l*
          ((p*n/k)^k*((1-p)*n/l)^l)*(-scale))


private theorem stirling_bound (n : ℕ) (hn : 8 ≤ n) :
    Stirling.stirlingSeq n ≤ 9/5 := by
  have h : Stirling.stirlingSeq n ≤ Stirling.stirlingSeq 8 := by
    have hh := Stirling.stirlingSeq'_antitone (show 7 ≤ n-1 by omega)
    simpa [Function.comp_apply, show n-1+1 = n by omega] using hh
  apply h.trans
  have he : Real.exp 1 ≤ (271829/100000 : ℝ) :=
    Real.exp_one_lt_d9.le.trans (by norm_num)
  have hp := pow_le_pow_left₀ (Real.exp_pos 1).le he 8
  norm_num [Stirling.stirlingSeq, show √(2 * (8 : ℝ)) = 4 by norm_num] 
  rw [div_le_iff₀ (by positivity), div_pow]
  have hpow : 0 < (Real.exp 1)^8 := by positivity
  rw [show (9/5:ℝ) * (4 * (8 ^ 8 / Real.exp 1 ^ 8)) =
    ((9/5:ℝ) * 4 * 8^8) / Real.exp 1 ^ 8 by ring, le_div_iff₀ hpow]
  linarith

theorem point_upper (p : ℝ) (hpL : (6309/10000:ℝ) < p) (hpU : p < 631/1000)
    (n k : ℕ) (hn : 497 ≤ n) :
    binomial p n k ≤ (17/20) / √(n:ℝ) := by
  have hp : 0 < p := by linarith
  have h1 : p < 1 := by linarith
  obtain ⟨m,hm,close,mode⟩ := binomial_mode p hp h1 n
  let j := n-m
  have hN : (497:ℝ) ≤ n := by exact_mod_cast hn
  have n0 : 0 < (n:ℝ) := by linarith
  have near := abs_le.mp close
  have ml : (628/1000:ℝ)*n ≤ m := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hpL.le) n0.le]
  have mu : (m:ℝ) ≤ (634/1000:ℝ)*n := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hpU.le) n0.le]
  have jm : (j:ℝ) = (n:ℝ)-m := Nat.cast_sub hm
  have mpR : 0 < (m:ℝ) := by nlinarith
  have jpR : 0 < (j:ℝ) := by nlinarith
  have mp : 0 < m := by exact_mod_cast mpR
  have jp : 0 < j := by exact_mod_cast jpR
  have mlt : m < n := by dsimp [j] at jp; omega
  have mJ : (23/100:ℝ)*(n:ℝ)^2 ≤ (m:ℝ)*j := by
    have hh := mul_nonneg (sub_nonneg.mpr ml) (sub_nonneg.mpr mu)
    have mN := mul_le_mul_of_nonneg_left mu n0.le
    rw [jm]
    nlinarith
  have tpos := Real.sqrt_pos.2 Real.pi_pos
  have hk := Stirling.sqrt_pi_le_stirlingSeq mp.ne'
  have hj := Stirling.sqrt_pi_le_stirlingSeq jp.ne'
  have dlo : Real.pi ≤ Stirling.stirlingSeq m * Stirling.stirlingSeq j := by
    have h := mul_le_mul hk hj tpos.le (tpos.le.trans hk)
    rwa [Real.mul_self_sqrt Real.pi_pos.le] at h
  have dpos : 0 < Stirling.stirlingSeq m * Stirling.stirlingSeq j :=
    Real.pi_pos.trans_le dlo
  have coeff : Stirling.stirlingSeq n / (Stirling.stirlingSeq m * Stirling.stirlingSeq j) ≤
      (90/157:ℝ) := by
    have d314 : (157/50:ℝ) ≤ Stirling.stirlingSeq m * Stirling.stirlingSeq j :=
      (show (157/50:ℝ) ≤ Real.pi by simpa only [show (157/50:ℝ) = 3.14 by norm_num] using Real.pi_gt_d2.le).trans dlo
    rw [div_le_iff₀ dpos]
    linarith [stirling_bound n (by omega)]
  have w : width n m ≤ (59/40:ℝ)/√(n:ℝ) := by
    rw [le_div_iff₀ (Real.sqrt_pos.2 n0)]
    unfold width
    rw [←Real.sqrt_mul (by positivity), ←Real.sqrt_sq (show 0 ≤ (59/40:ℝ) by norm_num)]
    apply Real.sqrt_le_sqrt
    change ((n:ℝ)/(2*m*j))*(n:ℝ) ≤ _
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  apply (mode k).trans
  rw [binomial_stirling p mp mlt]
  calc
    _ ≤ ((90/157:ℝ)*((59/40:ℝ)/√(n:ℝ)))*1 := by
      apply mul_le_mul _ (likelihoodFactor_le_one hp h1 mp mlt)
        (likelihoodFactor_pos hp h1 mp mlt).le (by positivity)
      exact mul_le_mul coeff w (Real.sqrt_nonneg _) (by norm_num)
    _ ≤ _ := by
      rw [mul_one, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)

end CollatzConjecture.RowZeroSharpBinomial

namespace CollatzConjecture.RowZeroBallotEndpoint
open SparseBallot Real RowZeroBallotTilt

theorem pα : p*(1+α) = 1 := by unfold α; linear_combination rp

noncomputable def tiltWalk : Walk where
  p := p
  left := -1
  right := α
  p_nonneg := p_pos.le
  p_le_one := p_lt_one.le
  left_bound := by norm_num
  right_bound := by rw [abs_of_pos α_pos]; linarith [α_bounds.2]
  centered := by nlinarith [pα]
  variance_pos := by
    have hv : (1-p)*(-1)^2 + p*α^2 = α := by
      calc
        _ = α*(p*(1+α)) := by linear_combination q_eq
        _ = α := by rw [pα, mul_one]
    rw [hv]
    exact α_pos

theorem tilt_var : tiltWalk.variance = α := by
  change (1-p)*(-1)^2+p*α^2 = α
  calc
    _ = α*(p*(1+α)) := by linear_combination q_eq
    _ = α := by rw [pα, mul_one]

theorem rev_var : tiltWalk.reversed.variance = α := by
  simpa [Walk.variance, Walk.reversed] using tilt_var

noncomputable def height (n k : ℕ) : ℝ := r*k-n

theorem displacement (s : List Bool) :
    tiltWalk.displacement s = height s.length (s.count true) := by
  rw [Walk.displacement_count]
  change ((s.length:ℝ)-s.count true)*(-1)+(s.count true:ℝ)*α = _
  unfold height α
  ring

private theorem middle_bound (n : ℕ) (hn : 497 ≤ n) (z : ℝ) :
    tiltWalk.mass n (fun s => tiltWalk.displacement s = z) ≤ (17/20)/√(n:ℝ) := by
  by_cases h : ∃ s ∈ words n, tiltWalk.displacement s = z
  · obtain ⟨s, hs, hit⟩ := h
    have eql := tiltWalk.mass_congr n (P := fun t => tiltWalk.displacement t=z)
      (Q := fun t => t.count true=s.count true) (by
        intro t ht
        rw [displacement, mem_words.mp ht]
        rw [displacement, mem_words.mp hs] at hit
        rw [←hit, height, height, sub_left_inj]
        constructor
        · intro e
          exact_mod_cast (mul_left_cancel₀ r_pos.ne' e)
        · intro e; rw [e])
    rw [eql, tiltWalk.mass_count]
    change binomial p n (s.count true) ≤ _
    exact RowZeroSharpBinomial.point_upper p p_bounds.1 p_bounds.2 n _ hn
  · rw [tiltWalk.mass_congr n (Q := fun _ => False) (by
        intro t ht
        exact ⟨fun hit => h ⟨t,ht,hit⟩, False.elim⟩), tiltWalk.mass_false]
    positivity

private theorem coeff_bound (n : ℕ) (hn : 497 ≤ n) (u : ℝ) (hu : 0 ≤ u) :
    2/√α + u/(α*√(n:ℝ)) ≤ 2/(764/1000:ℝ) + u/((584/1000:ℝ)*22) := by
  have ra : (764/1000:ℝ) ≤ √α := by
    rw [←Real.sqrt_sq (show 0 ≤ (764/1000:ℝ) by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith [α_bounds.1])
  have rn : (22:ℝ) ≤ √(n:ℝ) := by
    have hn' : (497:ℝ) ≤ n := by exact_mod_cast hn
    rw [←Real.sqrt_sq (show 0 ≤ (22:ℝ) by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  apply add_le_add (div_le_div_of_nonneg_left (by norm_num) (by norm_num) ra)
  apply div_le_div_of_nonneg_left hu (by norm_num)
  exact mul_le_mul α_bounds.1.le rn (by norm_num) α_pos.le

theorem first_survival (n : ℕ) (hn : 497 ≤ n) (x : ℝ) (hx : 0 ≤ x) :
    tiltWalk.survive n x ≤ (x+1)/√(n:ℝ)*(267/100) := by
  have hb := sharp_survive tiltWalk α 1 α x n α_pos (by norm_num) α_pos.le hx
    (by change -(1:ℝ) ≤ α ∧ α ≤ α; exact ⟨by linarith [α_pos], le_rfl⟩)
    (by change -(1:ℝ) ≤ -1 ∧ -1 ≤ α; exact ⟨le_rfl, by linarith [α_pos]⟩)
    tilt_var (by omega)
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (coeff_bound n hn α α_pos.le).trans ?_
  calc
    _ ≤ 2/(764/1000:ℝ) + (585/1000:ℝ)/((584/1000:ℝ)*22) :=
      add_le_add le_rfl (div_le_div_of_nonneg_right α_bounds.2.le (by norm_num))
    _ ≤ _ := by norm_num

theorem last_survival (n : ℕ) (hn : 497 ≤ n) (y : ℝ) (hy : 0 ≤ y) :
    tiltWalk.reversed.survive n y ≤ (y+α)/√(n:ℝ)*(270/100) := by
  have hb := sharp_survive tiltWalk.reversed α α 1 y n α_pos α_pos.le (by norm_num) hy
    (by change -α ≤ -α ∧ -α ≤ 1; exact ⟨le_rfl, by linarith [α_pos]⟩)
    (by change -α ≤ -(-1:ℝ) ∧ -(-1:ℝ) ≤ 1; constructor <;> linarith [α_pos])
    rev_var (by omega)
  have hα := α_pos
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (coeff_bound n hn 1 zero_le_one).trans (by norm_num)

theorem endpoint (n : ℕ) (hn : 1493 ≤ n) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    tiltWalk.mass n (fun s => tiltWalk.Good x s ∧ x+tiltWalk.displacement s=y) ≤
      33*(x+1)*(y+α)/(n*√(n:ℝ)) := by
  have hα := α_pos
  let q := n/3
  let m := n-2*q
  have split : q+m+q=n := by dsimp [q,m]; omega
  have hq : 497 ≤ q := by dsimp [q]; omega
  have qm : q ≤ m := by dsimp [q,m]; omega
  have hb := tiltWalk.mass_endpoint_bound q m q x y ((17/20)/√(m:ℝ))
    (middle_bound m (hq.trans qm))
  rw [split] at hb
  apply hb.trans
  have b := mul_le_mul (first_survival q hq x hx) (last_survival q hq y hy)
    (tiltWalk.reversed.survive_unit q y).1 (by positivity)
  apply (mul_le_mul_of_nonneg_right b (by positivity : (0:ℝ) ≤ (17/20)/√(m:ℝ))).trans
  have hqr : (497:ℝ) ≤ q := by exact_mod_cast hq
  have nq : (n:ℝ) ≤ (301/100:ℝ)*q := by
    have hn' : (n:ℝ) ≤ 3*(q:ℝ)+2 := by
      exact_mod_cast (show n ≤ 3*q+2 by dsimp [q]; omega)
    linarith
  have sq : √(n:ℝ) ≤ (87/50:ℝ)*√(q:ℝ) := by
    have h : (n:ℝ) ≤ (87/50:ℝ)^2*q := by linarith
    simpa only [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (show 0 ≤ (87/50:ℝ) by norm_num)]
      using Real.sqrt_le_sqrt h
  have sm : √(q:ℝ) ≤ √(m:ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast qm)
  have nn := mul_le_mul nq (sq.trans (mul_le_mul_of_nonneg_left sm (by norm_num)))
    (Real.sqrt_nonneg _) (by positivity : (0:ℝ) ≤ (301/100:ℝ)*q)
  have t : (n:ℝ)*√(n:ℝ) ≤ (301/100:ℝ)*(87/50)*(√(q:ℝ)*√(q:ℝ)*√(m:ℝ)) := by
    rw [Real.mul_self_sqrt (by positivity)]
    nlinarith
  have hpos : 0 < √(q:ℝ)*√(q:ℝ)*√(m:ℝ) := by
    have qm' : (q:ℝ) ≤ m := by exact_mod_cast qm
    have hpq : 0 < (q:ℝ) := by linarith
    have hpm : 0 < (m:ℝ) := hpq.trans_le qm'
    positivity
  have hnpos : 0 < (n:ℝ)*√(n:ℝ) := by
    have hn' : (1493:ℝ) ≤ n := by exact_mod_cast hn
    have hp : 0 < (n:ℝ) := by linarith
    positivity
  have eq :
      ((x+1)/√(q:ℝ)*(267/100))*((y+α)/√(q:ℝ)*(270/100))*((17/20)/√(m:ℝ)) =
      ((267/100:ℝ)*(270/100)*(17/20))*((x+1)*(y+α))/(√(q:ℝ)*√(q:ℝ)*√(m:ℝ)) := by
    field_simp
  rw [eq, div_le_div_iff₀ hpos hnpos]
  have s := mul_le_mul_of_nonneg_left t (show 0 ≤ ((267/100:ℝ)*(270/100)*(17/20))*((x+1)*(y+α)) by positivity)
  apply s.trans
  have c : (267/100:ℝ)*(270/100)*(17/20)*(301/100)*(87/50) ≤ 33 := by norm_num
  have cc := mul_le_mul_of_nonneg_right c
    (show 0 ≤ ((x+1)*(y+α))*(√(q:ℝ)*√(q:ℝ)*√(m:ℝ)) by positivity)
  convert cc using 1 <;> ring

end CollatzConjecture.RowZeroBallotEndpoint

#print axioms CollatzConjecture.RowZeroSharpBinomial.point_upper
#print axioms CollatzConjecture.RowZeroBallotEndpoint.endpoint
