import Mathlib.Analysis.SpecialFunctions.Stirling
import Collatz.Community.Ledger.SparseBallotWords

/-! Binomial point bounds for the weighted parity words. -/
namespace CollatzConjecture.SparseBallot

noncomputable def bernoulli (p : ℝ) (hp : 0 < p) (h1 : p < 1) : Walk where
  p := p
  left := -p
  right := 1-p
  p_nonneg := hp.le
  p_le_one := h1.le
  left_bound := by rw [abs_neg,abs_of_pos hp]; exact h1.le
  right_bound := by rw [abs_of_pos (sub_pos.mpr h1)]; linarith
  centered := by ring
  variance_pos := by
    have form : (1-p)*(-p)^2+p*(1-p)^2=p*(1-p) := by ring
    rw [form]
    positivity

def binomial (p : ℝ) (n k : ℕ) : ℝ := (n.choose k:ℝ)*p^k*(1-p)^(n-k)

theorem bernoulli_mass_count (p : ℝ) (hp : 0 < p) (h1 : p < 1) (n k : ℕ) :
    (bernoulli p hp h1).mass n (fun s => s.count true=k)=binomial p n k :=
  (bernoulli p hp h1).mass_count n k

theorem binomial_nonneg (p : ℝ) (hp : 0 < p) (h1 : p < 1) (n k : ℕ) :
    0 ≤ binomial p n k := by unfold binomial; positivity

theorem binomial_le_one (p : ℝ) (hp : 0 < p) (h1 : p < 1) (n k : ℕ) :
    binomial p n k ≤ 1 := by
  rw [←bernoulli_mass_count p hp h1]
  exact Walk.mass_le_one _ _ _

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

private theorem likelihoodFactor_lower {p D : ℝ} (hp : 0 < p) (h1 : p < 1) {n k : ℕ}
    (kp : 0 < k) (kn : k < n) (offset : |(k:ℝ)-p*n| ≤ D) :
    Real.exp (-(D^2/(p*(1-p)))) ≤ likelihoodFactor p n k := by
  have lp : 0 < n-k := Nat.sub_pos_of_lt kn
  have np : 0 < n := by omega
  have npR : 0 < (n:ℝ) := by exact_mod_cast np
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast np
  have gp := likelihoodFactor_pos hp h1 kp kn
  have kpR : 0 < (k:ℝ) := by exact_mod_cast kp
  have lpR : 0 < (↑(n-k):ℝ) := by exact_mod_cast lp
  have a : 0 < p*n/k := by positivity
  have b : 0 < (1-p)*n/(↑(n-k):ℝ) := by positivity
  have back {r : ℝ} (hr : 0 < r) : 1-r⁻¹ ≤ Real.log r := by
    have raw := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
    rw [Real.log_inv] at raw
    linarith
  have lower : -(D^2/(p*(1-p))) ≤ Real.log (likelihoodFactor p n k) := by
    unfold likelihoodFactor
    rw [Real.log_mul (pow_ne_zero _ a.ne') (pow_ne_zero _ b.ne'),Real.log_pow,Real.log_pow]
    have f := mul_le_mul_of_nonneg_left (back a) kpR.le
    have s := mul_le_mul_of_nonneg_left (back b) lpR.le
    have parts : (k:ℝ)*(1-(p*n/k)⁻¹)+(↑(n-k):ℝ)*(1-((1-p)*n/(↑(n-k):ℝ))⁻¹)=
        -(((k:ℝ)-p*n)^2/(p*(1-p)*n)) := by
      rw [Nat.cast_sub kn.le]
      field_simp
      ring
    have t := add_le_add f s
    rw [parts] at t
    have square : ((k:ℝ)-p*n)^2 ≤ D^2 := by
      rw [←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) offset _
    have qpos : 0 < p*(1-p) := by positivity
    have quot : ((k:ℝ)-p*n)^2/(p*(1-p)*n) ≤ D^2/(p*(1-p)) := by
      rw [div_le_div_iff₀ (by positivity : 0 < p*(1-p)*n) qpos]
      exact (mul_le_mul_of_nonneg_right square qpos.le).trans
        (by
          have t := mul_le_mul_of_nonneg_left n1 (show 0 ≤ D^2*(p*(1-p)) by positivity)
          nlinarith)
    linarith
  simpa only [Real.exp_log gp] using Real.exp_le_exp.mpr lower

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

private theorem coefficient_bounds :
    ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ (n k : ℕ), 0 < k → k < n →
      lo ≤ Stirling.stirlingSeq n/(Stirling.stirlingSeq k*Stirling.stirlingSeq (n-k)) ∧
      Stirling.stirlingSeq n/(Stirling.stirlingSeq k*Stirling.stirlingSeq (n-k)) ≤ hi := by
  obtain ⟨a,ap,lower⟩ := Stirling.stirlingSeq'_bounded_by_pos_constant
  let b := Stirling.stirlingSeq 1
  have bp : 0 < b := Stirling.stirlingSeq'_pos 0
  have bound (t : ℕ) (tp : 0 < t) : a ≤ Stirling.stirlingSeq t ∧ Stirling.stirlingSeq t ≤ b := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero tp.ne'
    exact ⟨lower r,Stirling.stirlingSeq'_antitone (Nat.zero_le r)⟩
  refine ⟨a/(b*b),b/(a*a),by positivity,by positivity,?_⟩
  intro n k kp kn
  have hN := bound n (by omega)
  have hK := bound k kp
  have hL := bound (n-k) (by omega)
  have kpos := ap.trans_le hK.1
  have lpos := ap.trans_le hL.1
  have kl := mul_pos kpos lpos
  constructor
  · rw [div_le_div_iff₀ (mul_pos bp bp) kl]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hK.2 hL.2 lpos.le bp.le) ap.le).trans
      (mul_le_mul_of_nonneg_right hN.1 (by positivity))
  · rw [div_le_div_iff₀ kl (mul_pos ap ap)]
    exact (mul_le_mul_of_nonneg_right hN.2 (by positivity)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul hK.1 hL.1 ap.le kpos.le) bp.le)

private theorem width_nonneg (n k : ℕ) : 0 ≤ width n k := Real.sqrt_nonneg _

private theorem width_rescaled (n k : ℕ) : width n k*Real.sqrt ((n:ℝ)+1)=
    Real.sqrt (((n:ℝ)*((n:ℝ)+1))/(2*k*(n-k:ℕ))) := by
  unfold width
  rw [←Real.sqrt_mul (by positivity)]
  congr 1
  ring

private theorem width_upper {n k : ℕ} {c : ℝ} (cp : 0 < c) (kp : 0 < k) (kn : k < n)
    (hk : c*n ≤ k) (hl : c*n ≤ (n-k:ℕ)) : width n k ≤ (1/c)/Real.sqrt ((n:ℝ)+1) := by
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have lp : 0 < n-k := by omega
  rw [le_div_iff₀ (by positivity),width_rescaled]
  have rad : (n:ℝ)*((n:ℝ)+1)/(2*k*(n-k:ℕ)) ≤ (1/c)^2 := by
    rw [div_le_iff₀ (by positivity)]
    have cover := mul_le_mul hk hl (by positivity) (by positivity : 0 ≤ (k:ℝ))
    have key := mul_le_mul_of_nonneg_left cover (show 0 ≤ (1/c)^2*2 by positivity)
    have eq : (1/c)^2*2*((c*(n:ℝ))*(c*n))=2*(n:ℝ)^2 := by field_simp
    rw [eq] at key
    have t := mul_le_mul_of_nonneg_left n1 (show 0 ≤ (n:ℝ) by positivity)
    nlinarith
  simpa only [Real.sqrt_sq (by positivity : 0 ≤ (1:ℝ)/c)] using Real.sqrt_le_sqrt rad

private theorem width_lower {n k : ℕ} (kp : 0 < k) (kn : k < n) :
    (1/2:ℝ)/Real.sqrt ((n:ℝ)+1) ≤ width n k := by
  have lp : 0 < n-k := by omega
  have kpR : 0 < (k:ℝ) := by positivity
  have klR : 0 < ((n-k:ℕ):ℝ) := by exact_mod_cast lp
  rw [div_le_iff₀ (by positivity),width_rescaled]
  have rad : (1/2:ℝ)^2 ≤ (n:ℝ)*((n:ℝ)+1)/(2*k*(n-k:ℕ)) := by
    rw [le_div_iff₀ (by positivity)]
    have cover := mul_le_mul (show (k:ℝ) ≤ n by exact_mod_cast kn.le)
      (show ((n-k:ℕ):ℝ) ≤ n by exact_mod_cast Nat.sub_le n k) klR.le (by positivity : 0 ≤ (n:ℝ))
    nlinarith [sq_nonneg (n:ℝ)]
  simpa only [Real.sqrt_sq (by positivity : 0 ≤ (1/2:ℝ))] using Real.sqrt_le_sqrt rad

/-- Uniform exact-endpoint upper bound for any number of successes. -/
theorem binomial_upper (p : ℝ) (hp : 0 < p) (h1 : p < 1) :
    ∃ C > 0, ∀ n k : ℕ, binomial p n k ≤ C/Real.sqrt ((n:ℝ)+1) := by
  obtain ⟨lo,hi,lop,hip,bounds⟩ := coefficient_bounds
  let c := min (p/2) ((1-p)/2)
  have cp : 0 < c := lt_min (by positivity) (by positivity)
  obtain ⟨N,bigN⟩ := exists_nat_ge (2/p+2/(1-p)+1)
  let C := max (hi/c) (Real.sqrt ((N:ℝ)+1))
  have Cl : hi/c ≤ C := le_max_left _ _
  have Cr : Real.sqrt ((N:ℝ)+1) ≤ C := le_max_right _ _
  refine ⟨C,(div_pos hip cp).trans_le Cl,?_⟩
  intro n k
  by_cases large : N ≤ n
  · obtain ⟨m,mn,close,mode⟩ := binomial_mode p hp h1 n
    have nLarge := bigN.trans (show (N:ℝ) ≤ n by exact_mod_cast large)
    have near := abs_le.mp close
    have left : 2 ≤ (n:ℝ)*p := (div_le_iff₀ hp).mp (by linarith [show 0 ≤ 2/(1-p) by positivity])
    have right : 2 ≤ (n:ℝ)*(1-p) :=
      (div_le_iff₀ (sub_pos.mpr h1)).mp (by linarith [show 0 ≤ 2/p by positivity])
    have mBound : (p/2)*(n:ℝ) ≤ m := by nlinarith
    have lBound : ((1-p)/2)*(n:ℝ) ≤ ((n-m:ℕ):ℝ) := by
      rw [Nat.cast_sub mn]
      nlinarith
    have ml : 0 < m := by
      have growing : 0 < (p/2)*(n:ℝ) := by
        have np : 0 < (n:ℝ) := by linarith [show 0 < 2/p by positivity,show 0 < 2/(1-p) by positivity]
        positivity
      exact_mod_cast growing.trans_le mBound
    have lt : m < n := by
      have growing : 0 < ((1-p)/2)*(n:ℝ) := by
        have np : 0 < (n:ℝ) := by linarith [show 0 < 2/p by positivity,show 0 < 2/(1-p) by positivity]
        positivity
      have diff : 0 < n-m := by exact_mod_cast growing.trans_le lBound
      omega
    have widths := width_upper cp ml lt
      ((mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity : 0 ≤ (n:ℝ))).trans mBound)
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity : 0 ≤ (n:ℝ))).trans lBound)
    apply (mode k).trans
    rw [binomial_stirling p ml lt]
    have step₁ := mul_le_mul (bounds n m ml lt).2 widths (width_nonneg n m) hip.le
    have step₂ := mul_le_mul step₁ (likelihoodFactor_le_one hp h1 ml lt) (likelihoodFactor_pos hp h1 ml lt).le
      (by positivity : 0 ≤ hi*(1/c/Real.sqrt ((n:ℝ)+1)))
    apply step₂.trans
    rw [mul_one,←mul_div_assoc,←mul_div_assoc hi 1 c,mul_one]
    exact div_le_div_of_nonneg_right Cl (Real.sqrt_nonneg _)
  · apply (binomial_le_one p hp h1 n k).trans
    rw [le_div_iff₀ (by positivity),one_mul]
    exact (Real.sqrt_le_sqrt (by
      have cast : (n:ℝ) ≤ N := by exact_mod_cast (show n ≤ N by omega)
      linarith)).trans Cr

/-- Positive exact-endpoint mass at bounded distance from the tilted mean. -/
theorem binomial_lower (p : ℝ) (hp : 0 < p) (h1 : p < 1) (D : ℝ) :
    ∃ c > 0, ∀ n k : ℕ, 0 < k → k < n → |(k:ℝ)-p*n| ≤ D →
      c/Real.sqrt ((n:ℝ)+1) ≤ binomial p n k := by
  obtain ⟨lo,hi,lop,hip,bounds⟩ := coefficient_bounds
  let E := Real.exp (-(D^2/(p*(1-p))))
  have Ep : 0 < E := Real.exp_pos _
  refine ⟨lo*(1/2)*E,by positivity,?_⟩
  intro n k kp kn near
  rw [binomial_stirling p kp kn]
  have step₁ := mul_le_mul (bounds n k kp kn).1 (width_lower kp kn)
    (by positivity : 0 ≤ (1/2:ℝ)/Real.sqrt ((n:ℝ)+1))
    (lop.trans_le (bounds n k kp kn).1).le
  have step₂ := mul_le_mul step₁ (likelihoodFactor_lower hp h1 kp kn near) Ep.le
    (mul_nonneg (lop.trans_le (bounds n k kp kn).1).le (width_nonneg n k))
  simpa only [mul_div_assoc',mul_div_right_comm] using step₂

#print axioms bernoulli_mass_count
#print axioms likelihoodFactor_lower
#print axioms binomial_stirling
#print axioms binomial_upper
#print axioms binomial_lower

end CollatzConjecture.SparseBallot
