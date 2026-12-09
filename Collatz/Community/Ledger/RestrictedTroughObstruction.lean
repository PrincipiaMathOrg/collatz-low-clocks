import Collatz.Community.Ledger.CompleteRunNormalization
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
namespace CollatzConjecture.RestrictedTroughFinite
open CompleteRunNormalization

/-- Exact finite complete run: integer ascent cofactor and actual descending
steps. This definition has NO periodicity or cycle hypothesis. -/
structure CompleteRun (Q R : ℕ) where
  u : ℕ
  v : ℕ
  a : ℕ
  upos : 0 < u
  vpos : 0 < v
  apos : 0 < a
  aodd : Odd a
  nodes : ℕ → ℕ
  exponents : ℕ → ℕ
  descends : Descends nodes exponents v
  source : Q+1=2^(u+1)*a
  peak : nodes 0+1=2*3^u*a
  terminal : nodes v=R

def CompleteRun.S {Q R : ℕ} (r : CompleteRun Q R) : ℕ := valuationSum r.exponents r.v

theorem theta_lt_rational : theta < 317/200 := by
  have hp : (3 : ℝ)^200 < 2^317 := by norm_num
  have hh := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity : (0 : ℝ) < 3^200) hp
  have hn : (200 : ℝ)*theta < 317 := by
    simpa [Real.logb_pow,theta] using hh
  linarith

theorem clock_le_iff (Q H : ℕ) : clock Q ≤ (H : ℝ) ↔ Q+1 ≤ 2^H := by
  have he : Real.logb 2 ((2 : ℝ)^H)=(H : ℝ) := by simp [Real.logb_pow]
  rw [←he]
  change Real.logb 2 ((Q : ℝ)+1) ≤ Real.logb 2 ((2 : ℝ)^H) ↔ _
  rw [Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity) (by positivity)]
  norm_cast

theorem clock_gt_of_floor {Q H : ℕ} (h : 2^H < Q) : (H : ℝ) < clock Q := by
  have hp : (2 : ℝ)^H < (Q : ℝ)+1 := by exact_mod_cast (by omega : 2^H < Q+1)
  have hh := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity : (0 : ℝ) < 2^H) hp
  simpa only [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),mul_one,clock] using hh

theorem CompleteRun.source_clock_lower {Q R : ℕ} (r : CompleteRun Q R) :
    (r.u : ℝ)+1 ≤ clock Q := by
  have hn : 2^(r.u+1) ≤ Q+1 := by
    rw [r.source]
    have h1 : 1 ≤ r.a := r.apos
    nlinarith [Nat.mul_le_mul_left (2^(r.u+1)) h1]
  have hr : (2 : ℝ)^(r.u+1) ≤ (Q : ℝ)+1 := by exact_mod_cast hn
  have hh := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity) (by positivity)).mpr hr
  simpa [Real.logb_pow,clock] using hh

theorem CompleteRun.peak_clock {Q R : ℕ} (r : CompleteRun Q R) :
    clock (r.nodes 0)=clock Q+(theta-1)*(r.u : ℝ) := by
  have hs : (Q : ℝ)+1=(2 : ℝ)^(r.u+1)*(r.a : ℝ) := by exact_mod_cast r.source
  have hp : (r.nodes 0 : ℝ)+1=2*(3 : ℝ)^r.u*(r.a : ℝ) := by exact_mod_cast r.peak
  have ha : (r.a : ℝ) ≠ 0 := by exact_mod_cast r.apos.ne'
  unfold clock
  rw [hs,hp,Real.logb_mul (by positivity) ha,Real.logb_mul (by positivity) ha,
    Real.logb_mul (by norm_num) (by positivity),Real.logb_pow,Real.logb_pow]
  norm_num [theta]
  ring

theorem CompleteRun.valuation_lower {Q R : ℕ} (r : CompleteRun Q R) : 2*r.v ≤ r.S :=
  CompleteRunNormalization.valuation_lower r.exponents r.v (fun k hk => (r.descends k hk).1)

/-- Uniform descent loss from the existing exact composed-error theorem.
The terminal floor suffices; no convergence or Growth input occurs. -/
theorem CompleteRun.descent_clock {Q R : ℕ} (r : CompleteRun Q R) (hR : 2^71 < R) :
    clock R < clock (r.nodes 0)-(r.S : ℝ)+(159/100)*(r.v : ℝ) := by
  have hy : 2 ≤ r.nodes r.v := by rw [r.terminal];omega
  have he := excess_bounds r.nodes r.exponents r.v r.descends r.vpos hy
  have hfloor : (2 : ℝ)^71 < (R : ℝ) := by exact_mod_cast hR
  have hlog : (69/100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hden : (400 : ℝ) < ((R : ℝ)-1)*Real.log 2 := by
    have hbig : (1000 : ℝ) < 2^71 := by norm_num
    nlinarith
  have hE : excess r.nodes r.exponents r.v < (1/200 : ℝ) := by
    apply lt_of_le_of_lt he.2
    rw [r.terminal]
    apply (div_lt_iff₀ (by linarith : 0 < ((R : ℝ)-1)*Real.log 2)).mpr
    nlinarith
  have hv : (0 : ℝ) < r.v := by exact_mod_cast r.vpos
  have hv1 : (1 : ℝ) ≤ r.v := by exact_mod_cast r.vpos
  have ht := mul_lt_mul_of_pos_right theta_lt_rational hv
  have hsmall : (1/200 : ℝ) ≤ (1/200)*(r.v : ℝ) := by linarith
  unfold excess at hE
  rw [r.terminal] at hE
  change clock R < clock (r.nodes 0)-(valuationSum r.exponents r.v : ℝ)+(159/100)*(r.v : ℝ)
  linarith only [hE,ht,hsmall]

theorem CompleteRun.clock_step {Q R : ℕ} (r : CompleteRun Q R) (hR : 2^71 < R) :
    clock R < clock Q+(117/200)*(r.u : ℝ)-(r.S : ℝ)+(159/100)*(r.v : ℝ) := by
  have hd := r.descent_clock hR
  rw [r.peak_clock] at hd
  have hu : (0 : ℝ) < r.u := by exact_mod_cast r.upos
  have ht := mul_lt_mul_of_pos_right (sub_lt_sub_right theta_lt_rational 1) hu
  norm_num at ht
  linarith only [hd,ht]

theorem CompleteRun.clock_step_one_loss {Q R : ℕ} (r : CompleteRun Q R) (hR : 2^71 < R) :
    clock R < clock Q+(117/200)*(r.u : ℝ)-41/100 := by
  have hs := r.clock_step hR
  have hv : (1 : ℝ) ≤ r.v := by exact_mod_cast r.vpos
  have hval : (2 : ℝ)*(r.v : ℝ) ≤ r.S := by exact_mod_cast r.valuation_lower
  linarith only [hs,hv,hval]

#print axioms theta_lt_rational
#print axioms CompleteRun.peak_clock
#print axioms CompleteRun.clock_step
end CollatzConjecture.RestrictedTroughFinite


/-! Original canonical-edge constructor and finite-run/log lemmas above/below
retain their original authors credit; only namespaces avoid standalone imports. -/
noncomputable section
namespace CollatzConjecture.RestrictedTroughFinite

open HeavyCyclic HercherFloor HercherThreeRise ActualTrueTrough CompleteRunNormalization

variable (w : List ℕ) [NeZero (heavy w).card]
variable (ha : ∀ a∈w, 0<a) (hd : 0<cycleDenominator w)
  (hi : (cycleRoot w).den=1)
include ha hd hi

/-- The canonical actual edge supplies EVERY field of the existing finite
CompleteRun model; no new complete-run, oddness or master premise is assumed. -/
def of_actual_edge (s : Fin (heavy w).card) {b j : ℕ} (hedge : edge w s b j) :
    CompleteRun (endpoint w (phase w s b)) (endpoint w (phase w s j)) where
  u := rise w s b-1
  v := j-b
  a := cofactor w (phase w s b)
  upos := by
    have hr : 2≤rise w s b := hedge.2.1
    omega
  vpos := Nat.sub_pos_of_lt hedge.1
  apos := (cofactor_spec w ha hd hi (phase w s b)).1
  aodd := by
    refine ⟨cofactor w (phase w s b)/2, ?_⟩
    have ho := cofactor_odd w ha hd hi (phase w s b)
    omega
  nodes := descentNodes w s b
  exponents := descentValuations w s b
  descends := edge_descends w ha hd hi s hedge
  source := by
    rw [Nat.sub_add_cancel (show 1≤rise w s b from rise_pos w s b)]
    exact (cofactor_spec w ha hd hi (phase w s b)).2
  peak := by
    simpa only [descentNodes,ite_true,rise] using
      actual_peak_cofactor w ha hd hi (phase w s b)
  terminal := edge_terminal w s hedge

end CollatzConjecture.RestrictedTroughFinite

set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096
namespace CollatzConjecture.RestrictedTroughObstruction
open RestrictedTroughFinite CompleteRunNormalization

/-- Exact restricted descent at EVERY step, not merely a total-budget label. -/
def Restricted {Q R : ℕ} (r : CompleteRun Q R) : Prop :=
  ∀ i < r.v,r.exponents i=2

theorem theta_lower : (19/12 : ℝ) ≤ theta := by
  have h := HercherFloor.delta_bounds.1
  change (HercherFloor.deltaLo : ℝ) ≤ theta at h
  norm_num [HercherFloor.deltaLo] at h
  linarith

theorem peak_ge_two {Q R : ℕ} (r : CompleteRun Q R) : 2 ≤ r.nodes 0 := by
  have hpow : 3^1 ≤ (3 : ℕ)^r.u := pow_le_pow_right₀ (by norm_num) r.upos
  norm_num at hpow
  have hmul := Nat.mul_le_mul hpow (show 1 ≤ r.a from r.apos)
  have hp := r.peak
  nlinarith

theorem restricted_nodes_ge_two {Q R : ℕ} (r : CompleteRun Q R) (hr : Restricted r) :
    ∀ i ≤ r.v,2 ≤ r.nodes i := by
  intro i hi
  induction i with
  | zero => exact peak_ge_two r
  | succ i ih =>
    have hi' : i < r.v := by omega
    have hstep := (r.descends i hi').2
    rw [hr i hi'] at hstep
    norm_num at hstep
    have hprev := ih (by omega)
    nlinarith

theorem centered_two (x e : ℕ → ℕ) (n : ℕ) :
    Descends x e n → (∀ i < n,e i=2) →
      (4 : ℤ)^n*((x n : ℤ)-1)=3^n*((x 0 : ℤ)-1) := by
  induction n with
  | zero => intros;simp
  | succ n ih =>
    intro hd he
    have hdn : Descends x e n := fun i hi => hd i (by omega)
    have hen : ∀ i < n,e i=2 := fun i hi => he i (by omega)
    have hs := (hd n (Nat.lt_succ_self n)).2
    rw [he n (Nat.lt_succ_self n)] at hs
    norm_num at hs
    have hsZ : 3*(x n : ℤ)+1=4*(x (n+1) : ℤ) := by exact_mod_cast hs
    have hcenter : 4*((x (n+1) : ℤ)-1)=3*((x n : ℤ)-1) := by linarith
    calc
      (4 : ℤ)^(n+1)*((x (n+1) : ℤ)-1)=4^n*(4*((x (n+1) : ℤ)-1)) := by ring
      _ = 4^n*(3*((x n : ℤ)-1)) := by rw [hcenter]
      _ = 3*(4^n*((x n : ℤ)-1)) := by ring
      _ = 3*(3^n*((x 0 : ℤ)-1)) := by rw [ih hdn hen]
      _ = 3^(n+1)*((x 0 : ℤ)-1) := by ring

theorem restricted_centered {P Q : ℕ} (r : CompleteRun P Q) (hr : Restricted r) :
    4^r.v*(Q-1)=3^r.v*(r.nodes 0-1) := by
  have h := centered_two r.nodes r.exponents r.v r.descends hr
  rw [r.terminal] at h
  have hQ : 1 ≤ Q := by
    have h2 := restricted_nodes_ge_two r hr r.v le_rfl
    rw [r.terminal] at h2
    omega
  have hp : 1 ≤ r.nodes 0 := (by norm_num : 1 ≤ 2).trans (peak_ge_two r)
  have hcQ : ((Q-1 : ℕ) : ℤ)=(Q : ℤ)-1 := by rw [Nat.cast_sub hQ,Nat.cast_one]
  have hcp : ((r.nodes 0-1 : ℕ) : ℤ)=(r.nodes 0 : ℤ)-1 := by
    rw [Nat.cast_sub hp,Nat.cast_one]
  rw [←hcQ,←hcp] at h
  exact_mod_cast h

theorem restricted_sum {P Q : ℕ} (r : CompleteRun P Q) (hr : Restricted r) :
    r.S=2*r.v := by
  unfold CompleteRun.S valuationSum
  calc
    (∑ i∈Finset.range r.v,r.exponents i)=∑ _i∈Finset.range r.v,2 := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hr i (Finset.mem_range.mp hi)
    _ = 2*r.v := by simp [mul_comm]

/-- The backward high trough forces at least32 actual valuation-two steps.
No finite convergence floor or cycle hypothesis is needed. -/
theorem backward_length {P Q : ℕ} (r : CompleteRun P Q) (hr : Restricted r)
    (hP : (88 : ℝ) < clock P) (hQ : clock Q ≤ 75) : 32 ≤ r.v := by
  have hfloor : 2 ≤ r.nodes r.v := restricted_nodes_ge_two r hr r.v le_rfl
  have hE := (excess_bounds r.nodes r.exponents r.v r.descends r.vpos hfloor).1
  unfold excess at hE
  rw [r.terminal] at hE
  change 0 ≤ (r.S : ℝ)-theta*(r.v : ℝ)-clock (r.nodes 0)+clock Q at hE
  rw [restricted_sum r hr,Nat.cast_mul,Nat.cast_ofNat] at hE
  have hpeak := r.peak_clock
  have hgain : 0 ≤ (theta-1)*(r.u : ℝ) := by
    exact mul_nonneg (by linarith [theta_bounds.1]) (Nat.cast_nonneg _)
  have hdrop : (13 : ℝ) < (2-theta)*(r.v : ℝ) := by linarith
  have hu := mul_le_mul_of_nonneg_right (sub_le_sub_left theta_lower 2) (Nat.cast_nonneg r.v)
  by_contra hv
  have hv31 : (r.v : ℝ) ≤ 31 := by exact_mod_cast (by omega : r.v ≤ 31)
  linarith

/-- A high successor after a low trough forces a44-step maximal ascent. -/
theorem forward_length {Q R : ℕ} (r : CompleteRun Q R)
    (hQ : clock Q ≤ 75) (hR : (100 : ℝ) < clock R) : 44 ≤ r.u := by
  have hf : 2^99 ≤ R := floor_of_clock hR.le
  have hlarge : 2^71 < R := lt_of_lt_of_le (by decide : (2 : ℕ)^71 < 2^99) hf
  have hstep := r.clock_step_one_loss hlarge
  by_contra hu
  have hu43 : (r.u : ℝ) ≤ 43 := by exact_mod_cast (by omega : r.u ≤ 43)
  linarith

theorem same_trough_divisibility {P Q R : ℕ} (back : CompleteRun P Q)
    (forth : CompleteRun Q R) (hr : Restricted back)
    (hP : (88 : ℝ) < clock P) (hQ : clock Q ≤ 75) (hR : (100 : ℝ) < clock R) :
    2^45 ∣ Q+1 ∧ 3^32 ∣ Q-1 := by
  have hu := forward_length forth hQ hR
  have hv := backward_length back hr hP hQ
  constructor
  · rw [forth.source]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 45 ≤ forth.u+1)) _
  · have hcenter := restricted_centered back hr
    have hdiv : 3^32 ∣ 4^back.v*(Q-1) := by
      rw [hcenter]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 3 hv) _
    have hc : Nat.Coprime (3^32) (4^back.v) :=
      ((by decide : Nat.Coprime 3 4).pow_left 32).pow_right back.v
    exact hc.dvd_of_dvd_mul_left hdiv

theorem same_trough_congruences {P Q R : ℕ} (back : CompleteRun P Q)
    (forth : CompleteRun Q R) (hr : Restricted back)
    (hP : (88 : ℝ) < clock P) (hQ : clock Q ≤ 75) (hR : (100 : ℝ) < clock R) :
    Q%2^45=2^45-1 ∧ Q%3^32=1 := by
  obtain ⟨h2,h3⟩ := same_trough_divisibility back forth hr hP hQ hR
  have hQpos : 1 ≤ Q := by
    have h2 := restricted_nodes_ge_two back hr back.v le_rfl
    rw [back.terminal] at h2
    omega
  constructor
  · have hm := Nat.dvd_iff_mod_eq_zero.mp h2
    have hb := Nat.mod_lt Q (by decide : 0 < (2 : ℕ)^45)
    norm_num only [Nat.reducePow] at hm hb ⊢
    omega
  · obtain ⟨t,ht⟩ := h3
    have heq : Q=3^32*t+1 := by omega
    rw [heq]
    simp

/-- Port of the requesting author's existing CRT leaf, credited to
QNC.OrbitRestrictions.RunArithmetic.restricted_trough_lower_bound. -/
theorem crt_lower_bound (Q : ℕ) (h2 : Q%2^45=2^45-1) (h3 : Q%3^32=1) :
    23084686258335715281449517055 ≤ Q := by
  let A : ℕ := 23084686258335715281449517055
  have hA2 : A%2^45=2^45-1 := by decide
  have hA3 : A%3^32=1 := by decide
  have hm : Nat.ModEq (2^45) Q A := h2.trans hA2.symm
  have hn : Nat.ModEq (3^32) Q A := h3.trans hA3.symm
  have he := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime (2^45) (3^32))).mp ⟨hm,hn⟩
  have ha : A%((2^45)*(3^32))=A := by decide
  change Q%((2^45)*(3^32))=A%((2^45)*(3^32)) at he
  rw [ha] at he
  calc
    A=Q%((2^45)*(3^32)) := he.symm
    _ ≤ Q := Nat.mod_le Q _

set_option maxHeartbeats 10000000 in
theorem no_restricted_high_low_high {P Q R : ℕ} (back : CompleteRun P Q)
    (forth : CompleteRun Q R) (hr : Restricted back)
    (hP : (88 : ℝ) < clock P) (hQ : clock Q ≤ 75) (hR : (100 : ℝ) < clock R) : False := by
  obtain ⟨h2,h3⟩ := same_trough_congruences back forth hr hP hQ hR
  have hlo := crt_lower_bound Q h2 h3
  have hhi := (clock_le_iff Q 75).mp hQ
  have hsmall : Q < 2^75 := lt_of_lt_of_le (Nat.lt_succ_self Q) hhi
  exact (not_lt_of_ge hlo) (hsmall.trans (by decide))

section Actual
open HeavyCyclic HercherFloor HercherThreeRise ActualTrueTrough
variable (w : List ℕ) [NeZero (heavy w).card]
variable (ha : ∀ a∈w,0 < a) (hd : 0 < cycleDenominator w)
  (hi : (cycleRoot w).den=1)
include ha hd hi

/-- BOTH congruences refer to the literal SAME middle actual phase. The
chronology may wrap around the cycle; no separate predecessor root is used. -/
theorem actual_same_trough_congruences (s : Fin (heavy w).card) {b j k : ℕ}
    (he0 : edge w s b j) (he1 : edge w s j k)
    (hval : ∀ i < j-b,descentValuations w s b i=2)
    (hb : (88 : ℝ) < height w s b) (hj : height w s j ≤ 75)
    (hk : (100 : ℝ) < height w s k) :
    endpoint w (phase w s j)%2^45=2^45-1 ∧
      endpoint w (phase w s j)%3^32=1 := by
  have hb' : (88 : ℝ) < clock (endpoint w (phase w s b)) := by
    simpa only [height,actualClock,clock] using hb
  have hj' : clock (endpoint w (phase w s j)) ≤ 75 := by
    simpa only [height,actualClock,clock] using hj
  have hk' : (100 : ℝ) < clock (endpoint w (phase w s k)) := by
    simpa only [height,actualClock,clock] using hk
  exact same_trough_congruences (of_actual_edge w ha hd hi s he0)
    (of_actual_edge w ha hd hi s he1) hval hb' hj' hk'

/-- This discharges the arithmetic leaf requested for the restricted r316
filter. Obtaining its three height premises in that filter is separate. -/
theorem actual_triple_impossible (s : Fin (heavy w).card) {b j k : ℕ}
    (he0 : edge w s b j) (he1 : edge w s j k)
    (hval : ∀ i < j-b,descentValuations w s b i=2)
    (hb : (88 : ℝ) < height w s b) (hj : height w s j ≤ 75)
    (hk : (100 : ℝ) < height w s k) : False := by
  obtain ⟨h2,h3⟩ := actual_same_trough_congruences w ha hd hi s he0 he1 hval hb hj hk
  have hlo := crt_lower_bound (endpoint w (phase w s j)) h2 h3
  have hj' : clock (endpoint w (phase w s j)) ≤ 75 := by
    simpa only [height,actualClock,clock] using hj
  have hhi := (clock_le_iff _ 75).mp hj'
  have hsmall : endpoint w (phase w s j) < 2^75 :=
    lt_of_lt_of_le (Nat.lt_succ_self _) hhi
  exact (not_lt_of_ge hlo) (hsmall.trans (by decide))
end Actual

#print axioms backward_length
#print axioms forward_length
#print axioms same_trough_congruences
#print axioms no_restricted_high_low_high
#print axioms actual_same_trough_congruences
#print axioms actual_triple_impossible
end CollatzConjecture.RestrictedTroughObstruction
