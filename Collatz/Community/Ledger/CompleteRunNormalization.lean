import Collatz.Community.Ledger.ActualSingleContraction
import Collatz.Community.Ledger.ActualLastLowTrough
import Collatz.Community.Ledger.Paper206TwoRiseDischarge

/-!
# Actual complete-run input for the forward Padé domain

The complete-run normalization is source277 section2 mathematics.
Existing actual-cycle, cofactor and one-contraction authors retain credit.
This file derives the multi-contraction master and domain from actual
integer steps; it does not assume the abstract Padé master or Growth.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 25000

namespace CollatzConjecture.CompleteRunNormalization
open Finset
noncomputable section

def valuationSum (e : ℕ → ℕ) (n : ℕ) : ℕ := ∑ k ∈ range n,e k

def intercept (e : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 3*intercept e n+2^valuationSum e n

/-- Actual integer Syracuse-step equalities with every descent valuation>=2.
The cycle adapter below supplies these from the canonical integral-word API. -/
def Descends (x e : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ k<n, 2≤e k ∧ 3*x k+1=2^(e k)*x (k+1)

theorem valuationSum_succ (e : ℕ → ℕ) (n : ℕ) :
    valuationSum e (n+1)=valuationSum e n+e n := by
  simp only [valuationSum,sum_range_succ]

theorem Descends.mono {x e : ℕ → ℕ} {n m : ℕ}
    (h : Descends x e n) (hm : m≤n) : Descends x e m :=
  fun k hk => h k (hk.trans_le hm)

theorem composed (x e : ℕ → ℕ) (n : ℕ) : Descends x e n →
    2^valuationSum e n*x n=3^n*x 0+intercept e n := by
  induction n with
  | zero => intro _;simp [valuationSum,intercept]
  | succ n ih =>
    intro h
    have hn := ih (h.mono (Nat.le_succ n))
    have he := (h n (Nat.lt_succ_self n)).2
    rw [valuationSum_succ,pow_add,intercept,pow_succ]
    calc
      (2^valuationSum e n*2^e n)*x (n+1) =
          2^valuationSum e n*(2^e n*x (n+1)) := by ring
      _ = 2^valuationSum e n*(3*x n+1) := by rw [←he]
      _ = 3*(2^valuationSum e n*x n)+2^valuationSum e n := by ring
      _ = 3*(3^n*x 0+intercept e n)+2^valuationSum e n := by rw [hn]
      _ = _ := by ring

theorem valuation_lower (e : ℕ → ℕ) (n : ℕ) :
    (∀ k<n,2≤e k) → 2*n≤valuationSum e n := by
  induction n with
  | zero => intro _;simp [valuationSum]
  | succ n ih =>
    intro he
    have hn := ih (fun k hk => he k (by omega))
    have hh := he n (Nat.lt_succ_self n)
    rw [valuationSum_succ]
    omega

/-- The bound is uniform in descent length and in every valuation. -/
theorem intercept_bound (e : ℕ → ℕ) (n : ℕ) :
    (∀ k<n,2≤e k) → 3^n+intercept e n≤2^valuationSum e n := by
  induction n with
  | zero => intro _;simp [valuationSum,intercept]
  | succ n ih =>
    intro he
    have hn := ih (fun k hk => he k (by omega))
    have hp : 4≤(2:ℕ)^e n := by
      simpa using pow_le_pow_right₀ (by decide : (1:ℕ)≤2) (he n (Nat.lt_succ_self n))
    rw [intercept,valuationSum_succ,pow_succ]
    calc
      3^n*3+(3*intercept e n+2^valuationSum e n) =
          3*(3^n+intercept e n)+2^valuationSum e n := by ring
      _ ≤ 3*2^valuationSum e n+2^valuationSum e n :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 3 hn) _
      _ = 4*2^valuationSum e n := by ring
      _ ≤ 2^e n*2^valuationSum e n := Nat.mul_le_mul_right _ hp
      _ = 2^(valuationSum e n+e n) := by rw [pow_add];ring

theorem intercept_pos (e : ℕ → ℕ) (n : ℕ) (hn : 0<n) : 0 < intercept e n := by
  cases n with
  | zero => omega
  | succ n => simp only [intercept];positivity

theorem step_nonincreasing {a b e : ℕ} (he : 2≤e) (hs : 3*a+1=2^e*b) : b≤a := by
  have hp : 4≤(2:ℕ)^e := by
    simpa using pow_le_pow_right₀ (by decide : (1:ℕ)≤2) he
  have hh := Nat.mul_le_mul_right b hp
  rw [←hs] at hh
  omega

theorem target_le_source (x e : ℕ → ℕ) (n : ℕ) : Descends x e n → x n≤x 0 := by
  induction n with
  | zero => intro _;exact le_rfl
  | succ n ih =>
    intro h
    have hp := h n (Nat.lt_succ_self n)
    exact (step_nonincreasing hp.1 hp.2).trans (ih (h.mono (Nat.le_succ n)))

theorem shifted_bounds (x e : ℕ → ℕ) (n : ℕ) (h : Descends x e n) (hn : 0<n) :
    (2:ℝ)^valuationSum e n*((x n:ℝ)-1)≤(3:ℝ)^n*((x 0:ℝ)-1) ∧
      (3:ℝ)^n*((x 0:ℝ)+1)<(2:ℝ)^valuationSum e n*((x n:ℝ)+1) := by
  have hm : (2:ℝ)^valuationSum e n*(x n:ℝ)=
      (3:ℝ)^n*(x 0:ℝ)+(intercept e n:ℝ) := by exact_mod_cast composed x e n h
  have hb : (3:ℝ)^n+(intercept e n:ℝ)≤(2:ℝ)^valuationSum e n := by
    exact_mod_cast intercept_bound e n (fun k hk => (h k hk).1)
  have hc : (0:ℝ) < intercept e n := by exact_mod_cast intercept_pos e n hn
  constructor <;> nlinarith

/-- The positive bounded offset is DERIVED from the actual descent,
source peak and target cofactor identities, not an extra master premise. -/
theorem cofactor_master (x e : ℕ → ℕ) (n : ℕ) (h : Descends x e n) (hn : 0<n)
    (u u' a b : ℕ) (hp : x 0+1=2*3^u*a)
    (hy : x n+1=2^(u'+1)*b) :
    ∃ c : ℕ, 0<c ∧ c<2^valuationSum e n ∧
      a*3^(u+n)+c=b*2^(u'+valuationSum e n) := by
  let A := a*3^(u+n)
  let B := b*2^(u'+valuationSum e n)
  have hl : 2^valuationSum e n*(x n+1)=2*B := by
    rw [hy]
    dsimp only [B]
    simp only [pow_add,pow_one]
    ring
  have hr : 3^n*(x 0+1)=2*A := by
    rw [hp]
    dsimp only [A]
    rw [pow_add]
    ring
  have htw : 2*B+3^n=2*A+2^valuationSum e n+intercept e n := by
    nlinarith [composed x e n h]
  have hc := intercept_pos e n hn
  have hcb := intercept_bound e n (fun k hk => (h k hk).1)
  have h3 : 0<(3:ℕ)^n := by positivity
  have hab : A<B := by omega
  have hadd : A+(B-A)=B := Nat.add_sub_of_le hab.le
  refine ⟨B-A,Nat.sub_pos_of_lt hab,?_,hadd⟩
  omega

def clock (n : ℕ) : ℝ := Real.logb 2 ((n:ℝ)+1)

def theta : ℝ := Real.logb 2 3

theorem theta_bounds : 1<theta ∧ theta<2 := by
  constructor
  · calc
      1 = Real.logb 2 (2:ℝ) := by norm_num
      _ < theta := Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  · calc
      theta < Real.logb 2 ((2:ℝ)^2) :=
        Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
      _ = 2 := by rw [Real.logb_pow];norm_num

theorem clock_mono {a b : ℕ} (h : a≤b) : clock a≤clock b := by
  apply (Real.logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity)).mpr
  exact_mod_cast Nat.add_le_add_right h 1

theorem clock_ge_one {a : ℕ} (h : 1≤a) : 1≤clock a := by
  calc
    1 = clock 1 := by norm_num [clock]
    _ ≤ clock a := clock_mono h

theorem floor_of_clock {y B : ℕ} (hy : ((B+1:ℕ):ℝ)≤clock y) : 2^B≤y := by
  change ((B+1:ℕ):ℝ)≤Real.logb 2 ((y:ℝ)+1) at hy
  have hh : Real.logb 2 ((2:ℝ)^(B+1))≤Real.logb 2 ((y:ℝ)+1) := by
    simpa only [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one] using hy
  have hr := (Real.logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity)).mp hh
  have hn : (2:ℕ)^(B+1)≤y+1 := by exact_mod_cast hr
  rw [pow_succ] at hn
  have hp : 0<(2:ℕ)^B := by positivity
  omega

def descentRatio (x e : ℕ → ℕ) (n : ℕ) : ℝ :=
  ((2:ℝ)^valuationSum e n*((x n:ℝ)+1))/((3:ℝ)^n*((x 0:ℝ)+1))

def excess (x e : ℕ → ℕ) (n : ℕ) : ℝ :=
  (valuationSum e n:ℝ)-theta*n-clock (x 0)+clock (x n)

def normalizedError (H : ℝ) (x e : ℕ → ℕ) (n : ℕ) : ℝ := excess x e n/H

theorem excess_eq_logb_ratio (x e : ℕ → ℕ) (n : ℕ) :
    excess x e n=Real.logb 2 (descentRatio x e n) := by
  unfold excess descentRatio clock theta
  rw [Real.logb_div (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),Real.logb_pow,Real.logb_pow]
  norm_num
  ring

theorem ratio_bounds (x e : ℕ → ℕ) (n : ℕ) (h : Descends x e n)
    (hn : 0<n) (hy : 2≤x n) :
    1≤descentRatio x e n ∧
      descentRatio x e n≤((x n:ℝ)+1)/((x n:ℝ)-1) := by
  have hb := shifted_bounds x e n h hn
  have hyR : (1:ℝ)<x n := by exact_mod_cast hy
  have hbase : (2:ℝ)^valuationSum e n*((x n:ℝ)-1)≤
      (3:ℝ)^n*((x 0:ℝ)+1) := by
    refine hb.1.trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  constructor
  · unfold descentRatio
    apply (le_div_iff₀ (by positivity)).mpr
    simpa only [one_mul] using hb.2.le
  · unfold descentRatio
    apply (div_le_div_iff₀ (by positivity) (by linarith)).mpr
    calc
      (2:ℝ)^valuationSum e n*((x n:ℝ)+1)*((x n:ℝ)-1) =
          ((x n:ℝ)+1)*((2:ℝ)^valuationSum e n*((x n:ℝ)-1)) := by ring
      _ ≤ ((x n:ℝ)+1)*((3:ℝ)^n*((x 0:ℝ)+1)) :=
        mul_le_mul_of_nonneg_left hbase (by positivity)

theorem excess_bounds (x e : ℕ → ℕ) (n : ℕ) (h : Descends x e n)
    (hn : 0<n) (hy : 2≤x n) :
    0≤excess x e n ∧ excess x e n≤2/(((x n:ℝ)-1)*Real.log 2) := by
  obtain ⟨hlo,hhi⟩ := ratio_bounds x e n h hn hy
  have hyR : (1:ℝ)<x n := by exact_mod_cast hy
  have hr : descentRatio x e n-1≤2/((x n:ℝ)-1) := by
    have hid : ((x n:ℝ)+1)/((x n:ℝ)-1)=1+2/((x n:ℝ)-1) := by
      field_simp
      ring
    linarith
  have hlog := (Real.log_le_sub_one_of_pos (lt_of_lt_of_le (by norm_num) hlo)).trans hr
  constructor
  · rw [excess_eq_logb_ratio]
    exact Real.logb_nonneg (by norm_num) hlo
  · rw [excess_eq_logb_ratio,Real.logb]
    calc
      Real.log (descentRatio x e n)/Real.log 2 ≤
          (2/((x n:ℝ)-1))/Real.log 2 :=
        div_le_div_of_nonneg_right hlog (Real.log_pos (by norm_num)).le
      _ = _ := by rw [div_div]

theorem normalized_error_bounds (x e : ℕ → ℕ) (n : ℕ) (h : Descends x e n)
    (hn : 0<n) (hy : 2≤x n) {H : ℝ} (hH : 0<H) :
    0≤normalizedError H x e n ∧
      normalizedError H x e n≤2/(H*((x n:ℝ)-1)*Real.log 2) := by
  obtain ⟨hlo,hhi⟩ := excess_bounds x e n h hn hy
  constructor
  · exact div_nonneg hlo hH.le
  · exact (div_le_div_of_nonneg_right hhi hH.le).trans_eq (by
      rw [div_div]
      congr 1
      ring)

/-- The same outer dyadic error interval as the source applies to an
arbitrary descending block, not only a single contraction. -/
theorem error_dyadic_box (x e : ℕ → ℕ) (n : ℕ) (h : Descends x e n)
    (hn : 0<n) (hy : 2^42≤x n) {H : ℝ} (hH : 1≤H) :
    0≤normalizedError H x e n ∧ normalizedError H x e n<1/(2:ℝ)^40 := by
  have hy2 : 2≤x n := (show 2≤(2:ℕ)^42 by norm_num).trans hy
  have hyR : (2:ℝ)^42≤x n := by exact_mod_cast hy
  have hy2R : (2:ℝ)≤x n := by exact_mod_cast hy2
  have hy1 : 0≤(x n:ℝ)-1 := by linarith
  obtain ⟨hlo,hhi⟩ := normalized_error_bounds x e n h hn hy2 (by linarith : 0<H)
  have hl2 : (3/5:ℝ)≤Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hdlo : ((2:ℝ)^42-1)*(3/5)≤H*((x n:ℝ)-1)*Real.log 2 := by
    calc
      ((2:ℝ)^42-1)*(3/5) ≤ ((x n:ℝ)-1)*(3/5) :=
        mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
      _ ≤ (H*((x n:ℝ)-1))*(3/5) :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hy1 hH) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left hl2 (by positivity)
  have hdgt : 2*(2:ℝ)^40<H*((x n:ℝ)-1)*Real.log 2 :=
    lt_of_lt_of_le (by norm_num) hdlo
  refine ⟨hlo,hhi.trans_lt ?_⟩
  apply (div_lt_div_iff₀ (by nlinarith [hdgt] : 0<H*((x n:ℝ)-1)*Real.log 2)
    (by positivity : 0<(2:ℝ)^40)).mpr
  simpa only [one_mul] using hdgt

def lambdaParam (e : ℕ → ℕ) (n : ℕ) : ℝ :=
  (2-theta)*n/((valuationSum e n:ℝ)-theta*n)

theorem descent_excess_pos (e : ℕ → ℕ) (n : ℕ) (hn : 0<n)
    (he : ∀ k<n,2≤e k) : 0<(valuationSum e n:ℝ)-theta*n := by
  have hs : (2:ℝ)*n≤valuationSum e n := by exact_mod_cast valuation_lower e n he
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hh : 0<(2-theta)*(n:ℝ) := mul_pos (by linarith [theta_bounds.2]) hnR
  nlinarith

theorem lambda_domain (e : ℕ → ℕ) (n : ℕ) (hn : 0<n) (he : ∀ k<n,2≤e k) :
    0≤lambdaParam e n ∧ lambdaParam e n≤1 ∧
      ((valuationSum e n:ℝ)-theta*n)*lambdaParam e n/(2-theta)=(n:ℝ) := by
  have hd := descent_excess_pos e n hn he
  have ht : 0<2-theta := by linarith [theta_bounds.2]
  have hs : (2:ℝ)*n≤valuationSum e n := by exact_mod_cast valuation_lower e n he
  refine ⟨div_nonneg (by positivity) hd.le,?_,?_⟩
  · apply (div_le_one hd).mpr
    nlinarith
  · unfold lambdaParam
    field_simp

section Actual
open HeavyCyclic HercherFloor HercherThreeRise ActualTrueTrough
variable (w : List ℕ) [NeZero (heavy w).card]

def descentValuations (s : Fin (heavy w).card) (b k : ℕ) : ℕ :=
  SingleContraction.descent w (phase w s (b+k))+1

def descentNodes (s : Fin (heavy w).card) (b k : ℕ) : ℕ :=
  if k=0 then SingleContraction.actualPeak w (phase w s b)
  else endpoint w (phase w s (b+k))

def descentSum (s : Fin (heavy w).card) (b n : ℕ) : ℕ :=
  valuationSum (descentValuations w s b) n

variable (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w)
  (hi : (cycleRoot w).den=1)
include ha hd hi

theorem actual_descends (s : Fin (heavy w).card) (b n : ℕ)
    (hmid : ∀ k,0<k → k<n → rise w s (b+k)=1) :
    Descends (descentNodes w s b) (descentValuations w s b) n := by
  intro k hk
  have he := SingleContraction.descent_positive w ha hd hi (phase w s (b+k))
  refine ⟨by dsimp [descentValuations];omega,?_⟩
  have hp := SingleContraction.actual_peak_identity w ha hd hi (phase w s (b+k))
  rw [←at_succ w s (b+k)] at hp
  have hpstep : 3*SingleContraction.actualPeak w (phase w s (b+k))+1=
      2^(descentValuations w s b k)*endpoint w (phase w s (b+(k+1))) := by
    simp only [Nat.add_assoc] at hp
    dsimp only [descentValuations]
    nlinarith
  by_cases hk0 : k=0
  · subst k
    simpa [descentNodes] using hpstep
  · have hr : episodeLength w (phase w s (b+k))=1 := hmid k (by omega) hk
    have hpk := SingleContraction.peak_eq_source_of_rise_one w ha hd hi _ hr
    rw [hpk] at hpstep
    simpa [descentNodes,hk0] using hpstep

theorem edge_descends (s : Fin (heavy w).card) {b j : ℕ} (hedge : edge w s b j) :
    Descends (descentNodes w s b) (descentValuations w s b) (j-b) := by
  apply actual_descends w ha hd hi s b (j-b)
  intro k hk0 hkn
  exact hedge.2.2.2 (b+k) (by omega) (by have := hedge.1;omega)

omit ha hd hi in
theorem edge_terminal (s : Fin (heavy w).card) {b j : ℕ} (hedge : edge w s b j) :
    descentNodes w s b (j-b)=endpoint w (phase w s j) := by
  have hn : j-b≠0 := by have := hedge.1;omega
  have hbj : b+(j-b)=j := Nat.add_sub_of_le hedge.1.le
  simp only [descentNodes,hn,ite_false,hbj]

theorem actual_peak_cofactor (i : Fin (heavy w).card) :
    SingleContraction.actualPeak w i+1=
      2*3^(episodeLength w i-1)*cofactor w i := by
  have hc := (cofactor_spec w ha hd hi i).1
  unfold SingleContraction.actualPeak SingleContraction.peak
  apply Nat.sub_add_cancel
  have hh : 0<2*3^(episodeLength w i-1)*cofactor w i := by positivity
  omega

/-- Every actual consecutive true-trough edge supplies the positive bounded
integer master required by both Padé places. No master is assumed. -/
theorem actual_edge_master (s : Fin (heavy w).card) {b j : ℕ} (hedge : edge w s b j) :
    ∃ c : ℕ, 0<c ∧ c<2^descentSum w s b (j-b) ∧
      cofactor w (phase w s b)*3^((rise w s b-1)+(j-b))+c=
        cofactor w (phase w s j)*2^((rise w s j-1)+descentSum w s b (j-b)) := by
  have hn : 0<j-b := Nat.sub_pos_of_lt hedge.1
  have hp : descentNodes w s b 0+1=
      2*3^(rise w s b-1)*cofactor w (phase w s b) := by
    simpa only [descentNodes,ite_true,rise] using actual_peak_cofactor w ha hd hi (phase w s b)
  have hy : descentNodes w s b (j-b)+1=
      2^((rise w s j-1)+1)*cofactor w (phase w s j) := by
    rw [edge_terminal w s hedge,Nat.sub_add_cancel (show 1≤rise w s j from rise_pos w s j)]
    exact (cofactor_spec w ha hd hi (phase w s j)).2
  exact cofactor_master (descentNodes w s b) (descentValuations w s b) (j-b)
    (edge_descends w ha hd hi s hedge) hn (rise w s b-1) (rise w s j-1)
    (cofactor w (phase w s b)) (cofactor w (phase w s j)) hp hy

theorem actual_edge_master_int (s : Fin (heavy w).card) {b j : ℕ} (hedge : edge w s b j) :
    ∃ c : ℤ, 0<c ∧ c<(2:ℤ)^descentSum w s b (j-b) ∧
      (cofactor w (phase w s b):ℤ)*3^((rise w s b-1)+(j-b))+c=
        (cofactor w (phase w s j):ℤ)*2^((rise w s j-1)+descentSum w s b (j-b)) := by
  obtain ⟨c,hc,hcB,hm⟩ := actual_edge_master w ha hd hi s hedge
  refine ⟨(c:ℤ),by exact_mod_cast hc,by exact_mod_cast hcB,by exact_mod_cast hm⟩

omit ha hd hi in
/-- There can be no more descending steps between consecutive troughs
than heavy episodes in one word. This supplies a count cap when available. -/
theorem edge_length_le_heavy (s : Fin (heavy w).card) {b j : ℕ} (hedge : edge w s b j) :
    j-b≤(heavy w).card := by
  by_contra! hn
  have hm : 0<(heavy w).card := Nat.pos_of_ne_zero (NeZero.ne _)
  have hp : rise w s (b+(heavy w).card)=rise w s b := by
    simp only [rise,phase,Nat.cast_add,Fin.natCast_self,add_zero]
  have hh := hedge.2.2.2 (b+(heavy w).card) (by omega) (by omega)
  rw [hp] at hh
  have ht := hedge.2.1
  unfold trough at ht
  omega

theorem actual_edge_error_box (s : Fin (heavy w).card) {b j : ℕ} (hedge : edge w s b j)
    (hy : 43≤height w s j) :
    0≤normalizedError (SingleContraction.peakHeight w (phase w s b))
      (descentNodes w s b) (descentValuations w s b) (j-b) ∧
    normalizedError (SingleContraction.peakHeight w (phase w s b))
      (descentNodes w s b) (descentValuations w s b) (j-b)<1/(2:ℝ)^40 := by
  have hn : 0<j-b := Nat.sub_pos_of_lt hedge.1
  have hy' : (43:ℝ)≤clock (endpoint w (phase w s j)) := hy
  have hf : 2^42≤descentNodes w s b (j-b) := by
    rw [edge_terminal w s hedge]
    exact floor_of_clock hy'
  exact error_dyadic_box (descentNodes w s b) (descentValuations w s b) (j-b)
    (edge_descends w ha hd hi s hedge) hn hf
    (SingleContraction.peak_height_ge_one w ha hd hi _)

/-- Actual normalized source/target cofactor coordinates, ratio, lambda,
reciprocal source height and descent error, in source277's six-coordinate order. -/
def actualParameters (s : Fin (heavy w).card) (b j : ℕ) : Fin 6 → ℝ :=
  let H := height w s b
  let G := height w s j
  let K := SingleContraction.peakHeight w (phase w s b)
  ![Real.logb 2 (cofactor w (phase w s b):ℝ)/H,
    Real.logb 2 (cofactor w (phase w s j):ℝ)/G,
    G/K,lambdaParam (descentValuations w s b) (j-b),1/H,
    normalizedError K (descentNodes w s b) (descentValuations w s b) (j-b)]

/-- A genuine complete run lands in the full outer forward box. It needs
only the actual endpoint heights, no finite-verification or Growth premise. -/
theorem actual_parameters_domain (s : Fin (heavy w).card) {b j : ℕ}
    (hedge : edge w s b j) (Hmin : ℝ) (hH : 43≤Hmin)
    (hb : Hmin≤height w s b) (hj : Hmin≤height w s j) :
    ∀ i : Fin 6, 0≤actualParameters w s b j i ∧
      actualParameters w s b j i≤(![1,1,1,1,1/Hmin,1/(2:ℝ)^40] : Fin 6 → ℝ) i := by
  have hH0 : 0<Hmin := by linarith
  have hb0 : 0<height w s b := hH0.trans_le hb
  have hj0 : 0<height w s j := hH0.trans_le hj
  have hK := SingleContraction.peak_height_ge_one w ha hd hi (phase w s b)
  have hK0 : 0<SingleContraction.peakHeight w (phase w s b) := by linarith
  have ha0 := SingleContraction.actual_parameter_bounds w ha hd hi (phase w s b)
  have ha1 := SingleContraction.actual_parameter_bounds w ha hd hi (phase w s j)
  have hp := edge_descends w ha hd hi s hedge
  have hmono := target_le_source (descentNodes w s b) (descentValuations w s b) (j-b) hp
  rw [edge_terminal w s hedge] at hmono
  simp only [descentNodes,ite_true] at hmono
  have hcl := clock_mono hmono
  change height w s j≤SingleContraction.peakHeight w (phase w s b) at hcl
  have hlam := lambda_domain (descentValuations w s b) (j-b)
    (Nat.sub_pos_of_lt hedge.1) (fun k hk => (hp k hk).1)
  have herr := actual_edge_error_box w ha hd hi s hedge (hH.trans hj)
  intro i
  fin_cases i
  · exact ⟨ha0.1,ha0.2.1⟩
  · exact ⟨ha1.1,ha1.2.1⟩
  · exact ⟨div_nonneg hj0.le hK0.le,(div_le_one hK0).mpr hcl⟩
  · exact ⟨hlam.1,hlam.2.1⟩
  · refine ⟨?_,one_div_le_one_div_of_le hH0 hb⟩
    change 0≤1/height w s b
    positivity
  · exact ⟨herr.1,herr.2.le⟩

theorem actual_high_domain (s : Fin (heavy w).card) {b j : ℕ}
    (hedge : edge w s b j) (Hmin : ℝ) (hH : 43≤Hmin)
    (hb : Hmin≤height w s b) (hj : Hmin≤height w s j)
    (hrho : (7/10:ℝ)≤actualParameters w s b j 2) :
    ∀ i : Fin 6, (![0,0,7/10,0,0,0] : Fin 6 → ℝ) i≤actualParameters w s b j i ∧
      actualParameters w s b j i≤(![1,1,1,1,1/Hmin,1/(2:ℝ)^40] : Fin 6 → ℝ) i := by
  have hdom := actual_parameters_domain w ha hd hi s hedge Hmin hH hb hj
  intro i
  fin_cases i
  · exact hdom 0
  · exact hdom 1
  · exact ⟨hrho,(hdom 2).2⟩
  · exact hdom 3
  · exact hdom 4
  · exact hdom 5

omit ha hd hi in
/-- The exact chronological interface quantified by the existing Growth API
supplies consecutive complete-run edges, with no additional path hypothesis. -/
theorem edge_of_troughIndices (s : Fin (heavy w).card) {a : ℕ → ℕ}
    (ht : ActualLastLowTrough.TroughIndices w s a) (r : ℕ) :
    edge w s (a r) (a (r+1)) := by
  refine ⟨ht.1 (Nat.lt_succ_self r),ht.2.2.1 r,ht.2.2.1 (r+1),?_⟩
  intro k hbk hkj
  exact interior_rise w s k (ht.2.2.2 r k hbk hkj)

/-- The six source277 forward identities. Counts are coerced to reals;
the actual edge theorem below supplies them from the integer trajectory. -/
def ForwardEquations (H K G u u' v S : ℝ) (z : Fin 6 → ℝ) : Prop :=
  (1-z 0-z 4=u/H) ∧
  (1+(theta-1)*(1-z 0-z 4)=K/H) ∧
  (z 2*(1+(theta-1)*(1-z 0-z 4))=G/H) ∧
  ((1-z 1)*z 2*(1+(theta-1)*(1-z 0-z 4))-z 4=u'/H) ∧
  ((1-z 2+z 5)*(1+(theta-1)*(1-z 0-z 4))*z 3/(2-theta)=v/H) ∧
  ((1-z 2+z 5)*(1+(theta-1)*(1-z 0-z 4))+theta*(v/H)=S/H)

theorem actual_forward_equations (s : Fin (heavy w).card) {b j : ℕ}
    (hedge : edge w s b j) :
    ForwardEquations (height w s b) (SingleContraction.peakHeight w (phase w s b))
      (height w s j) ((rise w s b:ℝ)-1) ((rise w s j:ℝ)-1)
      ((j-b:ℕ):ℝ) (descentSum w s b (j-b):ℝ) (actualParameters w s b j) := by
  let H := height w s b
  let K := SingleContraction.peakHeight w (phase w s b)
  let G := height w s j
  let A := Real.logb 2 (cofactor w (phase w s b):ℝ)
  let B := Real.logb 2 (cofactor w (phase w s j):ℝ)
  let U := (rise w s b:ℝ)-1
  let U' := (rise w s j:ℝ)-1
  let V : ℝ := (j-b:ℕ)
  let S : ℝ := descentSum w s b (j-b)
  let E := excess (descentNodes w s b) (descentValuations w s b) (j-b)
  let D := S-theta*V
  let lam := lambdaParam (descentValuations w s b) (j-b)
  have hH : 0<H := by
    have hh := SingleContraction.source_height_ge_one w ha hd hi (phase w s b)
    change 1≤H at hh
    linarith
  have hG : 0<G := by
    have hh := SingleContraction.source_height_ge_one w ha hd hi (phase w s j)
    change 1≤G at hh
    linarith
  have hK : 0<K := by
    have hh := SingleContraction.peak_height_ge_one w ha hd hi (phase w s b)
    change 1≤K at hh
    linarith
  have hsrc : H=U+1+A := by
    have hh := rise_cofactor_identity w ha hd hi s b
    change (rise w s b:ℝ)+A=H at hh
    dsimp only [U]
    linarith
  have htgt : G=U'+1+B := by
    have hh := rise_cofactor_identity w ha hd hi s j
    change (rise w s j:ℝ)+B=G at hh
    dsimp only [U']
    linarith
  have hpeak : K=H+(theta-1)*U :=
    SingleContraction.peak_height_identity w ha hd hi (phase w s b)
  have hE : E=S-theta*V-K+G := by
    dsimp only [E,excess]
    rw [edge_terminal w s hedge]
    simp only [descentNodes,ite_true]
    rfl
  have hlam := lambda_domain (descentValuations w s b) (j-b)
    (Nat.sub_pos_of_lt hedge.1)
    (fun k hk => (edge_descends w ha hd hi s hedge k hk).1)
  have hL : D*lam/(2-theta)=V := hlam.2.2
  have hu : 1-A/H-1/H=U/H := by
    field_simp [ne_of_gt hH]
    linarith
  have hpeakN : 1+(theta-1)*(1-A/H-1/H)=K/H := by
    rw [hu]
    field_simp [ne_of_gt hH]
    nlinarith
  have hGmul : (G/K)*(K/H)=G/H := by field_simp
  have hu' : (1-B/G)*(G/H)-1/H=U'/H := by
    calc
      (1-B/G)*(G/H)-1/H=(G-B-1)/H := by field_simp
      _ = U'/H := by congr 1;linarith
  have hdiff : (1-G/K+E/K)*(K/H)=D/H := by
    calc
      (1-G/K+E/K)*(K/H)=(K-G+E)/H := by field_simp
      _ = D/H := by congr 1;dsimp only [D];linarith
  have hv : (D/H)*lam/(2-theta)=V/H := by
    calc
      (D/H)*lam/(2-theta)=(D*lam/(2-theta))/H := by ring
      _ = V/H := by rw [hL]
  have hS : D/H+theta*(V/H)=S/H := by dsimp only [D];ring
  change (1-A/H-1/H=U/H) ∧
    (1+(theta-1)*(1-A/H-1/H)=K/H) ∧
    ((G/K)*(1+(theta-1)*(1-A/H-1/H))=G/H) ∧
    ((1-B/G)*(G/K)*(1+(theta-1)*(1-A/H-1/H))-1/H=U'/H) ∧
    ((1-G/K+E/K)*(1+(theta-1)*(1-A/H-1/H))*lam/(2-theta)=V/H) ∧
    ((1-G/K+E/K)*(1+(theta-1)*(1-A/H-1/H))+theta*(V/H)=S/H)
  refine ⟨hu,hpeakN,?_,?_,?_,?_⟩
  · rw [hpeakN]
    exact hGmul
  · rw [hpeakN,show (1-B/G)*(G/K)*(K/H)=(1-B/G)*((G/K)*(K/H)) by ring,hGmul]
    exact hu'
  · rw [hpeakN,hdiff]
    exact hv
  · rw [hpeakN,hdiff]
    exact hS

/-- The low-rho region is retained directly. The high-rho branch is the
closed box supplied by actual_high_domain; the common endpoint is safe. -/
theorem actual_low_rho_bound (s : Fin (heavy w).card) {b j : ℕ}
    (hedge : edge w s b j) (alphaL : ℝ)
    (haL : alphaL≤actualParameters w s b j 0)
    (hrho : actualParameters w s b j 2≤(7/10:ℝ)) :
    height w s j/height w s b≤(7/10:ℝ)*(1+(theta-1)*(1-alphaL)) := by
  have he := actual_forward_equations w ha hd hi s hedge
  have hA := he.2.1
  have hG := he.2.2.1
  have hH : 0<height w s b := by
    have hh := SingleContraction.source_height_ge_one w ha hd hi (phase w s b)
    change 1≤height w s b at hh
    linarith
  have hK : 0≤SingleContraction.peakHeight w (phase w s b) := by
    have hh := SingleContraction.peak_height_ge_one w ha hd hi (phase w s b)
    linarith
  have ht : 0≤actualParameters w s b j 4 := by
    change 0≤1/height w s b
    positivity
  have harg : 1-actualParameters w s b j 0-actualParameters w s b j 4≤1-alphaL := by
    linarith
  have hup : 1+(theta-1)*(1-actualParameters w s b j 0-actualParameters w s b j 4)≤
      1+(theta-1)*(1-alphaL) := by
    have htheta : 0≤theta-1 := by linarith [theta_bounds.1]
    have hh := mul_le_mul_of_nonneg_left harg htheta
    linarith
  have hnon : 0≤1+(theta-1)*(1-actualParameters w s b j 0-actualParameters w s b j 4) := by
    rw [hA]
    exact div_nonneg hK hH.le
  calc
    height w s j/height w s b = actualParameters w s b j 2*
        (1+(theta-1)*(1-actualParameters w s b j 0-actualParameters w s b j 4)) := hG.symm
    _ ≤ (7/10:ℝ)*(1+(theta-1)*(1-actualParameters w s b j 0-actualParameters w s b j 4)) :=
      mul_le_mul_of_nonneg_right hrho hnon
    _ ≤ _ := mul_le_mul_of_nonneg_left hup (by norm_num)

theorem actual_forward_equations_nat (s : Fin (heavy w).card) {b j : ℕ}
    (hedge : edge w s b j) :
    ForwardEquations (height w s b) (SingleContraction.peakHeight w (phase w s b))
      (height w s j) ((rise w s b-1:ℕ):ℝ) ((rise w s j-1:ℕ):ℝ)
      ((j-b:ℕ):ℝ) (descentSum w s b (j-b):ℝ) (actualParameters w s b j) := by
  rw [Nat.cast_sub (show 1≤rise w s b from rise_pos w s b),
    Nat.cast_sub (show 1≤rise w s j from rise_pos w s j),Nat.cast_one]
  exact actual_forward_equations w ha hd hi s hedge

/-- Complete machine-usable input: positive actual cofactors and bounded
integer offset, normalized box membership, and all six exact formulas. -/
def RunInput (s : Fin (heavy w).card) (b j : ℕ) (Hmin : ℝ) : Prop :=
  ∃ c : ℤ, 0<c ∧ c<(2:ℤ)^descentSum w s b (j-b) ∧
    0<(cofactor w (phase w s b):ℤ) ∧ 0<(cofactor w (phase w s j):ℤ) ∧
    (cofactor w (phase w s b):ℤ)*3^((rise w s b-1)+(j-b))+c=
      (cofactor w (phase w s j):ℤ)*2^((rise w s j-1)+descentSum w s b (j-b)) ∧
    (∀ i : Fin 6, 0≤actualParameters w s b j i ∧
      actualParameters w s b j i≤(![1,1,1,1,1/Hmin,1/(2:ℝ)^40] : Fin 6 → ℝ) i) ∧
    ForwardEquations (height w s b) (SingleContraction.peakHeight w (phase w s b))
      (height w s j) ((rise w s b-1:ℕ):ℝ) ((rise w s j-1:ℕ):ℝ)
      ((j-b:ℕ):ℝ) (descentSum w s b (j-b):ℝ) (actualParameters w s b j)

theorem actual_run_input (s : Fin (heavy w).card) {b j : ℕ}
    (hedge : edge w s b j) (Hmin : ℝ) (hH : 43≤Hmin)
    (hb : Hmin≤height w s b) (hj : Hmin≤height w s j) : RunInput w s b j Hmin := by
  obtain ⟨c,hc,hcB,hm⟩ := actual_edge_master_int w ha hd hi s hedge
  refine ⟨c,hc,hcB,?_,?_,hm,?_,?_⟩
  · exact_mod_cast (cofactor_spec w ha hd hi (phase w s b)).1
  · exact_mod_cast (cofactor_spec w ha hd hi (phase w s j)).1
  · exact actual_parameters_domain w ha hd hi s hedge Hmin hH hb hj
  · exact actual_forward_equations_nat w ha hd hi s hedge

/-- Direct application to the true-trough enumeration already quantified by
Paper206Prefix.Growth: there is no hidden complete-run or master hypothesis. -/
theorem actual_trough_input (s : Fin (heavy w).card) {a : ℕ → ℕ}
    (ht : ActualLastLowTrough.TroughIndices w s a) (r : ℕ)
    (Hmin : ℝ) (hH : 43≤Hmin) (hb : Hmin≤height w s (a r))
    (hj : Hmin≤height w s (a (r+1))) : RunInput w s (a r) (a (r+1)) Hmin := by
  exact actual_run_input w ha hd hi s (edge_of_troughIndices w s ht r) Hmin hH hb hj

/-- The finite-descent certificates use nu=v/H, NOT lambda, in coordinate3.
Every other physical coordinate is unchanged. -/
def actualNuParameters (s : Fin (heavy w).card) (b j : ℕ) : Fin 6 → ℝ :=
  Function.update (actualParameters w s b j) 3 (((j-b:ℕ):ℝ)/height w s b)

def NuForwardEquations (H K G u u' v S : ℝ) (z : Fin 6 → ℝ) : Prop :=
  (1-z 0-z 4=u/H) ∧
  (1+(theta-1)*(1-z 0-z 4)=K/H) ∧
  (z 2*(1+(theta-1)*(1-z 0-z 4))=G/H) ∧
  ((1-z 1)*z 2*(1+(theta-1)*(1-z 0-z 4))-z 4=u'/H) ∧
  (z 3=v/H) ∧
  ((1-z 2+z 5)*(1+(theta-1)*(1-z 0-z 4))+theta*z 3=S/H)

theorem actual_nu_forward_equations (s : Fin (heavy w).card) {b j : ℕ}
    (hedge : edge w s b j) :
    NuForwardEquations (height w s b) (SingleContraction.peakHeight w (phase w s b))
      (height w s j) ((rise w s b-1:ℕ):ℝ) ((rise w s j-1:ℕ):ℝ)
      ((j-b:ℕ):ℝ) (descentSum w s b (j-b):ℝ) (actualNuParameters w s b j) := by
  have hh := actual_forward_equations_nat w ha hd hi s hedge
  exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,rfl,hh.2.2.2.2.2⟩

theorem actual_nu_parameters_domain (s : Fin (heavy w).card) {b j : ℕ}
    (hedge : edge w s b j) (Hmin : ℝ) (hH : 43≤Hmin)
    (hb : Hmin≤height w s b) (hj : Hmin≤height w s j)
    (cap : ℕ) (hcap : (heavy w).card≤cap) :
    ∀ i : Fin 6, 0≤actualNuParameters w s b j i ∧
      actualNuParameters w s b j i≤(![1,1,1,(cap:ℝ)/Hmin,1/Hmin,1/(2:ℝ)^40] : Fin 6 → ℝ) i := by
  have hh := actual_parameters_domain w ha hd hi s hedge Hmin hH hb hj
  have hH0 : 0<Hmin := by linarith
  have hb0 : 0<height w s b := hH0.trans_le hb
  have hn : j-b≤cap := (edge_length_le_heavy w s hedge).trans hcap
  have hnR : ((j-b:ℕ):ℝ)≤cap := by exact_mod_cast hn
  intro i
  fin_cases i
  · exact hh 0
  · exact hh 1
  · exact hh 2
  · change 0≤((j-b:ℕ):ℝ)/height w s b ∧
      ((j-b:ℕ):ℝ)/height w s b≤(cap:ℝ)/Hmin
    refine ⟨by positivity,?_⟩
    exact (div_le_div_of_nonneg_right hnR hb0.le).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg cap) hH0 hb)
  · exact hh 4
  · exact hh 5

/-- Both extra physical guards used by the cap-nu producer are derived;
the cap is an explicit hypothesis, never a global run-count assumption. -/
theorem actual_nu_guards (s : Fin (heavy w).card) {b j : ℕ}
    (hedge : edge w s b j) (cap : ℕ) (hcap : (heavy w).card≤cap) :
    0≤(1-actualNuParameters w s b j 2+actualNuParameters w s b j 5)*
        (1+(theta-1)*(1-actualNuParameters w s b j 0-actualNuParameters w s b j 4))-
      (2-theta)*actualNuParameters w s b j 3 ∧
    0≤(cap:ℝ)*actualNuParameters w s b j 4-actualNuParameters w s b j 3 := by
  have hH : 0<height w s b := by
    have hh := SingleContraction.source_height_ge_one w ha hd hi (phase w s b)
    change 1≤height w s b at hh
    linarith
  have hp := edge_descends w ha hd hi s hedge
  have hsum : (2:ℝ)*((j-b:ℕ):ℝ)≤(descentSum w s b (j-b):ℝ) := by
    exact_mod_cast valuation_lower (descentValuations w s b) (j-b) (fun k hk => (hp k hk).1)
  have hsumN : (2:ℝ)*(((j-b:ℕ):ℝ)/height w s b)≤
      (descentSum w s b (j-b):ℝ)/height w s b := by
    simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hsum hH.le
  have heq := (actual_nu_forward_equations w ha hd hi s hedge).2.2.2.2.2
  have hn : j-b≤cap := (edge_length_le_heavy w s hedge).trans hcap
  have hnR : ((j-b:ℕ):ℝ)≤cap := by exact_mod_cast hn
  constructor
  · change 0≤(1-actualParameters w s b j 2+actualParameters w s b j 5)*
        (1+(theta-1)*(1-actualParameters w s b j 0-actualParameters w s b j 4))-
      (2-theta)*(((j-b:ℕ):ℝ)/height w s b)
    change (1-actualParameters w s b j 2+actualParameters w s b j 5)*
        (1+(theta-1)*(1-actualParameters w s b j 0-actualParameters w s b j 4))+
      theta*(((j-b:ℕ):ℝ)/height w s b)=
        (descentSum w s b (j-b):ℝ)/height w s b at heq
    nlinarith
  · change 0≤(cap:ℝ)*(1/height w s b)-((j-b:ℕ):ℝ)/height w s b
    simpa only [div_eq_mul_inv,one_mul] using
      sub_nonneg.mpr (div_le_div_of_nonneg_right hnR hH.le)

theorem actual_nu_high_domain (s : Fin (heavy w).card) {b j : ℕ}
    (hedge : edge w s b j) (Hmin : ℝ) (hH : 43≤Hmin)
    (hb : Hmin≤height w s b) (hj : Hmin≤height w s j)
    (cap : ℕ) (hcap : (heavy w).card≤cap)
    (hrho : (7/10:ℝ)≤actualNuParameters w s b j 2) :
    ∀ i : Fin 6, (![0,0,7/10,0,0,0] : Fin 6 → ℝ) i≤actualNuParameters w s b j i ∧
      actualNuParameters w s b j i≤(![1,1,1,(cap:ℝ)/Hmin,1/Hmin,1/(2:ℝ)^40] : Fin 6 → ℝ) i := by
  have hh := actual_nu_parameters_domain w ha hd hi s hedge Hmin hH hb hj cap hcap
  intro i
  fin_cases i
  · exact hh 0
  · exact hh 1
  · exact ⟨hrho,(hh 2).2⟩
  · exact hh 3
  · exact hh 4
  · exact hh 5
end Actual

#print axioms actual_edge_master
#print axioms actual_parameters_domain
#print axioms actual_high_domain
#print axioms actual_forward_equations
#print axioms actual_low_rho_bound
#print axioms actual_run_input
#print axioms actual_trough_input
#print axioms actual_nu_parameters_domain
#print axioms actual_nu_forward_equations
#print axioms actual_nu_guards
end
end CollatzConjecture.CompleteRunNormalization


/-!
# Ninety-four heavy exponents from verified convergence alone

The six-row two-rise certificate, actual window replay and93-minimum/lattice
resources are existing authors' results, imported unchanged with credit.
We reuse the FIRST EIGHT VALUES of the existing prefix81 replay and retain
their actual height ceiling550, then use only the unconditional elementary
clock bound. This removes the Growth hypothesis from the94 consequence.
No Padé theorem, unproved row, new numerical census or growth premise enters.
GPT-6.1-Sol.
-/

set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096

namespace CollatzConjecture.NinetyFourFromTwoRise
open Finset Function HeavyCyclic HercherFloor HercherThreeRise ActualTrueTrough
noncomputable section

/-- Exact prefix of the already published two-rise prefix81 certificate. -/
def caps : Array ℕ := #[81000000000,128381962695,132231587720,209582108170,
  232015063140,339783633715,441771489012,549540059587]

def picks : Array Paper206Prefix.Row := #[(1,0,0),(2,85,91),(1,0,0),
  (2,166,174),(2,220,226),(2,354,362),(2,354,362)]

theorem prefix_eight
    (verified : ∀ n : ℕ, 0<n → n<2^71 → ReachesOne n)
    (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1)
    (s : Fin (heavy w).card) (hstart : height w s 0≤81) :
    ∀ j≤7,height w s j≤550 := by
  let u := fun i : ℕ => caps[i]?.getD 0
  let pick := fun i : ℕ => picks[i]?.getD (1,0,0)
  have init : Paper206Prefix.scale*height w s 0≤u 0 := by
    change 1000000000*height w s 0≤(81000000000:ℕ)
    norm_num
    linarith
  have cert : ∀ j : Fin 7,Paper206Prefix.Valid Paper206DischargedRows.proved u j (pick j) := by decide +kernel
  have cap : ∀ j : Fin 8,u j≤550*Paper206Prefix.scale := by decide +kernel
  intro j hj
  have h := Paper206Prefix.replay w ha hd hi s Paper206DischargedRows.proved
    (TwoRiseLowPrefix.window_rows verified w ha hd hi hne s) u pick 7 init cert j hj
  have h' : (u j:ℝ)≤550*1000000000 := by
    exact_mod_cast cap ⟨j,by omega⟩
  norm_num [Paper206Prefix.scale] at h
  linarith

/-- Finite prefix followed by elementary actual-clock growth, not Growth. -/
theorem period_cap (w : List ℕ) [NeZero (heavy w).card]
    (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (s : Fin (heavy w).card) (hm : (heavy w).card=93)
    (hprefix : ∀ j≤7,height w s j≤550) :
    (w.length:ℝ)≤3850+550*(geom 86:ℝ) := by
  have hfirst : (∑ j ∈ range 7,height w s j)≤3850 := by
    calc
      _ ≤ ∑ _j ∈ range 7,(550:ℝ) :=
        sum_le_sum (fun j hj => hprefix j (by have := mem_range.mp hj;omega))
      _ = _ := by norm_num
  have h7 : actualClock w (s+7)≤550 := by
    simpa only [height,phase,Nat.cast_ofNat] using hprefix 7 le_rfl
  have htail : (∑ j ∈ range 86,height w s (7+j))≤550*(geom 86:ℝ) := by
    calc
      _ ≤ ∑ j ∈ range 86,(1585/1000:ℝ)^j*550 := by
        apply sum_le_sum
        intro j _
        have hh := (clock_iter w ha hd hi (s+7) j).trans
          (mul_le_mul_of_nonneg_left h7 (by positivity))
        simpa only [height,phase,Nat.cast_add,Nat.cast_ofNat,add_assoc] using hh
      _ = _ := by rw [←sum_mul,geom_real];ring
  have hperiod : (w.length:ℝ)≤∑ j ∈ range 93,height w s j := by
    rw [←total_rises w s,hm]
    apply sum_le_sum
    intro j _
    exact length_le_clock w ha hd hi (phase w s j)
  rw [show 93=7+86 by rfl,sum_range_add] at hperiod
  linarith

theorem numeric_cap :
    (3850:ℝ)+550*(geom 86:ℝ)<205632218873398596256 := by
  norm_num [geom,sum_range_succ]

/-- The sole non-structural input is convergence below2^71.
The Growth hypothesis of the former94 client has been eliminated. -/
theorem at_least_94
    (verified : ∀ n : ℕ, 0<n → n<2^71 → ReachesOne n)
    (w : List ℕ) (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1) :
    94≤w.countP (fun a => decide (2≤a)) := by
  by_contra! hbad
  have hc : w.countP (fun a => decide (2≤a))≤93 := by omega
  have h93 := ninety_three_at_barina verified w ha hd hi hne
  have hm : (heavy w).card=93 := by rw [card_heavy];omega
  let : NeZero (heavy w).card := ⟨by omega⟩
  obtain ⟨s,_,hx,hK,_⟩ := scalar_resources_up_to_ninety_three verified w ha hd hi hne hc
  have h80 := clock_le_nat w s (H:=80) (by omega)
  have hstart : height w s 0≤81 := by
    simpa only [height,phase,Nat.cast_zero,add_zero] using
      h80.trans (show (80:ℝ)≤81 by norm_num)
  have hprefix := prefix_eight verified w ha hd hi hne s hstart
  have hcap := period_cap w ha hd hi s hm hprefix
  have hKR : (205632218873398596256:ℝ)≤w.length := by exact_mod_cast hK
  linarith [numeric_cap]

theorem root_one_of_at_most_93
    (verified : ∀ n : ℕ, 0<n → n<2^71 → ReachesOne n)
    (w : List ℕ) (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w)
    (hi : (cycleRoot w).den=1)
    (hc : w.countP (fun a => decide (2≤a))≤93) : cycleRoot w=1 := by
  by_contra hne
  have hh := at_least_94 verified w ha hd hi hne
  omega

theorem ninety_four_distinct_minima_at_barina {n p : ℕ}
    (verified : ∀ t : ℕ, 0<t → t<2^71 → ReachesOne t)
    (hn : 0<n) (hp : 0<p) (hper : collatzStep^[p] n=n)
    (hbad : ¬(n=1 ∨ n=2 ∨ n=4)) :
    ∃ f : Fin 94 → ℕ,Function.Injective f ∧
      ∀ i,HeavyActualMinima.MinimumVisited n (f i) :=
  HeavyActualMinima.distinct_minima_on_given_periodic_orbit hn hp hper hbad
    (at_least_94 verified)

#print axioms prefix_eight
#print axioms period_cap
#print axioms at_least_94
#print axioms root_one_of_at_most_93
#print axioms ninety_four_distinct_minima_at_barina
end
end CollatzConjecture.NinetyFourFromTwoRise
