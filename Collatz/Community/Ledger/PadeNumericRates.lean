import Collatz.Community.Ledger.MerleFiniteBridge
import Collatz.Community.Ledger.PadePrimeCells
import Collatz.Community.Ledger.PadeAdjacentSwitch

/-!
Uniform actual Padé coefficient-size bounds for frozen source277 rate rows.
Model label: GPT-6.1-Sol. This file consumes the other authors' canonical
prime/entropy/adjacent-switch proofs unchanged. Mathematical source: rStation
paper277, Uniform Catalan-Pair Padé Run-Growth Bounds. Existing Mathlib
log-series inequalities supply the logarithm theory; the finite bridge port
retains Eric Merle's CC BY4.0 credit and original revision/source links.

New work here: sound integer-rounded logarithm certificates, all378 frozen
numerator/denominator rate cases, exact source-template transport and actual
positive binomial-sum bounds at BOTH adjacent floor degrees, uniformly in N.
Prime-free bounds need no external number-theoretic hypothesis. High-tier
normalization explicitly requires log(D)>=N*saving. No Growth, unconditional
170 or global Collatz conclusion is claimed.
-/


/- Source component: PadeDyadicLog.lean -/

/-!
Finite integer rounding certificates for rational logarithms, used to check
the concrete Padé entropy-rate numbers of source277. The logarithm series
and tail estimates are the existing Mathlib estimates already used in
Eric Merle's Logs23 finite bridge; only dyadic rounding is new here.
No analytic Growth or prime-distribution hypothesis is assumed.
-/
namespace CollatzConjecture.PadeDyadicLog
open Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

def scale : ℕ := 2^80
def terms : ℕ := 32

def fixedTerm (u v i : ℕ) : ℕ :=
  scale*u^(2*i+1)/(v^(2*i+1)*(2*i+1))

def fixedSum (u v : ℕ) : ℕ := ∑ i ∈ range terms, fixedTerm u v i

def ratioLo (u v : ℕ) : ℚ := ((2*fixedSum u v:ℕ):ℚ)/(scale:ℚ)
def ratioHi (u v : ℕ) : ℚ := ((2*fixedSum u v+2*terms+1:ℕ):ℚ)/(scale:ℚ)

private theorem quotient_cast_bounds (p q : ℕ) (hq : 0 < q) :
    ((p/q:ℕ):ℝ) ≤ (p:ℝ)/q ∧ (p:ℝ)/q ≤ ((p/q:ℕ):ℝ)+1 := by
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  constructor
  · apply (le_div_iff₀ hqR).mpr
    exact_mod_cast Nat.div_mul_le_self p q
  · apply (div_le_iff₀ hqR).mpr
    have h : p ≤ (p/q+1)*q := by simpa only [Nat.mul_comm] using (Nat.lt_mul_div_succ p hq).le
    exact_mod_cast h

private theorem fixedTerm_bounds (u v i : ℕ) (hv : 0 < v) :
    (fixedTerm u v i:ℝ) ≤ (scale:ℝ)*((u:ℝ)/v)^(2*i+1)/(2*i+1:ℕ) ∧
    (scale:ℝ)*((u:ℝ)/v)^(2*i+1)/(2*i+1:ℕ) ≤ (fixedTerm u v i:ℝ)+1 := by
  have hd : 0 < v^(2*i+1)*(2*i+1) := Nat.mul_pos (pow_pos hv _) (by omega)
  have h := quotient_cast_bounds (scale*u^(2*i+1)) (v^(2*i+1)*(2*i+1)) hd
  have he : ((scale*u^(2*i+1):ℕ):ℝ)/((v^(2*i+1)*(2*i+1):ℕ):ℝ) =
      (scale:ℝ)*((u:ℝ)/v)^(2*i+1)/(2*i+1:ℕ) := by
    push_cast
    rw [div_pow]
    simp only [div_div,mul_div_assoc]
  simpa only [fixedTerm,he] using h

/-- Uniform, ordinary-kernel-compatible logarithm enclosure from 32 terms
rounded independently to 80 binary places. -/
theorem ratio_bounds (u v : ℕ) (hv : 0 < v) (hu : 3*u ≤ v) :
    (ratioLo u v:ℝ) ≤ Real.log (((v+u:ℕ):ℝ)/((v-u:ℕ):ℝ)) ∧
    Real.log (((v+u:ℕ):ℝ)/((v-u:ℕ):ℝ)) ≤ (ratioHi u v:ℝ) := by
  have hvR : (0:ℝ) < v := by exact_mod_cast hv
  have hscale : (0:ℝ) < scale := by norm_num [scale]
  let x : ℝ := (u:ℝ)/v
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hx3 : x ≤ 1/3 := by
    dsimp [x]
    apply (div_le_iff₀ hvR).mpr
    have h : (3:ℝ)*u ≤ v := by exact_mod_cast hu
    linarith
  have hx1 : x < 1 := hx3.trans_lt (by norm_num)
  let S : ℝ := ∑ i ∈ range terms, x^(2*i+1)/(2*(i:ℝ)+1)
  have hslo : (fixedSum u v:ℝ) ≤ (scale:ℝ)*S := by
    unfold fixedSum
    rw [Nat.cast_sum]
    dsimp only [S]
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i _
    simpa only [x,mul_div_assoc,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using (fixedTerm_bounds u v i hv).1
  have hshi : (scale:ℝ)*S ≤ (fixedSum u v:ℝ)+terms := by
    calc
      _ = ∑ i ∈ range terms, (scale:ℝ)*(x^(2*i+1)/(2*(i:ℝ)+1)) := by
        dsimp only [S]
        rw [Finset.mul_sum]
      _ ≤ ∑ i ∈ range terms, ((fixedTerm u v i:ℝ)+1) := by
        apply sum_le_sum
        intro i _
        simpa only [x,mul_div_assoc,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using (fixedTerm_bounds u v i hv).2
      _ = _ := by
        rw [sum_add_distrib]
        simp only [sum_const,card_range,nsmul_eq_mul,mul_one]
        rw [← Nat.cast_sum]
        rfl
  have hl := Real.sum_range_le_log_div hx0 hx1 terms
  have hh := Real.log_div_le_sum_range_add hx0 hx1 terms
  change S ≤ 1/2*Real.log ((1+x)/(1-x)) at hl
  change 1/2*Real.log ((1+x)/(1-x)) ≤ S+x^(2*terms+1)/(1-x^2) at hh
  have hx2 : x^2 ≤ (1/3:ℝ)^2 := by gcongr
  have hxp : x^(2*terms+1) ≤ (1/3:ℝ)^(2*terms+1) := by gcongr
  have hden : 0 < 1-x^2 := by nlinarith
  have htail : 2*(x^(2*terms+1)/(1-x^2)) ≤ 1/(scale:ℝ) := by
    calc
      _ ≤ 2*((1/3:ℝ)^(2*terms+1)/(8/9)) := by gcongr; nlinarith
      _ ≤ _ := by norm_num [terms,scale]
  have hratio : (1+x)/(1-x) = (((v+u:ℕ):ℝ)/((v-u:ℕ):ℝ)) := by
    have huv : u ≤ v := by omega
    rw [Nat.cast_add,Nat.cast_sub huv]
    dsimp [x]
    field_simp
  rw [←hratio]
  unfold ratioLo ratioHi
  push_cast
  constructor
  · apply (div_le_iff₀ hscale).mpr
    have hmul := mul_le_mul_of_nonneg_left hl hscale.le
    nlinarith only [hslo,hmul]
  · apply (le_div_iff₀ hscale).mpr
    have hmul := mul_le_mul_of_nonneg_left hh hscale.le
    have htmul := mul_le_mul_of_nonneg_left htail hscale.le
    have hcancel : (scale:ℝ)*(1/(scale:ℝ)) = 1 := by field_simp
    rw [hcancel] at htmul
    nlinarith only [hshi,hmul,htmul]

/-- A checked dyadic range reduction of one positive rational argument. -/
structure LogCode where
  arg : ℚ
  shift : ℤ
  u : ℕ
  v : ℕ
  deriving DecidableEq, Repr

def checkLog (c : LogCode) : Bool :=
  decide (0 < c.v ∧ 3*c.u ≤ c.v ∧
    c.arg = (2:ℚ)^c.shift * (((c.v+c.u:ℕ):ℚ)/((c.v-c.u:ℕ):ℚ)))

def logLower (c : LogCode) : ℚ :=
  (if 0 ≤ c.shift then (c.shift:ℚ)*ratioLo 1 3 else (c.shift:ℚ)*ratioHi 1 3) + ratioLo c.u c.v

def logUpper (c : LogCode) : ℚ :=
  (if 0 ≤ c.shift then (c.shift:ℚ)*ratioHi 1 3 else (c.shift:ℚ)*ratioLo 1 3) + ratioHi c.u c.v

private theorem log_two_fixed :
    (ratioLo 1 3:ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (ratioHi 1 3:ℝ) := by
  have h := ratio_bounds 1 3 (by decide) (by decide)
  have he : (((3+1:ℕ):ℝ)/((3-1:ℕ):ℝ)) = 2 := by norm_num
  rw [he] at h
  exact h

theorem checkLog_sound {c : LogCode} (h : checkLog c = true) :
    (logLower c:ℝ) ≤ Real.log (c.arg:ℝ) ∧ Real.log (c.arg:ℝ) ≤ (logUpper c:ℝ) := by
  simp only [checkLog,decide_eq_true_eq] at h
  obtain ⟨hv,hu,he⟩ := h
  have hpair := ratio_bounds c.u c.v hv hu
  push_cast at hpair
  have htwo := log_two_fixed
  have harg : (c.arg:ℝ) = (2:ℝ)^c.shift * (((c.v+c.u:ℕ):ℝ)/((c.v-c.u:ℕ):ℝ)) := by
    have hc := congrArg (fun q : ℚ => (q:ℝ)) he
    simpa only [Rat.cast_mul,Rat.cast_zpow,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using hc
  have hratio : (0:ℝ) < (((c.v+c.u:ℕ):ℝ)/((c.v-c.u:ℕ):ℝ)) := by
    have hsum : 0 < c.v+c.u := by omega
    have hsub : 0 < c.v-c.u := by omega
    positivity
  have hl : Real.log (c.arg:ℝ) = (c.shift:ℝ)*Real.log 2 +
      Real.log (((c.v+c.u:ℕ):ℝ)/((c.v-c.u:ℕ):ℝ)) := by
    rw [harg,Real.log_mul (zpow_pos (by norm_num : (0:ℝ)<2) c.shift).ne' hratio.ne',Real.log_zpow]
  rw [hl]
  by_cases hk : 0 ≤ c.shift
  · have hkR : (0:ℝ) ≤ c.shift := by exact_mod_cast hk
    have hlo := mul_le_mul_of_nonneg_left htwo.1 hkR
    have hhi := mul_le_mul_of_nonneg_left htwo.2 hkR
    simp only [logLower,logUpper,ite_eq_left hk]
    push_cast
    constructor <;> linarith [hpair.1,hpair.2]
  · have hkR : (c.shift:ℝ) ≤ 0 := by exact_mod_cast (show c.shift ≤ 0 by omega)
    have hlo := mul_le_mul_of_nonpos_left htwo.2 hkR
    have hhi := mul_le_mul_of_nonpos_left htwo.1 hkR
    simp only [logLower,logUpper,ite_eq_right hk]
    push_cast
    constructor <;> linarith [hpair.1,hpair.2]

/-- This producer is untrusted: its finite check must succeed before any
logarithm bound can be used. Its correctness for all inputs is not assumed. -/
def makeLog (arg : ℚ) : LogCode :=
  let initial : ℤ := (arg.num.natAbs.log2:ℤ)-(arg.den.log2:ℤ)
  let shift := if arg < (2:ℚ)^initial then initial-1 else initial
  let m := arg/(2:ℚ)^shift
  let x := (m-1)/(m+1)
  ⟨arg,shift,x.num.natAbs,x.den⟩

structure LogTerm where
  weight : ℚ
  arg : ℚ
  deriving DecidableEq, Repr

def termUpper (t : LogTerm) : ℚ :=
  if 0 ≤ t.weight then t.weight*logUpper (makeLog t.arg)
  else t.weight*logLower (makeLog t.arg)

noncomputable def termValue (t : LogTerm) : ℝ := (t.weight:ℝ)*Real.log (t.arg:ℝ)

theorem termUpper_sound (t : LogTerm) (h : checkLog (makeLog t.arg) = true) :
    termValue t ≤ (termUpper t:ℝ) := by
  have hb := checkLog_sound h
  change (logLower (makeLog t.arg):ℝ) ≤ Real.log (t.arg:ℝ) ∧
    Real.log (t.arg:ℝ) ≤ (logUpper (makeLog t.arg):ℝ) at hb
  unfold termUpper termValue
  by_cases hw : 0 ≤ t.weight
  · rw [ite_eq_left hw]
    push_cast
    exact mul_le_mul_of_nonneg_left hb.2 (by exact_mod_cast hw)
  · rw [ite_eq_right hw]
    push_cast
    exact mul_le_mul_of_nonpos_left hb.1 (by exact_mod_cast (show t.weight ≤ 0 by linarith))

def linearUpper (ts : List LogTerm) (offset : ℚ) : ℚ := (ts.map termUpper).sum+offset
noncomputable def linearValue (ts : List LogTerm) (offset : ℚ) : ℝ := (ts.map termValue).sum+offset
def checkLinear (ts : List LogTerm) (offset : ℚ) : Bool :=
  ts.all (fun t => checkLog (makeLog t.arg)) && decide (linearUpper ts offset ≤ 0)

theorem checkLinear_sound {ts : List LogTerm} {offset : ℚ} (h : checkLinear ts offset = true) :
    linearValue ts offset ≤ 0 := by
  simp only [checkLinear,Bool.and_eq_true,decide_eq_true_eq] at h
  have hsaux : ∀ l : List LogTerm, l.all (fun t => checkLog (makeLog t.arg)) = true →
      (l.map termValue).sum ≤ ((l.map termUpper).sum:ℚ) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons t tail ih =>
      intro hl
      simp only [List.all_cons,Bool.and_eq_true] at hl
      simp only [List.map_cons,List.sum_cons,Rat.cast_add]
      exact add_le_add (termUpper_sound t hl.1) (ih hl.2)
  have hs := hsaux ts h.1
  have hupper : (linearUpper ts offset:ℝ) ≤ 0 := by exact_mod_cast h.2
  unfold linearUpper at hupper
  rw [Rat.cast_add] at hupper
  unfold linearValue
  linarith

def thetaLo : ℚ := 1742684699131/1099511627776
def thetaHi : ℚ := 1742684699132/1099511627776

/-- The exact forty-bit theta interval used by the frozen run covers. -/
theorem theta_bounds : (thetaLo:ℝ) ≤ Real.log 3/Real.log 2 ∧
    Real.log 3/Real.log 2 ≤ (thetaHi:ℝ) := by
  have hlo := checkLinear_sound (ts := [⟨thetaLo,2⟩,⟨-1,3⟩]) (offset:=0)
    (by decide +kernel)
  have hhi := checkLinear_sound (ts := [⟨1,3⟩,⟨-thetaHi,2⟩]) (offset:=0)
    (by decide +kernel)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [linearValue,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    termValue,Rat.cast_neg,Rat.cast_one,Rat.cast_ofNat,Rat.cast_zero,neg_mul,one_mul,add_zero] at hlo hhi
  constructor
  · apply (le_div_iff₀ h2).mpr
    linarith
  · apply (div_le_iff₀ h2).mpr
    linarith

#print axioms ratio_bounds
#print axioms checkLinear_sound
#print axioms theta_bounds
end CollatzConjecture.PadeDyadicLog


/- Source component: PadeRateCertificates.lean -/

/-!
Sound finite numeric certificates for the explicit two-entropy Padé rates.
The generic entropy plane and overhead theorems are imported unchanged from
PadeEntropy. A certificate checks BOTH endpoints of its affine upper plane.
The stated saving is a rational number; a bound on the actual prime product
must be supplied separately before it can be used as cancellation saving.
-/
namespace CollatzConjecture.PadeRateCertificates
open PadeDyadicLog PadeEntropy
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

structure PairCode where
  a : ℚ
  b : ℚ
  u : ℚ
  v : ℚ
  deriving DecidableEq, Repr

structure RateCode where
  first : PairCode
  second : PairCode
  t : ℚ
  top : ℚ
  argument : ℚ
  c : ℚ
  s : ℚ
  nstar : ℕ
  rate : ℚ
  saving : ℚ
  deriving DecidableEq, Repr

def pairTerms (p : PairCode) (t e : ℚ) : List LogTerm :=
  let A := p.a+p.u*(e-t)
  let B := p.b+p.v*(e-t)
  [⟨A+B,p.a+p.b⟩,⟨-A,p.a⟩,⟨-B,p.b⟩]

def overhead (c : RateCode) : ℚ := c.c*c.nstar*(c.s*c.nstar+1)

def endpointTerms (c : RateCode) (e : ℚ) : List LogTerm :=
  pairTerms c.first c.t e ++ pairTerms c.second c.t e ++
    [⟨e,c.argument⟩,⟨1/(c.nstar:ℚ),overhead c⟩,⟨-c.rate,2⟩]

def pairEnds (p : PairCode) (t top : ℚ) : Prop :=
  0 ≤ p.a+p.u*(0-t) ∧ 0 ≤ p.b+p.v*(0-t) ∧
  0 ≤ p.a+p.u*(top-t) ∧ 0 ≤ p.b+p.v*(top-t)

instance (p : PairCode) (t top : ℚ) : Decidable (pairEnds p t top) := by
  unfold pairEnds
  infer_instance

def geometryValid (c : RateCode) : Prop :=
  0 < c.first.a ∧ 0 < c.first.b ∧ 0 < c.second.a ∧ 0 < c.second.b ∧
  0 < c.argument ∧ 0 < c.top ∧ 2 ≤ c.c ∧ 0 ≤ c.s ∧ 4 ≤ c.nstar ∧
  pairEnds c.first c.t c.top ∧ pairEnds c.second c.t c.top

instance (c : RateCode) : Decidable (geometryValid c) := by
  unfold geometryValid
  infer_instance

def checkRate (c : RateCode) : Bool := decide (geometryValid c) &&
  (checkLinear (endpointTerms c 0) (-c.saving) && checkLinear (endpointTerms c c.top) (-c.saving))

noncomputable def pairTilt (p : PairCode) (t x : ℝ) : ℝ :=
  tilt ((p.a:ℝ)+(p.u:ℝ)*(x-t)) ((p.b:ℝ)+(p.v:ℝ)*(x-t)) p.a p.b

noncomputable def pairEntropy (p : PairCode) (t x : ℝ) : ℝ :=
  entropy ((p.a:ℝ)+(p.u:ℝ)*(x-t)) ((p.b:ℝ)+(p.v:ℝ)*(x-t))

noncomputable def plane (c : RateCode) (x : ℝ) : ℝ :=
  pairTilt c.first c.t x + pairTilt c.second c.t x + x*Real.log (c.argument:ℝ) +
    Real.log (overhead c:ℝ)/(c.nstar:ℝ) - c.saving - (c.rate:ℝ)*Real.log 2

noncomputable def objective (c : RateCode) (x : ℝ) : ℝ :=
  pairEntropy c.first c.t x + pairEntropy c.second c.t x + x*Real.log (c.argument:ℝ)

theorem endpointTerms_value (c : RateCode) (e : ℚ) :
    linearValue (endpointTerms c e) (-c.saving) = plane c e := by
  simp only [linearValue,endpointTerms,pairTerms,List.map_append,List.sum_append,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,termValue]
  unfold plane pairTilt tilt
  push_cast
  ring

private theorem affine_nonneg {A u t top x : ℝ}
    (h0 : 0 ≤ A+u*(0-t)) (hT : 0 ≤ A+u*(top-t))
    (hx0 : 0 ≤ x) (hxT : x ≤ top) : 0 ≤ A+u*(x-t) := by
  by_cases hu : 0 ≤ u
  · have hh := mul_nonneg hu hx0
    linarith
  · have hh := mul_le_mul_of_nonpos_left hxT (le_of_lt (lt_of_not_ge hu))
    linarith

private theorem plane_slope (c : RateCode) (x : ℝ) :
    plane c x = plane c 0 + x *
      (((c.first.u:ℝ)+c.first.v)*Real.log ((c.first.a:ℝ)+c.first.b) -
        (c.first.u:ℝ)*Real.log (c.first.a:ℝ) - (c.first.v:ℝ)*Real.log (c.first.b:ℝ) +
       ((c.second.u:ℝ)+c.second.v)*Real.log ((c.second.a:ℝ)+c.second.b) -
        (c.second.u:ℝ)*Real.log (c.second.a:ℝ) - (c.second.v:ℝ)*Real.log (c.second.b:ℝ) +
       Real.log (c.argument:ℝ)) := by
  unfold plane pairTilt tilt
  ring

private theorem plane_le_zero {c : RateCode} {x : ℝ}
    (hx0 : 0 ≤ x) (hxT : x ≤ (c.top:ℝ))
    (h0 : plane c 0 ≤ 0) (hT : plane c c.top ≤ 0) : plane c x ≤ 0 := by
  rw [plane_slope] at hT ⊢
  by_cases hs : 0 ≤
      (((c.first.u:ℝ)+c.first.v)*Real.log ((c.first.a:ℝ)+c.first.b) -
        (c.first.u:ℝ)*Real.log (c.first.a:ℝ) - (c.first.v:ℝ)*Real.log (c.first.b:ℝ) +
       ((c.second.u:ℝ)+c.second.v)*Real.log ((c.second.a:ℝ)+c.second.b) -
        (c.second.u:ℝ)*Real.log (c.second.a:ℝ) - (c.second.v:ℝ)*Real.log (c.second.b:ℝ) +
       Real.log (c.argument:ℝ))
  · have hmul := mul_le_mul_of_nonneg_right hxT hs
    linarith
  · have hmul := mul_nonpos_of_nonneg_of_nonpos hx0 (le_of_lt (lt_of_not_ge hs))
    linarith

/-- A finite, checked pair of endpoint inequalities bounds every coefficient
parameter x and every Padé scale above the source threshold. -/
theorem checkRate_sound {c : RateCode} (h : checkRate c = true)
    {N x : ℝ} (hN : (c.nstar:ℝ) ≤ N) (hx0 : 0 ≤ x) (hxT : x ≤ (c.top:ℝ)) :
    objective c x + Real.log ((c.c:ℝ)*N*((c.s:ℝ)*N+1))/N - c.saving ≤
      (c.rate:ℝ)*Real.log 2 := by
  simp only [checkRate,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨ha,hb,hc,hd,_,_,hc0,hs0,hn,hends1,hends2⟩ := h.1
  have haR : (0:ℝ) < c.first.a := by exact_mod_cast ha
  have hbR : (0:ℝ) < c.first.b := by exact_mod_cast hb
  have hcR : (0:ℝ) < c.second.a := by exact_mod_cast hc
  have hdR : (0:ℝ) < c.second.b := by exact_mod_cast hd
  have hc0R : (2:ℝ) ≤ c.c := by exact_mod_cast hc0
  have hs0R : (0:ℝ) ≤ c.s := by exact_mod_cast hs0
  have hnR : (4:ℝ) ≤ c.nstar := by exact_mod_cast hn
  unfold pairEnds at hends1 hends2
  have hends1R : (0:ℝ) ≤ (c.first.a:ℝ)+c.first.u*(0-(c.t:ℝ)) ∧
      (0:ℝ) ≤ (c.first.b:ℝ)+c.first.v*(0-(c.t:ℝ)) ∧
      (0:ℝ) ≤ (c.first.a:ℝ)+c.first.u*((c.top:ℝ)-(c.t:ℝ)) ∧
      (0:ℝ) ≤ (c.first.b:ℝ)+c.first.v*((c.top:ℝ)-(c.t:ℝ)) := by exact_mod_cast hends1
  have hends2R : (0:ℝ) ≤ (c.second.a:ℝ)+c.second.u*(0-(c.t:ℝ)) ∧
      (0:ℝ) ≤ (c.second.b:ℝ)+c.second.v*(0-(c.t:ℝ)) ∧
      (0:ℝ) ≤ (c.second.a:ℝ)+c.second.u*((c.top:ℝ)-(c.t:ℝ)) ∧
      (0:ℝ) ≤ (c.second.b:ℝ)+c.second.v*((c.top:ℝ)-(c.t:ℝ)) := by exact_mod_cast hends2
  have h1 := entropy_le_tilt
    (affine_nonneg hends1R.1 hends1R.2.2.1 hx0 hxT)
    (affine_nonneg hends1R.2.1 hends1R.2.2.2 hx0 hxT) haR hbR
  have h2 := entropy_le_tilt
    (affine_nonneg hends2R.1 hends2R.2.2.1 hx0 hxT)
    (affine_nonneg hends2R.2.1 hends2R.2.2.2 hx0 hxT) hcR hdR
  have hzero := checkLinear_sound h.2.1
  have htop := checkLinear_sound h.2.2
  rw [endpointTerms_value] at hzero htop
  norm_num only [Rat.cast_zero] at hzero
  have hplane := plane_le_zero hx0 hxT hzero htop
  have hpoly := log_polynomial_overhead_antitone hc0R hs0R hnR hN
  have hoverhead : Real.log ((c.c:ℝ)*(c.nstar:ℝ)*((c.s:ℝ)*c.nstar+1))/(c.nstar:ℝ) =
      Real.log (overhead c:ℝ)/(c.nstar:ℝ) := by
    unfold overhead
    push_cast
    rfl
  rw [hoverhead] at hpoly
  unfold objective pairEntropy at ⊢
  unfold plane pairTilt at hplane
  linarith

#print axioms endpointTerms_value
#print axioms checkRate_sound
end CollatzConjecture.PadeRateCertificates


/- Source component: PadeSourceRates.lean -/

/-!
Exact source277 rate templates. The paper's degree fractions, frozen dyadic
rates and prime-saving numbers are certificate DATA. checkRate_sound proves
all analytic entropy/rate inequalities, without a numerical-rate hypothesis.
A separate theorem about the actual common prime divisor is still necessary
before the rational saving can be used for normalized integer coefficients.
-/
namespace CollatzConjecture.PadeSourceRates
open PadeRateCertificates PadeEntropy
set_option maxHeartbeats 2000000

inductive Kind where
  | numeratorTwo | numeratorThree | denominatorTwo | denominatorThree
  deriving DecidableEq, Repr

structure SourceRate where
  kind : Kind
  a : ℚ
  b : ℚ
  t : ℚ
  nstar : ℕ
  rate : ℚ
  saving : ℚ
  deriving DecidableEq, Repr

def SourceRate.top (r : SourceRate) : ℚ :=
  match r.kind with
  | .numeratorTwo | .numeratorThree => r.a
  | _ => r.b

def SourceRate.argument (r : SourceRate) : ℚ :=
  match r.kind with | .denominatorThree => 9 | _ => 8

def SourceRate.overheadC (r : SourceRate) : ℚ :=
  match r.kind with
  | .numeratorTwo => 54*(1+r.b)
  | .numeratorThree => 72*(1+r.b)
  | _ => 2*(1+r.b)

def SourceRate.overheadS (r : SourceRate) : ℚ :=
  match r.kind with
  | .numeratorTwo | .numeratorThree => r.a
  | _ => r.b

def SourceRate.code (r : SourceRate) : RateCode where
  first := match r.kind with
    | .numeratorTwo => ⟨r.b,r.a-r.t,0,-1⟩
    | .numeratorThree => ⟨r.a-r.t,1-r.a,-1,0⟩
    | _ => ⟨r.a,r.b-r.t,0,-1⟩
  second := match r.kind with
    | .numeratorTwo | .numeratorThree => ⟨r.t,1+r.b-r.t,1,-1⟩
    | _ => ⟨r.t,1-r.a,1,0⟩
  t := r.t
  top := r.top
  argument := r.argument
  c := r.overheadC
  s := r.overheadS
  nstar := r.nstar
  rate := r.rate
  saving := r.saving

noncomputable def SourceRate.entropyExpression (r : SourceRate) (x : ℝ) : ℝ :=
  (match r.kind with
    | .numeratorTwo => entropy r.b ((r.a:ℝ)-x) + entropy x (1+(r.b:ℝ)-x)
    | .numeratorThree => entropy ((r.a:ℝ)-x) (1-(r.a:ℝ)) + entropy x (1+(r.b:ℝ)-x)
    | _ => entropy r.a ((r.b:ℝ)-x) + entropy x (1-(r.a:ℝ))) +
      x*Real.log (r.argument:ℝ)

private theorem pair_orig (a b t : ℚ) (x : ℝ) :
    pairEntropy ⟨b,a-t,0,-1⟩ t x = entropy b ((a:ℝ)-x) := by
  dsimp [pairEntropy]
  push_cast
  congr 1 <;> ring

private theorem pair_shift (a t : ℚ) (x : ℝ) :
    pairEntropy ⟨a-t,1-a,-1,0⟩ t x = entropy ((a:ℝ)-x) (1-(a:ℝ)) := by
  dsimp [pairEntropy]
  push_cast
  congr 1 <;> ring

private theorem pair_den (a b t : ℚ) (x : ℝ) :
    pairEntropy ⟨a,b-t,0,-1⟩ t x = entropy a ((b:ℝ)-x) := by
  dsimp [pairEntropy]
  push_cast
  congr 1 <;> ring

private theorem pair_second_num (b t : ℚ) (x : ℝ) :
    pairEntropy ⟨t,1+b-t,1,-1⟩ t x = entropy x (1+(b:ℝ)-x) := by
  dsimp [pairEntropy]
  push_cast
  congr 1 <;> ring

private theorem pair_second_den (a t : ℚ) (x : ℝ) :
    pairEntropy ⟨t,1-a,1,0⟩ t x = entropy x (1-(a:ℝ)) := by
  dsimp [pairEntropy]
  push_cast
  congr 1 <;> ring

theorem objective_eq_source (r : SourceRate) (x : ℝ) :
    objective r.code x = r.entropyExpression x := by
  cases hk : r.kind <;>
    simp only [objective,SourceRate.code,SourceRate.entropyExpression,hk,
      pair_orig,pair_shift,pair_second_num,pair_second_den]

/-- A certified source row bounds the entire real entropy interval and every
scale N above its printed threshold, not just the saddle-point sample. -/
theorem source_rate_bound {r : SourceRate} (h : checkRate r.code = true)
    {N x : ℝ} (hN : (r.nstar:ℝ) ≤ N) (hx0 : 0 ≤ x) (hxT : x ≤ (r.top:ℝ)) :
    r.entropyExpression x +
      Real.log ((r.overheadC:ℝ)*N*((r.overheadS:ℝ)*N+1))/N - r.saving ≤
        (r.rate:ℝ)*Real.log 2 := by
  have hb := checkRate_sound h hN hx0 hxT
  rw [objective_eq_source] at hb
  exact hb

#print axioms objective_eq_source
#print axioms source_rate_bound
end CollatzConjecture.PadeSourceRates


/- Source component: PadeRateSizes.lean -/

/-! Actual positive Padé sums bounded by the checked source rates.
The known entropy/binomial and adjacent-switch proofs are imported unchanged.
No bound on the actual common prime divisor is inferred from rational data.
-/
namespace CollatzConjecture.PadeRateSizes
open PadeSourceRates PadeRateCertificates PadeEntropy PadeAdjacentSwitch Finset
set_option maxHeartbeats 2000000

noncomputable def polyOverhead (r : SourceRate) (N : ℝ) : ℝ :=
  (r.overheadC:ℝ)*N*((r.overheadS:ℝ)*N+1)

private theorem checked_guards {r : SourceRate} (h : checkRate r.code = true) :
    2 ≤ (r.overheadC:ℝ) ∧ 0 ≤ (r.overheadS:ℝ) ∧ 4 ≤ r.nstar := by
  have hh := h
  simp only [checkRate,Bool.and_eq_true,decide_eq_true_eq] at hh
  have hg : geometryValid r.code := hh.1
  obtain ⟨_,_,_,_,_,_,hc,hs,hn,_⟩ := hg
  exact ⟨by exact_mod_cast hc,by exact_mod_cast hs,hn⟩

private theorem scale_pos {r : SourceRate} (h : checkRate r.code = true)
    {N : ℝ} (hN : (r.nstar:ℝ) ≤ N) : 0 < N := by
  have hn : (4:ℝ) ≤ r.nstar := by exact_mod_cast (checked_guards h).2.2
  linarith

private theorem overhead_pos {r : SourceRate} (h : checkRate r.code = true)
    {N : ℝ} (hN : (r.nstar:ℝ) ≤ N) : 0 < polyOverhead r N := by
  obtain ⟨hc,hs,_⟩ := checked_guards h
  have hNp := scale_pos h hN
  unfold polyOverhead
  exact mul_pos (mul_pos (by linarith) hNp) (by nlinarith [mul_nonneg hs hNp.le])

/-- Exponentiate the certified uniform rate without any numerical hypothesis. -/
theorem coefficient_exp_bound {r : SourceRate} (h : checkRate r.code = true)
    {N x z : ℝ} (hN : (r.nstar:ℝ) ≤ N) (hx0 : 0 ≤ x) (hxT : x ≤ (r.top:ℝ))
    (hz : z ≤ Real.exp (N*r.entropyExpression x)) :
    polyOverhead r N * z ≤ Real.exp (N*((r.rate:ℝ)*Real.log 2+r.saving)) := by
  have hNp := scale_pos h hN
  have hHp := overhead_pos h hN
  have hb := source_rate_bound h hN hx0 hxT
  change r.entropyExpression x + Real.log (polyOverhead r N)/N - r.saving ≤
    (r.rate:ℝ)*Real.log 2 at hb
  have hm := mul_le_mul_of_nonneg_left hb hNp.le
  have hcancel : N * (Real.log (polyOverhead r N)/N) = Real.log (polyOverhead r N) :=
    mul_div_cancel₀ _ hNp.ne'
  have he : Real.log (polyOverhead r N)+N*r.entropyExpression x ≤
      N*((r.rate:ℝ)*Real.log 2+r.saving) := by nlinarith only [hm,hcancel]
  calc
    _ ≤ polyOverhead r N * Real.exp (N*r.entropyExpression x) :=
      mul_le_mul_of_nonneg_left hz hHp.le
    _ = Real.exp (Real.log (polyOverhead r N)+N*r.entropyExpression x) := by
      rw [Real.exp_add,Real.exp_log hHp]
    _ ≤ _ := Real.exp_le_exp.mpr he

private theorem scaled_sum_le {k : ℕ} {f : ℕ → ℝ} {A H E : ℝ}
    (hA : A*(k+1) ≤ H) (hf : ∀ j ∈ range (k+1), 0 ≤ f j)
    (hterm : ∀ j ∈ range (k+1), H*f j ≤ E) :
    A * ∑ j ∈ range (k+1), f j ≤ E := by
  have hs0 : 0 ≤ ∑ j ∈ range (k+1), f j := sum_nonneg hf
  have hsum := sum_le_sum hterm
  simp only [←mul_sum,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hsum
  have hmul := mul_le_mul_of_nonneg_right hA hs0
  have hc : (0:ℝ) < k+1 := by positivity
  nlinarith only [hmul,hsum,hc]

/-- Original numerator: includes6 times the adjacent-degree9(N+q) loss. -/
theorem numerator_two_size {r : SourceRate} (h : checkRate r.code = true)
    (hk : r.kind = .numeratorTwo) {N p q : ℕ}
    (hN : (r.nstar:ℝ) ≤ N) (hpN : p < N) (ha1 : (r.a:ℝ) ≤ 1) (hb : (0:ℝ) ≤ r.b)
    (hp : (p:ℝ) ≤ (N:ℝ)*r.a) (hq : (q:ℝ) ≤ (N:ℝ)*r.b) :
    54*((N+q:ℕ):ℝ)*(numeratorSize N p q 8:ℝ) ≤
      Real.exp ((N:ℝ)*((r.rate:ℝ)*Real.log 2+r.saving)) := by
  have hNp := scale_pos h hN
  have hprod : 54*((N+q:ℕ):ℝ)*((p:ℝ)+1) ≤ polyOverhead r N := by
    have hq' : (N:ℝ)+q ≤ (1+(r.b:ℝ))*N := by nlinarith only [hq]
    have hp' : (p:ℝ)+1 ≤ (r.a:ℝ)*N+1 := by nlinarith only [hp]
    have hm := mul_le_mul hq' hp' (by positivity : (0:ℝ) ≤ (p:ℝ)+1)
      (mul_nonneg (by linarith : (0:ℝ) ≤ 1+(r.b:ℝ)) hNp.le)
    simp only [polyOverhead,SourceRate.overheadC,SourceRate.overheadS,hk,
      Rat.cast_mul,Rat.cast_add,Rat.cast_one,Rat.cast_ofNat,Nat.cast_add]
    nlinarith only [hm]
  push_cast at hprod
  unfold numeratorSize
  push_cast
  apply scaled_sum_le hprod
  · intro j hj
    positivity
  · intro j hj
    have hjp : j ≤ p := by have hh : j < p+1 := mem_range.mp hj; omega
    let x : ℝ := (j:ℝ)/(N:ℝ)
    have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg j) hNp.le
    have hjx : (j:ℝ) = (N:ℝ)*x := by dsimp [x]; rw [mul_div_cancel₀ _ hNp.ne']
    have hxT : x ≤ (r.top:ℝ) := by
      simp only [SourceRate.top,hk]
      have hjpR : (j:ℝ) ≤ p := by exact_mod_cast hjp
      dsimp [x]
      exact (div_le_iff₀ hNp).mpr (by nlinarith only [hjpR,hp])
    have hcoeff := numerator_normalized hpN hjp ha1 hb hp hq hjx hx0 (by norm_num : (0:ℝ)<8)
    have hz : ((p+q-j).choose q:ℝ)*((N+q).choose j:ℝ)*(8:ℝ)^j ≤
        Real.exp ((N:ℝ)*r.entropyExpression x) := by
      simpa only [SourceRate.entropyExpression,SourceRate.argument,hk,Rat.cast_ofNat] using hcoeff
    exact coefficient_exp_bound h hN hx0 hxT hz

/-- Shifted numerator: includes8 times the adjacent-degree9(N+q) loss. -/
theorem numerator_three_size {r : SourceRate} (h : checkRate r.code = true)
    (hk : r.kind = .numeratorThree) {N p q : ℕ}
    (hN : (r.nstar:ℝ) ≤ N) (hpN : p < N) (ha1 : (r.a:ℝ) ≤ 1) (hb : (0:ℝ) ≤ r.b)
    (hp : (p:ℝ) ≤ (N:ℝ)*r.a) (hpl : (N:ℝ)*r.a ≤ (p:ℝ)+1) (hq : (q:ℝ) ≤ (N:ℝ)*r.b) :
    72*((N+q:ℕ):ℝ)*(shiftedNumeratorSize N p q 8:ℝ) ≤
      Real.exp ((N:ℝ)*((r.rate:ℝ)*Real.log 2+r.saving)) := by
  have hNp := scale_pos h hN
  have hprod : 72*((N+q:ℕ):ℝ)*((p:ℝ)+1) ≤ polyOverhead r N := by
    have hq' : (N:ℝ)+q ≤ (1+(r.b:ℝ))*N := by nlinarith only [hq]
    have hp' : (p:ℝ)+1 ≤ (r.a:ℝ)*N+1 := by nlinarith only [hp]
    have hm := mul_le_mul hq' hp' (by positivity : (0:ℝ) ≤ (p:ℝ)+1)
      (mul_nonneg (by linarith : (0:ℝ) ≤ 1+(r.b:ℝ)) hNp.le)
    simp only [polyOverhead,SourceRate.overheadC,SourceRate.overheadS,hk,
      Rat.cast_mul,Rat.cast_add,Rat.cast_one,Rat.cast_ofNat,Nat.cast_add]
    nlinarith only [hm]
  push_cast at hprod
  unfold shiftedNumeratorSize
  push_cast
  apply scaled_sum_le hprod
  · intro j hj
    positivity
  · intro j hj
    have hjp : j ≤ p := by have hh : j < p+1 := mem_range.mp hj; omega
    let x : ℝ := (j:ℝ)/(N:ℝ)
    have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg j) hNp.le
    have hjx : (j:ℝ) = (N:ℝ)*x := by dsimp [x]; rw [mul_div_cancel₀ _ hNp.ne']
    have hxT : x ≤ (r.top:ℝ) := by
      simp only [SourceRate.top,hk]
      have hjpR : (j:ℝ) ≤ p := by exact_mod_cast hjp
      dsimp [x]
      exact (div_le_iff₀ hNp).mpr (by nlinarith only [hjpR,hp])
    have hcoeff := shifted_numerator_normalized hpN hjp ha1 hb hp hpl hq hjx hx0 (by norm_num : (0:ℝ)<8)
    have hz : ((N+q).choose j:ℝ)*((N-1-j).choose (p-j):ℝ)*(8:ℝ)^j ≤
        Real.exp ((N:ℝ)*r.entropyExpression x) := by
      simpa only [SourceRate.entropyExpression,SourceRate.argument,hk,Rat.cast_ofNat] using hcoeff
    exact coefficient_exp_bound h hN hx0 hxT hz

def argumentNat (r : SourceRate) : ℕ :=
  match r.kind with | .denominatorThree => 9 | _ => 8

private theorem argumentNat_cast (r : SourceRate) :
    (argumentNat r:ℝ) = (r.argument:ℝ) := by
  cases hk : r.kind <;> norm_num [argumentNat,SourceRate.argument,hk]

private theorem argumentNat_pos (r : SourceRate) : (0:ℝ) < argumentNat r := by
  cases hk : r.kind <;> norm_num [argumentNat,hk]

/-- Both denominator places, with the actual8/9 arguments and the full
adjacent-degree(N+q) loss and factor2 from the cofactor bound. -/
theorem denominator_size {r : SourceRate} (h : checkRate r.code = true)
    (hk : r.kind = .denominatorTwo ∨ r.kind = .denominatorThree) {N p q : ℕ}
    (hN : (r.nstar:ℝ) ≤ N) (hpN : p < N)
    (ha : (0:ℝ) ≤ r.a) (ha1 : (r.a:ℝ) ≤ 1) (hb : (0:ℝ) ≤ r.b)
    (hp : (p:ℝ) ≤ (N:ℝ)*r.a) (hpl : (N:ℝ)*r.a ≤ (p:ℝ)+1)
    (hq : (q:ℝ) ≤ (N:ℝ)*r.b) :
    2*((N+q:ℕ):ℝ)*(denominatorSize N p q (argumentNat r):ℝ) ≤
      Real.exp ((N:ℝ)*((r.rate:ℝ)*Real.log 2+r.saving)) := by
  have hNp := scale_pos h hN
  have hprod : 2*((N+q:ℕ):ℝ)*((q:ℝ)+1) ≤ polyOverhead r N := by
    have hq' : (N:ℝ)+q ≤ (1+(r.b:ℝ))*N := by nlinarith only [hq]
    have hp' : (q:ℝ)+1 ≤ (r.b:ℝ)*N+1 := by nlinarith only [hq]
    have hm := mul_le_mul hq' hp' (by positivity : (0:ℝ) ≤ (q:ℝ)+1)
      (mul_nonneg (by linarith : (0:ℝ) ≤ 1+(r.b:ℝ)) hNp.le)
    rcases hk with hk | hk <;>
      simp only [polyOverhead,SourceRate.overheadC,SourceRate.overheadS,hk,
        Rat.cast_mul,Rat.cast_add,Rat.cast_one,Rat.cast_ofNat,Nat.cast_add] <;>
      nlinarith only [hm]
  push_cast at hprod
  unfold denominatorSize
  push_cast
  apply scaled_sum_le hprod
  · intro j hj
    positivity
  · intro j hj
    have hjq : j ≤ q := by have hh : j < q+1 := mem_range.mp hj; omega
    let x : ℝ := (j:ℝ)/(N:ℝ)
    have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg j) hNp.le
    have hjx : (j:ℝ) = (N:ℝ)*x := by dsimp [x]; rw [mul_div_cancel₀ _ hNp.ne']
    have hxT : x ≤ (r.top:ℝ) := by
      have hjqR : (j:ℝ) ≤ q := by exact_mod_cast hjq
      have hx : x ≤ (r.b:ℝ) :=
        (div_le_iff₀ hNp).mpr (by nlinarith only [hjqR,hq])
      rcases hk with hk | hk <;> simpa only [SourceRate.top,hk] using hx
    have hcoeff := denominator_normalized hpN hjq ha ha1 hp hpl hq hjx hx0 (argumentNat_pos r)
    have hz : ((p+q-j).choose p:ℝ)*((N-p-1+j).choose j:ℝ)*(argumentNat r:ℝ)^j ≤
        Real.exp ((N:ℝ)*r.entropyExpression x) := by
      rcases hk with hk | hk <;>
        simpa only [SourceRate.entropyExpression,hk,argumentNat_cast] using hcoeff
    exact coefficient_exp_bound h hN hx0 hxT hz

/-- Elementary source guards suffice for all floor and adjacent-degree errors. -/
def validDegrees (r : SourceRate) : Prop :=
  0 ≤ r.a ∧ r.a < 1 ∧ 0 ≤ r.b ∧ 2 ≤ (1-r.a)*(r.nstar:ℚ)

instance (r : SourceRate) : Decidable (validDegrees r) := by
  unfold validDegrees
  infer_instance

noncomputable def floorP (r : SourceRate) (N : ℕ) : ℕ := ⌊(r.a:ℝ)*(N:ℝ)⌋₊
noncomputable def floorQ (r : SourceRate) (N : ℕ) : ℕ := ⌊(r.b:ℝ)*(N:ℝ)⌋₊

private theorem floor_guards {r : SourceRate} (h : validDegrees r) {N : ℕ}
    (hN : (r.nstar:ℝ) ≤ N) :
    floorP r N+1 < N ∧ (0:ℝ) ≤ r.a ∧ (r.a:ℝ) ≤ 1 ∧ (0:ℝ) ≤ r.b ∧
    (floorP r N:ℝ) ≤ (N:ℝ)*r.a ∧ (N:ℝ)*r.a ≤ (floorP r N:ℝ)+1 ∧
    (floorQ r N:ℝ) ≤ (N:ℝ)*r.b := by
  obtain ⟨ha,ha1,hb,hgap⟩ := h
  have haR : (0:ℝ) ≤ r.a := by exact_mod_cast ha
  have ha1R : (r.a:ℝ) < 1 := by exact_mod_cast ha1
  have hbR : (0:ℝ) ≤ r.b := by exact_mod_cast hb
  have hgapR : (2:ℝ) ≤ (1-(r.a:ℝ))*(r.nstar:ℝ) := by exact_mod_cast hgap
  have hgapN : (2:ℝ) ≤ (1-(r.a:ℝ))*N :=
    hgapR.trans (mul_le_mul_of_nonneg_left hN (by linarith))
  have hp : (floorP r N:ℝ) ≤ (N:ℝ)*r.a := by
    simpa only [floorP,mul_comm] using Nat.floor_le (mul_nonneg haR (Nat.cast_nonneg N))
  have hpl : (N:ℝ)*r.a ≤ (floorP r N:ℝ)+1 := by
    simpa only [floorP,mul_comm] using (Nat.lt_floor_add_one ((r.a:ℝ)*(N:ℝ))).le
  have hq : (floorQ r N:ℝ) ≤ (N:ℝ)*r.b := by
    simpa only [floorQ,mul_comm] using Nat.floor_le (mul_nonneg hbR (Nat.cast_nonneg N))
  have hpnR : (floorP r N:ℝ)+2 ≤ N := by nlinarith only [hp,hgapN]
  have hpn : floorP r N+2 ≤ N := by exact_mod_cast hpnR
  exact ⟨by omega,haR,ha1R.le,hbR,hp,hpl,hq⟩

noncomputable def sourceAllowance (r : SourceRate) (N : ℕ) : ℝ :=
  let p := floorP r N
  let q := floorQ r N
  match r.kind with
  | .numeratorTwo => 54*((N+q:ℕ):ℝ)*(numeratorSize N p q 8:ℝ)
  | .numeratorThree => 72*((N+q:ℕ):ℝ)*(shiftedNumeratorSize N p q 8:ℝ)
  | _ => 2*((N+q:ℕ):ℝ)*(denominatorSize N p q (argumentNat r):ℝ)

/-- Actual canonical Padé sums at the actual floor degrees, uniformly in N.
This theorem has no entropy, log-arithmetic, or floor-error hypothesis. -/
theorem source_allowance_bound {r : SourceRate} (h : checkRate r.code = true)
    (hd : validDegrees r) {N : ℕ} (hN : (r.nstar:ℝ) ≤ N) :
    sourceAllowance r N ≤ Real.exp ((N:ℝ)*((r.rate:ℝ)*Real.log 2+r.saving)) := by
  obtain ⟨hpN,ha,ha1,hb,hp,hpl,hq⟩ := floor_guards hd hN
  have hpN' : floorP r N < N := by omega
  cases hk : r.kind
  · simpa only [sourceAllowance,hk] using numerator_two_size h hk hN hpN' ha1 hb hp hq
  · simpa only [sourceAllowance,hk] using numerator_three_size h hk hN hpN' ha1 hb hp hpl hq
  · simpa only [sourceAllowance,hk] using denominator_size h (Or.inl hk) hN hpN' ha ha1 hb hp hpl hq
  · simpa only [sourceAllowance,hk] using denominator_size h (Or.inr hk) hN hpN' ha ha1 hb hp hpl hq

noncomputable def selectedSize (r : SourceRate) (N p' : ℕ) : ℝ :=
  let q := floorQ r N
  match r.kind with
  | .numeratorTwo => 6*(numeratorSize N p' q 8:ℝ)
  | .numeratorThree => 8*(shiftedNumeratorSize N p' q 8:ℝ)
  | _ => 2*(denominatorSize N p' q (argumentNat r):ℝ)

/-- Either adjacent degree selected by the determinant theorem has the
printed size bound, with the source's6/8/2 cofactor factors retained. -/
theorem source_adjacent_size_bound {r : SourceRate} (h : checkRate r.code = true)
    (hd : validDegrees r) {N p' : ℕ} (hN : (r.nstar:ℝ) ≤ N)
    (hp' : p' = floorP r N ∨ p' = floorP r N+1) :
    selectedSize r N p' ≤ Real.exp ((N:ℝ)*((r.rate:ℝ)*Real.log 2+r.saving)) := by
  apply le_trans (b:=sourceAllowance r N) _ (source_allowance_bound h hd hN)
  obtain ⟨hpN,_,_,_,_,_,_⟩ := floor_guards hd hN
  have hpN' : floorP r N < N := by omega
  have hNp : 0 < N := by have hh := scale_pos h hN; exact_mod_cast hh
  have hNq : (1:ℝ) ≤ ((N+floorQ r N:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ N+floorQ r N by omega)
  rcases hp' with rfl | rfl
  · have hn0 : (0:ℝ) ≤ (numeratorSize N (floorP r N) (floorQ r N) 8:ℝ) := Nat.cast_nonneg _
    have hs0 : (0:ℝ) ≤ (shiftedNumeratorSize N (floorP r N) (floorQ r N) 8:ℝ) := Nat.cast_nonneg _
    have hq0 : (0:ℝ) ≤ (denominatorSize N (floorP r N) (floorQ r N) (argumentNat r):ℝ) := Nat.cast_nonneg _
    have hnmono := mul_le_mul_of_nonneg_right hNq hn0
    have hsmono := mul_le_mul_of_nonneg_right hNq hs0
    have hqmono := mul_le_mul_of_nonneg_right hNq hq0
    cases hk : r.kind <;> simp only [selectedSize,sourceAllowance,hk] <;>
      nlinarith only [hn0,hs0,hq0,hnmono,hsmono,hqmono]
  · have hn := numerator_switch_eight hpN' (floorQ r N)
    have hs := shifted_numerator_switch_eight N (floorP r N) (floorQ r N)
    have hq := denominator_switch hpN' (floorQ r N) (argumentNat r)
    have hnR : (numeratorSize N (floorP r N+1) (floorQ r N) 8:ℝ) ≤
        9*((N+floorQ r N:ℕ):ℝ)*(numeratorSize N (floorP r N) (floorQ r N) 8:ℝ) := by exact_mod_cast hn
    have hsR : (shiftedNumeratorSize N (floorP r N+1) (floorQ r N) 8:ℝ) ≤
        9*((N+floorQ r N:ℕ):ℝ)*(shiftedNumeratorSize N (floorP r N) (floorQ r N) 8:ℝ) := by exact_mod_cast hs
    have hqR : (denominatorSize N (floorP r N+1) (floorQ r N) (argumentNat r):ℝ) ≤
        ((N+floorQ r N:ℕ):ℝ)*(denominatorSize N (floorP r N) (floorQ r N) (argumentNat r):ℝ) := by exact_mod_cast hq
    cases hk : r.kind <;> simp only [selectedSize,sourceAllowance,hk] <;> nlinarith only [hnR,hsR,hqR]

/-- High-tier normalization exposes the one remaining prime-saving input.
No conclusion about an actual common prime divisor is hidden in checkRate. -/
theorem normalized_adjacent_size_bound {r : SourceRate} (h : checkRate r.code = true)
    (hd : validDegrees r) {N p' : ℕ} (hN : (r.nstar:ℝ) ≤ N)
    (hp' : p' = floorP r N ∨ p' = floorP r N+1) {D : ℝ}
    (hD : 0 < D) (hlogD : (N:ℝ)*r.saving ≤ Real.log D) :
    selectedSize r N p' / D ≤ Real.exp ((N:ℝ)*(r.rate:ℝ)*Real.log 2) := by
  apply (div_le_iff₀ hD).mpr
  have hb := source_adjacent_size_bound h hd hN hp'
  have hdexp : Real.exp ((N:ℝ)*r.saving) ≤ D := by
    simpa only [Real.exp_log hD] using Real.exp_le_exp.mpr hlogD
  calc
    _ ≤ Real.exp ((N:ℝ)*((r.rate:ℝ)*Real.log 2+r.saving)) := hb
    _ = Real.exp ((N:ℝ)*(r.rate:ℝ)*Real.log 2)*Real.exp ((N:ℝ)*r.saving) := by
      rw [←Real.exp_add]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hdexp (Real.exp_pos _).le

#print axioms coefficient_exp_bound
#print axioms numerator_two_size
#print axioms numerator_three_size
#print axioms denominator_size
#print axioms source_allowance_bound
#print axioms source_adjacent_size_bound
#print axioms normalized_adjacent_size_bound
end CollatzConjecture.PadeRateSizes


/- Source component: PadePrimeFreeRates.lean -/
/-! Frozen paper277 degree fractions and40-bit numeric rate entries.
Original source certificate SHA256:
d68b99f9314368dcb436b3e4ccea97efa836996bc0ce5e51c578923d5938117f.
All logarithmic arithmetic is checked by Lean's kernel (no native evaluator).
The high-tier rational saving is data; its prime-product meaning is separate.
Paper277 and the imported entropy/prime/logarithm authors retain their credits.
-/
namespace CollatzConjecture.PadeFrozenRates
open PadeDyadicLog PadeRateCertificates PadeSourceRates PadeRateSizes
set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- source place 2, row 0, orig
def rate0 : SourceRate := ⟨.numeratorTwo,(11/25),(13/25),(7644994310238719999/18446744073709551616),250,(3036241710667/1099511627776),0⟩
theorem checked0 : checkRate rate0.code = true := by decide +kernel

-- source place 2, row 0, den
def rate1 : SourceRate := ⟨.denominatorTwo,(11/25),(13/25),(9087968583339393933/18446744073709551616),250,(94289231353/34359738368),0⟩
theorem checked1 : checkRate rate1.code = true := by decide +kernel

-- source place 3, row 0, shift
def rate2 : SourceRate := ⟨.numeratorThree,(12/25),(12/25),(8300389865772120147/18446744073709551616),250,(801547431355/274877906944),0⟩
theorem checked2 : checkRate rate2.code = true := by decide +kernel

-- source place 3, row 0, den
def rate3 : SourceRate := ⟨.denominatorThree,(12/25),(12/25),(8370935711767534385/18446744073709551616),250,(721168417121/274877906944),0⟩
theorem checked3 : checkRate rate3.code = true := by decide +kernel

-- source place 3, row 1, shift
def rate4 : SourceRate := ⟨.numeratorThree,(11/25),(12/25),(474613985336395705/1152921504606846976),250,(1510273749503/549755813888),0⟩
theorem checked4 : checkRate rate4.code = true := by decide +kernel

-- source place 3, row 1, den
def rate5 : SourceRate := ⟨.denominatorThree,(11/25),(12/25),(8427952811757664795/18446744073709551616),250,(2920174498749/1099511627776),0⟩
theorem checked5 : checkRate rate5.code = true := by decide +kernel

-- source place 3, row 2, shift
def rate6 : SourceRate := ⟨.numeratorThree,(11/25),(13/25),(3805942929954950979/9223372036854775808),250,(3041102841561/1099511627776),0⟩
theorem checked6 : checkRate rate6.code = true := by decide +kernel

-- source place 3, row 2, den
def rate7 : SourceRate := ⟨.denominatorThree,(11/25),(13/25),(1143187839795316231/2305843009213693952),250,(1554799314783/549755813888),0⟩
theorem checked7 : checkRate rate7.code = true := by decide +kernel

-- source place 3, row 3, shift
def rate8 : SourceRate := ⟨.numeratorThree,(11/25),(11/25),(3787230918872139191/9223372036854775808),250,(2999386671315/1099511627776),0⟩
theorem checked8 : checkRate rate8.code = true := by decide +kernel

-- source place 3, row 3, den
def rate9 : SourceRate := ⟨.denominatorThree,(11/25),(11/25),(7711865217402092241/18446744073709551616),250,(1363862254137/549755813888),0⟩
theorem checked9 : checkRate rate9.code = true := by decide +kernel

-- source place 3, row 4, shift
def rate10 : SourceRate := ⟨.numeratorThree,(2/5),(11/25),(859209510549806029/2305843009213693952),250,(1403687930189/549755813888),0⟩
theorem checked10 : checkRate rate10.code = true := by decide +kernel

-- source place 3, row 4, den
def rate11 : SourceRate := ⟨.denominatorThree,(2/5),(11/25),(7762379426967769095/18446744073709551616),250,(689807498095/274877906944),0⟩
theorem checked11 : checkRate rate11.code = true := by decide +kernel

-- source place 3, row 5, shift
def rate12 : SourceRate := ⟨.numeratorThree,(2/5),(12/25),(1722751954652478867/4611686018427387904),250,(2826275657367/1099511627776),0⟩
theorem checked12 : checkRate rate12.code = true := by decide +kernel

-- source place 3, row 5, den
def rate13 : SourceRate := ⟨.denominatorThree,(2/5),(12/25),(8480750988928250519/18446744073709551616),250,(2953941013557/1099511627776),0⟩
theorem checked13 : checkRate rate13.code = true := by decide +kernel

def rates : List SourceRate := [rate0,rate1,rate2,rate3,rate4,rate5,rate6,rate7,rate8,rate9,rate10,rate11,rate12,rate13]
theorem rates_count : rates.length = 14 := by decide
theorem all_checked : rates.all (fun r => checkRate r.code) = true := by
  simp only [rates,List.all_cons,List.all_nil,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,Bool.true_and]
theorem all_rates_bound {r : SourceRate} (hr : r ∈ rates)
    {N x : ℝ} (hN : (r.nstar:ℝ) ≤ N) (hx0 : 0 ≤ x) (hxT : x ≤ (r.top:ℝ)) :
    r.entropyExpression x +
      Real.log ((r.overheadC:ℝ)*N*((r.overheadS:ℝ)*N+1))/N - r.saving ≤
        (r.rate:ℝ)*Real.log 2 := by
  exact source_rate_bound (List.all_eq_true.mp all_checked r hr) hN hx0 hxT

theorem all_degree_guards : rates.all (fun r => decide (validDegrees r)) = true := by
  decide +kernel

theorem all_actual_size_bounds {r : SourceRate} (hr : r ∈ rates)
    {N p' : ℕ} (hN : (r.nstar:ℝ) ≤ N)
    (hp' : p' = floorP r N ∨ p' = floorP r N+1) :
    selectedSize r N p' ≤ Real.exp ((N:ℝ)*((r.rate:ℝ)*Real.log 2+r.saving)) := by
  exact source_adjacent_size_bound (List.all_eq_true.mp all_checked r hr)
    (of_decide_eq_true (List.all_eq_true.mp all_degree_guards r hr)) hN hp'

theorem all_normalized_size_bounds {r : SourceRate} (hr : r ∈ rates)
    {N p' : ℕ} (hN : (r.nstar:ℝ) ≤ N)
    (hp' : p' = floorP r N ∨ p' = floorP r N+1) {D : ℝ}
    (hD : 0 < D) (hlogD : (N:ℝ)*r.saving ≤ Real.log D) :
    selectedSize r N p' / D ≤ Real.exp ((N:ℝ)*(r.rate:ℝ)*Real.log 2) := by
  exact normalized_adjacent_size_bound (List.all_eq_true.mp all_checked r hr)
    (of_decide_eq_true (List.all_eq_true.mp all_degree_guards r hr)) hN hp' hD hlogD

theorem prime_free_constants : rates.all (fun r => decide (r.saving = 0 ∧ r.nstar = 250)) = true := by
  decide +kernel

/-- Unconditional quantitative bound on the14 actual prime-free Padé sums,
for every integer scale N>=250 and BOTH adjacent degree choices. -/
theorem prime_free_actual_size_bound {r : SourceRate} (hr : r ∈ rates)
    {N p' : ℕ} (hN : 250 ≤ N)
    (hp' : p' = floorP r N ∨ p' = floorP r N+1) :
    selectedSize r N p' ≤ Real.exp ((N:ℝ)*(r.rate:ℝ)*Real.log 2) := by
  have hc : r.saving = 0 ∧ r.nstar = 250 :=
    of_decide_eq_true (List.all_eq_true.mp prime_free_constants r hr)
  have hNR : (r.nstar:ℝ) ≤ N := by rw [hc.2]; exact_mod_cast hN
  simpa only [hc.1,Rat.cast_zero,add_zero,mul_assoc] using all_actual_size_bounds hr hNR hp'

#print axioms prime_free_actual_size_bound

#print axioms all_rates_bound
#print axioms all_actual_size_bounds
#print axioms all_normalized_size_bounds
end CollatzConjecture.PadeFrozenRates


/- Source component: PadeHighTierRatesCompact.lean -/
/-! Compact presentation of the EXACT same frozen182 source277 high-tier rows.
Source certificate d68b99f9314368dcb436b3e4ccea97efa836996bc0ce5e51c578923d5938117f.
No numerical estimate changed; only repeated data/individual check declarations
are shared. Original source/entropy/prime/adjacent/log authors retain credit.
-/
namespace CollatzConjecture.PadeHighFrozenRates
open PadeDyadicLog PadeRateCertificates PadeSourceRates PadeRateSizes
set_option maxHeartbeats 0
set_option maxRecDepth 100000
structure FrozenRow where
  placeThree : Bool
  a25 : ℕ
  b25 : ℕ
  tP64 : ℕ
  tQ64 : ℕ
  p40 : ℕ
  q40 : ℕ
  saving : ℚ

def makeRate (r : FrozenRow) (num : Bool) : SourceRate :=
  ⟨if num then (if r.placeThree then .numeratorThree else .numeratorTwo)
    else (if r.placeThree then .denominatorThree else .denominatorTwo),
   r.a25/25,r.b25/25,(if num then r.tP64 else r.tQ64)/(2:ℚ)^64,
   625000000,(if num then r.p40 else r.q40)/(2:ℚ)^40,r.saving⟩
def rows : List FrozenRow := [
⟨false,13,13,8990867528762011981,8949188253631517632,2799575398161,2350666299102,(2441387964994805365965978384693687971/7486383126002550000000000000000000000)⟩,
⟨false,15,10,10390142209767178145,6679824760747466014,3183483695967,1887723729808,(5260124450283369192585725068237441/22481546566050000000000000000000000)⟩,
⟨false,14,11,9701234014630806778,7458823383312810086,3008305111549,2054878401238,(3054531199920668407276689187963/11532931410000000000000000000000)⟩,
⟨false,13,12,9011212565114901644,8239432654068460459,2788853652429,2191968624055,(6564935936319185347634486398507501/20864760666750000000000000000000000)⟩,
⟨false,13,11,9033480918440934933,7531841912314516869,2872729067830,2126137671473,(519603922632620583936630705426259/2139662274750000000000000000000000)⟩,
⟨false,14,10,9727318095890281787,6756772249383895234,3076859079095,1977401398901,(40205265003919289120599312967751713/200989913593218750000000000000000000)⟩,
⟨false,13,10,9057968570122529269,6826663654679868120,2877470233591,1979144020772,(5269313054060621143517905430527827187/23931880484762250000000000000000000000)⟩,
⟨false,12,12,8339351422468810624,8309062511398139194,2608423586241,2228743809162,(6564935914512649780614071065145027/20864760666750000000000000000000000)⟩,
⟨false,11,11,7681689836393448069,7660280570104354309,2475061183877,2158118879691,(76363279474741997232935681313101/288323285250000000000000000000000)⟩,
⟨false,12,10,8382834996753078315,6890496266614803956,2702775053695,2010955143232,(2634656560893961959166895351351804081/11965940242381125000000000000000000000)⟩,
⟨false,11,10,7702561873398996406,6949077528818138140,2552430334898,2073049310085,(16082105891951011656904867734686921/80395965437287500000000000000000000)⟩,
⟨false,12,9,8407862338415154896,6184601414387346706,2698665213944,1846995906598,(51900378916236244162085189825241/254136132250000000000000000000000)⟩,
⟨false,11,9,7725450575819657488,6239891835271154105,2577394408957,1932694762158,(17685091968963111676959817836870797/105506139771532500000000000000000000)⟩,
⟨false,10,10,7017710007978868050,7003070017322442588,2308275340110,2047863233868,(61368118274243411219430884417999989/262284709937250000000000000000000000)⟩,
⟨false,10,9,7038405234056165608,6290718357715920377,2372150882344,1941173190338,(18175349812601060944892411585590997/101635346777250000000000000000000000)⟩,
⟨false,9,9,6347247010814875142,6337630071196503902,2158931388038,1949078871535,(69786383687223356885369943225088111/368044673621625000000000000000000000)⟩,
⟨false,9,8,6367450599318110194,5623861769053866019,2200839384448,1811530118596,(5646423389573110915307838792152636167/37760889967081531250000000000000000000)⟩,
⟨false,8,8,5670145349285204005,5664134304375081564,1983776306049,1818710051314,(583701170432869758659230024739516743/3679700195296125000000000000000000000)⟩,
⟨false,7,7,4986260554901884407,4982732907154592866,1770435543011,1644546543453,(1627311959502789109336836975503/10973337375000000000000000000000)⟩,
⟨false,6,6,4295460751391564003,4293554564032534902,1559993911570,1467809428946,(52268217097467001338439316676653/395843072625000000000000000000000)⟩,
⟨false,15,11,10362681324995059205,7378697629483820646,3263597016400,2107900969723,(271674223213396471768414058792923/1311982922250000000000000000000000)⟩,
⟨false,7,8,4969611618835263545,5701480788767032040,1834664163717,1903122901787,(1703600223202847221557394280336749301/14382984687113109375000000000000000000)⟩,
⟨false,10,11,6998769158197776941,7717151312286245963,2373674630844,2280737676976,(271674225110184739478125512804857/1311982922250000000000000000000000)⟩,
⟨false,9,10,6328768095181659040,7053023823163592217,2221248042014,2187002788570,(64315579814713563591141451142209781/393427064905875000000000000000000000)⟩,
⟨false,8,9,5652426766718952996,6381085557715186411,2070062675971,2089500388553,(49181739801930269167571937763/423432625000000000000000000000)⟩,
⟨false,14,14,9636417190584973859,9580398560275250291,3049589234098,2524615005560,(378731750189459735152869675272622683/1267488383511350000000000000000000000)⟩,
⟨false,12,13,8320331056008510092,9021287757639188286,2616471190733,2389795307485,(18310410001537201334852610331306608497/56147873445019125000000000000000000000)⟩,
⟨false,12,11,8360101115185347277,7598729334660175823,2695097700757,2160475410093,(25980196594109287942393434297263/106983113737500000000000000000000)⟩,
⟨false,8,10,5636162772813934832,7099400362769781716,2073255890018,2273152366223,(276162517331797158017902358277366619/2198477690805825000000000000000000000)⟩,
⟨false,9,11,6311797510099403248,7769888486570736463,2256603005287,2394679778479,(71560667109102501798267379904053/465115610334375000000000000000000)⟩,
⟨false,11,12,7662573048272556794,8373302335833743151,2545313173729,2388345142479,(1607308953071428305143235348284173/6810026050953125000000000000000000)⟩,
⟨false,14,12,9677605670417428309,8163634550503546611,3086958852080,2277780745909,(77150829028613200865322939810900743/326881250445750000000000000000000000)⟩,
⟨false,10,12,6981363966352441244,8432797290838652167,2414424385818,2486304290170,(240289101417770945597720809148792233/1231020879338250000000000000000000000)⟩,
⟨false,9,12,6296154299116938666,8488087969679087057,2265762048001,2573322619210,(471103180656774376974091063725923/2938755828937500000000000000000000)⟩,
⟨false,15,15,10276184209391834486,10202398588926919503,3279225848930,2670931566985,(507086811091844775033683103716437597/1792668649161390000000000000000000000)⟩,
⟨false,12,14,8302827882656203459,9735222689722026689,2730534799302,2655180733553,(10763982591425615266330518963451/39841086312500000000000000000000)⟩,
⟨false,11,14,7628771510522708523,9804125952318122178,2492230217212,2649087277915,(2130366118706405514645480801862394503/7129622157251343750000000000000000000)⟩,
⟨false,15,14,10294944351399215082,9492850417813022723,3321437623309,2577809824795,(62091661836641391158020192487746801/263077859693250000000000000000000000)⟩,
⟨false,13,15,8955010065339110280,10374356283906754017,2957144664641,2799913524756,(17629361589734436871526880670680550733/67455771235602750000000000000000000000)⟩,
⟨false,14,13,9656092957954239934,8870911481136690365,3101917691858,2435483028771,(1845869585514695536465128466281514369/7486383126002550000000000000000000000)⟩,
⟨false,11,13,7644994310238719999,9087968583339393933,2552244803431,2553119540012,(27688044061197917200138655914438711267/112295746890038250000000000000000000000)⟩,
⟨false,10,13,6965311294026378948,9149862712722185893,2422791708675,2657177818299,(639725552596545685573123384991001007/3147368897499750000000000000000000000)⟩,
⟨false,9,13,6281685827695359249,9207502033763511958,2263671240840,2738238188969,(2244905801924362836750685218879619/12943566099556640625000000000000000)⟩,
⟨false,13,16,8939122162446760207,11089413050821016293,2989905618682,2976735421777,(7183146356263249280111972423579569187/27936553031367750000000000000000000000)⟩,
⟨false,12,15,8286663750280153098,10450706887141471457,2769022993452,2843519448037,(17629361804221973806718642208309771283/67455771235602750000000000000000000000)⟩,
⟨false,10,14,6950456514512475545,9868219280673416170,2391274903538,2786140656830,(683008285475225176739326735293206743/2893856456625750000000000000000000000)⟩,
⟨false,14,18,9571991743336024175,12436386959661442015,3326358074118,3357562589589,(2754152471809117467875703871019269/14116372959150000000000000000000000)⟩,
⟨false,14,15,9618347575900210029,10291872969497520855,3153997449848,2769381106621,(7986120836436271782364193362290116521/31745173995566281250000000000000000000)⟩,
⟨false,13,14,8972201332313117855,9660892566287658638,2916199653942,2613776369217,(146781581478427635851841871061/543287540625000000000000000000)⟩,
⟨false,10,15,6936668088326555262,10587753310199489035,2336761014254,2890315130615,(71837299220142887308852657450808728313/253961391964530250000000000000000000000)⟩,
⟨false,9,14,6268262369207389064,9928024111594191744,2232715426079,2872107146958,(4938355235558765707101553501983869/24162496276939453125000000000000000)⟩,
⟨false,13,17,8924392132143321291,11805916207174113034,3030849060295,3160744352055,(22634356688854651159709044704489551423/91554907895855250000000000000000000000)⟩,
⟨false,14,16,9601691170158824167,11005139807028816056,3224500199827,2979287506841,(147219196953751840004641512994812631/654052289234093750000000000000000000)⟩,
⟨false,12,16,8271687835525311064,11167598794155238206,2799422574209,3022473461184,(3591573208163466243933364433442901783/13968276515683875000000000000000000000)⟩,
⟨false,11,16,7599800765402230901,11240387872994164623,2652679847439,3116777932024,(220828794710794169558827033306401599/981078433851140625000000000000000000)⟩,
⟨false,11,15,7613750699510382575,10521639028729924309,2589264392772,2900466999552,(63888966526396171447913046076740611129/253961391964530250000000000000000000000)⟩,
⟨false,13,18,8910695710275985447,12523736050430194718,3046234246373,3318314023127,(5612089112473205510206196405130989/22187004220631250000000000000000000)⟩,
⟨false,14,17,9586285296885527292,11720028013279386173,3301335197299,3194695065629,(1707006613346446648667014393971226987/8797420721717306250000000000000000000)⟩,
⟨false,15,17,10243025364457631787,11627314390392003086,3432588349591,3092778793165,(3160337975943880949008665656530327645277/14068680846680084625000000000000000000000)⟩,
⟨false,15,16,10258937765755764229,10913952909951767200,3371395671533,2897671083509,(3342802759301126054683355836070861/13682712218175000000000000000000000)⟩,
⟨false,12,17,8257771517079876704,11885773112135118035,2838092674755,3208549039456,(135806142080807847862148414179293727/549329447375131500000000000000000000)⟩,
⟨false,9,15,6255772902972877541,10649559466255948399,2205202729244,3007483395547,(7824781346496392826170489887435555967/33612537171776062500000000000000000000)⟩,
⟨false,9,16,6244121815684324251,11372023631884522782,2125919209605,3089359548203,(47592914163071626474679514493768589/162153296239429687500000000000000000)⟩,
⟨false,12,18,8244804376518108019,12605118598192210880,2851286016485,3368123576935,(224483565653210610523714428135630253/887480168825250000000000000000000000)⟩,
⟨false,11,18,7574679285166836624,12681178273100057211,2741136880298,3507282018927,(573781773323699712894943868149801/2940911033156250000000000000000000)⟩,
⟨false,10,16,6923833347926458033,11308363761847907742,2417108141480,3127756456208,(3038911565665663095889963704562357/12438829289250000000000000000000000)⟩,
⟨false,10,17,6911855184904284437,12029960574106544229,2466920162746,3333235322884,(6320675904731905937839349775286874001781/28137361693360169250000000000000000000000)⟩,
⟨false,13,19,8897926069857376291,13242757525587809392,3085448484230,3498929016480,(323778050005601311775919061658519034450527/1331386352421788412750000000000000000000000)⟩,
⟨false,12,19,8232691044344218639,13325536200945818480,2888384072915,3550685037644,(23127003892260267283596092859248409861581/95099025172984886625000000000000000000000)⟩,
⟨false,11,19,7563326601493910396,13403040075872600795,2774019733316,3689565302292,(16735015020319369622941545633175695426398093/89633208701167580266228125000000000000000000)⟩,
⟨false,13,20,8885990825050942696,13962878270899608221,3116124909453,3670305742260,(27026445598030405344503983521222095902867/113373282781916807650000000000000000000000)⟩,
⟨false,12,20,8221348687668693801,14046937476804228008,2917014789983,3723952983834,(20269834333421603803355874104516095050161/85029962086437605737500000000000000000000)⟩,
⟨false,11,20,7552677843895844881,14125775355541618161,2776773558157,3840775031572,(354873169413560852182456379515217207/1801773307960762500000000000000000000)⟩,
⟨false,10,19,6890142692780839609,13475799630470966359,2535338814410,3709255447506,(27228504423009997488715080226621964401/133499564472524250000000000000000000000)⟩,
⟨false,10,18,6900649419583055120,12752463246360145947,2501110210652,3521807287999,(605922583873257136567140116000903/2825195485750000000000000000000000)⟩,
⟨false,9,18,6223014185143665336,12819444133131013110,2226011036878,3507259054018,(694818117989847134564583019915305670609/2768912024376873375000000000000000000000)⟩,
⟨false,9,17,6233226285091375765,12095341088666036711,2204076191425,3327122263644,(77775572877872239290279969668213971/305423642492718750000000000000000000)⟩,
⟨false,14,22,9523806057980899510,15314084307139806998,3385056158627,3961921343674,(1337472438881967651525584060913282391/6060465537497043750000000000000000000)⟩,
⟨false,13,22,8864312300904632703,15406061885358801835,3187320543646,4021078080984,(4429754664332985216951513750629772139/20009940415664574375000000000000000000)⟩,
⟨false,12,21,8210704990641822254,14769243240292161161,2952605625099,3903434206219,(118024664044944165137538846264724701947/515777067062160750000000000000000000000)⟩,
⟨false,11,21,7542668687916794438,14849315864164837554,2770483923403,3982083052527,(124437693649731250324632931062273329/585351050481697500000000000000000000)⟩,
⟨false,13,23,8854437155380584775,16128969760441733871,3227803809406,4200554157564,(8305819246278802058119954620468109/39695030448328125000000000000000000)⟩,
⟨false,14,21,9534681893471670284,14593031355077650969,3374136493927,3815316148239,(276528207164181160092602143819402039/1300780112181550000000000000000000000)⟩,
⟨false,12,22,8200696517335742126,15492382410225466209,2984312180402,4078353410734,(885950943038911430656242099255168734711/4001988083132914875000000000000000000000)⟩,
⟨false,13,21,8874809639647417298,14684006959153802111,3153695660810,3847948095610,(118024662617343026344358104515962256751/515777067062160750000000000000000000000)⟩,
⟨false,11,22,7533242504887196744,15573600150530254853,2775647001088,4134060984102,(53498897097370580168172014857646951647/242418621499881750000000000000000000000)⟩,
⟨false,13,24,8845129829050133709,16852664677702952161,3221755337961,4333033683953,(17796653166979032271302469961343119689121556727/78713181192257325795831750000000000000000000000)⟩,
⟨false,12,23,8191267374358212066,16216291020256981473,3022934892787,4259571553081,(46512588686463066722738674998375887/222292170510637500000000000000000000)⟩,
⟨false,11,23,7524349232424846140,16298572750633261140,2843695113532,4348207478364,(8662044530966649367594748801093043021803/45866099271886111968750000000000000000000)⟩,
⟨false,12,24,8182368110485605519,16940911367792234049,3015080196811,4393748331192,(17796653063529530609126317200245350558104858487/78713181192257325795831750000000000000000000000)⟩,
⟨false,12,26,8165988309585896456,18392083477201394180,3053211878972,4714434182546,(66513168072447436318318692987571263647/295620087782928562500000000000000000000)⟩,
⟨false,12,25,8173954805284167711,17666191279738733211,3092424279746,4612607024504,(538214561819406552300069863395216926683/2848520786535708375000000000000000000000)⟩,
⟨true,15,9,10357061740950856963,6057179852191455467,3237744738502,1855201450624,(8481829912062146228435325298818683/47429828496050000000000000000000000)⟩,
⟨true,15,10,10390142209767178145,6757834087721476201,3183483696697,1955781925970,(5260124450283369192585725068237441/22481546566050000000000000000000000)⟩,
⟨true,14,11,9701234014630806778,7532855807249893990,3008305112279,2130806156877,(3054531199920668407276689187963/11532931410000000000000000000000)⟩,
⟨true,15,11,10420411202113719610,7461651234279999119,3258284294685,2183063233538,(271674223213396471768414058792923/1311982922250000000000000000000000)⟩,
⟨true,14,12,9726901254213265107,8241849925668010434,3082428423878,2360868763295,(77150829028613200865322939810900743/326881250445750000000000000000000000)⟩,
⟨true,14,14,9772612795628251930,9666163967472914387,3037080956464,2622091666750,(378731750189459735152869675272622683/1267488383511350000000000000000000000)⟩,
⟨true,13,13,9033047011549822182,9022435948664383725,2795703062635,2441685093352,(2441387964994805365965978384693687971/7486383126002550000000000000000000000)⟩,
⟨true,14,13,9750625721930936097,8953029662434012635,3093232847634,2525754835750,(1845869585514695536465128466281514369/7486383126002550000000000000000000000)⟩,
⟨true,13,12,9011212565114901644,8309129937955287266,2788853653159,2275780360718,(6564935936319185347634486398507501/20864760666750000000000000000000000)⟩,
⟨true,14,16,9812065343396910038,11097519377129938145,3205191292815,3091228769321,(147219196953751840004641512994812631/654052289234093750000000000000000000)⟩,
⟨true,13,15,9072265018410649340,10454055216842717302,2946385423807,2905400372782,(17629361589734436871526880670680550733/67455771235602750000000000000000000000)⟩,
⟨true,13,16,9089933184686607911,11172048292730645974,2976070633226,3089479845714,(7183146356263249280111972423579569187/27936553031367750000000000000000000000)⟩,
⟨true,14,15,9793040837842530834,10381052182930232686,3137958632356,2874081543477,(7986120836436271782364193362290116521/31745173995566281250000000000000000000)⟩,
⟨true,13,17,9106468597566573491,11891315716189066761,3014149728077,3280760111213,(22634356688854651159709044704489551423/91554907895855250000000000000000000000)⟩,
⟨true,15,15,10519290248442367938,10301891358953798007,3256892708819,2774779096220,(507086811091844775033683103716437597/1792668649161390000000000000000000000)⟩,
⟨true,13,18,9121974322552633400,12611741538528131427,3026860878927,3445613633904,(5612089112473205510206196405130989/22187004220631250000000000000000000)⟩,
⟨true,13,19,9136541573494064788,13333223144167403181,3063573026169,3633523894012,(323778050005601311775919061658519034450527/1331386352421788412750000000000000000000000)⟩,
⟨true,12,20,8428422011732204998,14129857651149495444,2898040908822,3866653864844,(20269834333421603803355874104516095050161/85029962086437605737500000000000000000000)⟩,
⟨true,13,21,9163175697915685551,14778999280089843952,3127269506641,3997163943535,(118024662617343026344358104515962256751/515777067062160750000000000000000000000)⟩,
⟨true,13,20,9150251329023611115,14055669432145045628,3091903231872,3812206322962,(27026445598030405344503983521222095902867/113373282781916807650000000000000000000000)⟩,
⟨true,12,24,8472849125391996355,17031356200075758427,2988479552574,4565799423758,(17796653063529530609126317200245350558104858487/78713181192257325795831750000000000000000000000)⟩,
⟨true,13,24,9197847649642180949,16953602623242682823,3189448433460,4504245314837,(17796653166979032271302469961343119689121556727/78713181192257325795831750000000000000000000000)⟩,
⟨true,12,28,8508989933148265293,19942176843143484129,3079267707507,5255534234824,(310724370798626783392011140980579903553459/1481025053699441625375000000000000000000000)⟩,
⟨true,12,29,8516992662242534195,20671043535860813679,3091371432629,5416189354854,(1359282492934548354174099708668997817/6415050665109586500000000000000000000)⟩,
⟨true,12,26,8491805461632985032,18485769847701410295,3023383054010,4901200068791,(66513168072447436318318692987571263647/295620087782928562500000000000000000000)⟩,
⟨true,14,9,9643083402872225775,6122535719581533489,3102963151273,1906616032626,(132638190269787014953041826201172219/791296048286493750000000000000000000)⟩,
⟨true,14,10,9673386585393423786,6826314402193567791,3081819168156,2046195262281,(40205265003919289120599312967751713/200989913593218750000000000000000000)⟩,
⟨true,12,23,8462620029444628581,16304994170068165108,2998082478870,4424274402568,(46512588686463066722738674998375887/222292170510637500000000000000000000)⟩,
⟨true,13,9,8934630865164881679,6181675061553913532,2884094190123,1880131173996,(11677585119781698064220260002679/57180629756250000000000000000000)⟩,
⟨true,12,13,8320331056008510092,9086371635699977761,2616471191463,2481502173469,(18310410001537201334852610331306608497/56147873445019125000000000000000000000)⟩,
⟨true,12,22,8451836927319317811,15579255397010757659,2961307615954,4235714767015,(885950943038911430656242099255168734711/4001988083132914875000000000000000000000)⟩,
⟨true,11,21,7721759223679074344,14924853287709267431,2754081401541,4132872519179,(124437693649731250324632931062273329/585351050481697500000000000000000000)⟩,
⟨true,11,22,7732269819918258657,15650898629888567143,2757420820163,4292195385147,(53498897097370580168172014857646951647/242418621499881750000000000000000000000)⟩,
⟨true,13,8,8904635874057222180,5477549663601648404,2880696103698,1707072887947,(473984214109274479605427776636683557/2515063901600250000000000000000000000)⟩,
⟨true,13,14,9053347260920862230,9737467931070345735,2908751886713,2712020807863,(146781581478427635851841871061/543287540625000000000000000000)⟩,
⟨true,13,10,8962219799418944602,6888507273466474809,2886267510723,2048606045385,(5269313054060621143517905430527827187/23931880484762250000000000000000000000)⟩,
⟨true,12,17,8387831027442902409,11961913219629814663,2826169322773,3329325729136,(135806142080807847862148414179293727/549329447375131500000000000000000000)⟩,
⟨true,12,19,8415683649139012522,13406318546118454916,2871613907289,3686068226068,(23127003892260267283596092859248409861581/95099025172984886625000000000000000000000)⟩,
⟨true,11,20,7710667800077674924,14199461376312459713,2762301695952,3984226629015,(354873169413560852182456379515217207/1801773307960762500000000000000000000)⟩,
⟨true,13,11,8987670118356899925,7597745427609657135,2876937010967,2202763021024,(519603922632620583936630705426259/2139662274750000000000000000000000)⟩,
⟨true,12,14,8338924626777642038,9803323631533086387,2727223704006,2754134218445,(10763982591425615266330518963451/39841086312500000000000000000000)⟩,
⟨true,10,17,6962721037684865755,12089422432210841770,2462260727759,3455386141141,(6320675904731905937839349775286874001781/28137361693360169250000000000000000000000)⟩,
⟨true,11,18,7686542651436048093,12750862642637525769,2730887390800,3636081488587,(573781773323699712894943868149801/2940911033156250000000000000000000)⟩,
⟨true,11,19,7698946959571754386,13474777558933238254,2761595240812,3825686683107,(16735015020319369622941545633175695426398093/89633208701167580266228125000000000000000000)⟩,
⟨true,12,18,8402176680860454798,12683644122483450291,2836861313092,3496198419479,(224483565653210610523714428135630253/887480168825250000000000000000000000)⟩,
⟨true,9,16,6244121815684324251,11422107031064686832,2125919210336,3204798039794,(47592914163071626474679514493768589/162153296239429687500000000000000000)⟩,
⟨true,10,18,6974648593072963563,12813873695347613801,2494332468813,3651285960532,(605922583873257136567140116000903/2825195485750000000000000000000000)⟩,
⟨true,11,14,7628771510522708523,9864376124371504527,2492230217942,2748698066237,(2130366118706405514645480801862394503/7129622157251343750000000000000000000)⟩,
⟨true,12,16,8372568046928736588,11241214309759869147,2790172556199,3135963139786,(3591573208163466243933364433442901783/13968276515683875000000000000000000000)⟩,
⟨true,12,15,8356299225182472632,10521646971276034034,2762636686304,2949734324064,(17629361804221973806718642208309771283/67455771235602750000000000000000000000)⟩,
⟨true,11,16,7659435364357837691,11305618814703748342,2647214244726,3230961491334,(220828794710794169558827033306401599/981078433851140625000000000000000000)⟩,
⟨true,10,20,6996593697136958350,14264924979172383795,2548115223681,4029004761710,(81556701106631288917641581704443757429/407879696671697250000000000000000000000)⟩,
⟨true,10,19,6985922318672838156,13539060516996136948,2526567130051,3846069910636,(27228504423009997488715080226621964401/133499564472524250000000000000000000000)⟩,
⟨true,12,12,8300389865772120147,8370935711767534385,2611998868237,2313220372822,(6564935914512649780614071065145027/20864760666750000000000000000000000)⟩,
⟨true,11,15,7644589355062273943,10584450812212875494,2586437566157,3007358283335,(63888966526396171447913046076740611129/253961391964530250000000000000000000000)⟩,
⟨true,10,15,6936668088326555262,10642992474342176945,2336761014984,2997836897104,(71837299220142887308852657450808728313/253961391964530250000000000000000000000)⟩,
⟨true,10,16,6950082256841967430,11365771297710720321,2414703407755,3242588048260,(3038911565665663095889963704562357/12438829289250000000000000000000000)⟩,
⟨true,11,17,7673394592410426283,12027784446092968240,2714757514386,3459879566537,(477961847416351731983419753045360488517/2463277802080845750000000000000000000000)⟩,
⟨true,9,17,6255434477951365546,12147250048962647440,2202042611533,3449896218901,(77775572877872239290279969668213971/305423642492718750000000000000000000)⟩,
⟨true,12,9,8230903519651383787,6235498562308216596,2714912233837,1909898346583,(51900378916236244162085189825241/254136132250000000000000000000000)⟩,
⟨true,12,8,8203872767825853289,5528038395163556342,2714274104565,1734080102782,(23699211029107785153037143951684779/125753195080012500000000000000000000)⟩,
⟨true,12,11,8278954337295936181,7657180918354859283,2702545495576,2237739746566,(25980196594109287942393434297263/106983113737500000000000000000000)⟩,
⟨true,9,18,6266129784226321244,12873087592351704345,2222063328327,3637375958824,(694818117989847134564583019915305670609/2768912024376873375000000000000000000000)⟩,
⟨true,12,10,8255856535234575478,6945296182725508009,2714431433929,2081027337067,(2634656560893961959166895351351804081/11965940242381125000000000000000000000)⟩,
⟨true,11,11,7574461837744278382,7711865217402092241,2484895774016,2235971172495,(76363279474741997232935681313101/288323285250000000000000000000000)⟩,
⟨true,11,13,7611885859909901958,9145502718362529848,2555280580830,2645462766282,(27688044061197917200138655914438711267/112295746890038250000000000000000000000)⟩,
⟨true,11,9,7531255722481147242,6284732571176350644,2595208901604,1996125955907,(17685091968963111676959817836870797/105506139771532500000000000000000000)⟩,
⟨true,10,9,6835159656768261266,6329970882154965302,2390781972830,2005090335582,(18175349812601060944892411585590997/101635346777250000000000000000000000)⟩,
⟨true,10,10,6855104532264719442,7045402660169831919,2323180485487,2119011260277,(61368118274243411219430884417999989/262284709937250000000000000000000000)⟩,
⟨true,11,10,7553659444897841948,6997398146405951165,2566088713261,2143681393098,(16082105891951011656904867734686921/80395965437287500000000000000000000)⟩,
⟨true,11,12,7593823765382331280,8427952811757664795,2551617807817,2473435043976,(1607308953071428305143235348284173/6810026050953125000000000000000000)⟩,
⟨true,10,11,6873676084398448232,7762379426967769095,2385140491202,2359133151752,(271674225110184739478125512804857/1311982922250000000000000000000000)⟩,
⟨true,10,12,6891007818609915468,8480750988928250519,2422705625576,2571962185209,(240289101417770945597720809148792233/1231020879338250000000000000000000000)⟩,
⟨true,10,13,6907216918664088483,9200385514315687942,2428115616089,2750111703032,(639725552596545685573123384991001007/3147368897499750000000000000000000000)⟩,
⟨true,10,14,6922406601707084383,9921166883840699619,2393845199164,2886362863621,(683008285475225176739326735293206743/2893856456625750000000000000000000000)⟩,
⟨true,9,12,6191516806484573738,8529808614620877902,2275347148963,2659508317531,(471103180656774376974091063725923/2938755828937500000000000000000000)⟩,
⟨true,9,15,6232137808371881348,10697719276342803034,2207367329539,3115594559272,(7824781346496392826170489887435555967/33612537171776062500000000000000000000)⟩,
⟨true,10,8,6813688804736401406,5616255827742425580,2415880925595,1844723173822,(11793901243801447994779088416699/78583254750000000000000000000000)⟩,
⟨true,9,11,6176165453040368149,7809209124297227124,2269027857624,2473578883918,(71560667109102501798267379904053/465115610334375000000000000000000)⟩,
⟨true,9,9,6142178681698129492,6371704716160481484,2177717545235,2013444429738,(69786383687223356885369943225088111/368044673621625000000000000000000000)⟩,
⟨true,9,8,6123307833231257542,5655064657737330363,2223204284143,1868651534444,(5646423389573110915307838792152636167/37760889967081531250000000000000000000)⟩,
⟨true,9,10,6159756098711224354,7089799884969131829,2236731125109,2258628075414,(64315579814713563591141451142209781/393427064905875000000000000000000000)⟩,
⟨true,8,11,5481565828650787278,7852763938787123539,2085265014339,2528738854374,(182061691333862867713599524976743/1327238537625000000000000000000000)⟩,
⟨true,8,8,5435562470507231307,5690908427853477813,2005252896534,1876216505310,(583701170432869758659230024739516743/3679700195296125000000000000000000000)⟩,
⟨true,8,10,5467248238969761991,7131001464229894922,2088721840400,2345220647616,(276162517331797158017902358277366619/2198477690805825000000000000000000000)⟩,
⟨true,8,9,5451947796915087181,6410344698593022019,2088418146192,2154281219231,(49181739801930269167571937763/423432625000000000000000000000)⟩,
⟨true,7,9,4764159054804687811,6446237270518839245,1843289220913,2148871129497,(72978548991904890117619671153282257/543726816805046875000000000000000000)⟩,
⟨true,7,7,4735150131150074781,5003132783733514775,1793410801942,1695118614390,(1627311959502789109336836975503/10973337375000000000000000000000)⟩,
⟨true,7,8,4750149816176935990,5724127901026677979,1854746198541,1960986310244,(1703600223202847221557394280336749301/14382984687113109375000000000000000000)⟩,
⟨true,6,6,4040850770901695501,4308480038116177336,1583274821178,1511373002475,(52268217097467001338439316676653/395843072625000000000000000000000)⟩
 ]
def rates : List SourceRate := rows.flatMap (fun r => [makeRate r true,makeRate r false])
theorem rows_count : rows.length = 182 := by decide
theorem rates_count : rates.length = 364 := by decide
theorem all_checked : rates.all (fun r => checkRate r.code) = true := by decide +kernel
def rate0 : SourceRate := makeRate ⟨false,13,13,8990867528762011981,8949188253631517632,2799575398161,2350666299102,(2441387964994805365965978384693687971/7486383126002550000000000000000000000)⟩ true
theorem checked0 : checkRate rate0.code = true := by decide +kernel
theorem all_rates_bound {r : SourceRate} (hr : r ∈ rates)
    {N x : ℝ} (hN : (r.nstar:ℝ) ≤ N) (hx0 : 0 ≤ x) (hxT : x ≤ (r.top:ℝ)) :
    r.entropyExpression x +
      Real.log ((r.overheadC:ℝ)*N*((r.overheadS:ℝ)*N+1))/N - r.saving ≤
        (r.rate:ℝ)*Real.log 2 := by
  exact source_rate_bound (List.all_eq_true.mp all_checked r hr) hN hx0 hxT

theorem all_degree_guards : rates.all (fun r => decide (validDegrees r)) = true := by
  decide +kernel

theorem all_actual_size_bounds {r : SourceRate} (hr : r ∈ rates)
    {N p' : ℕ} (hN : (r.nstar:ℝ) ≤ N)
    (hp' : p' = floorP r N ∨ p' = floorP r N+1) :
    selectedSize r N p' ≤ Real.exp ((N:ℝ)*((r.rate:ℝ)*Real.log 2+r.saving)) := by
  exact source_adjacent_size_bound (List.all_eq_true.mp all_checked r hr)
    (of_decide_eq_true (List.all_eq_true.mp all_degree_guards r hr)) hN hp'

theorem all_normalized_size_bounds {r : SourceRate} (hr : r ∈ rates)
    {N p' : ℕ} (hN : (r.nstar:ℝ) ≤ N)
    (hp' : p' = floorP r N ∨ p' = floorP r N+1) {D : ℝ}
    (hD : 0 < D) (hlogD : (N:ℝ)*r.saving ≤ Real.log D) :
    selectedSize r N p' / D ≤ Real.exp ((N:ℝ)*(r.rate:ℝ)*Real.log 2) := by
  exact normalized_adjacent_size_bound (List.all_eq_true.mp all_checked r hr)
    (of_decide_eq_true (List.all_eq_true.mp all_degree_guards r hr)) hN hp' hD hlogD

#print axioms all_rates_bound
#print axioms all_actual_size_bounds
#print axioms all_normalized_size_bounds
end CollatzConjecture.PadeHighFrozenRates
