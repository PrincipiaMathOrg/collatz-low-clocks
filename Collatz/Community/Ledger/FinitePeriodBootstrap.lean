import Collatz.Community.Ledger.HercherVerifiedFloor

/-!
# Finite period bootstrap certificates for actual Collatz cycles

This checker composes the existing rational lattice and actual-window
arguments. It distinguishes a convergence verification from an independent
floor on every heavy endpoint: the latter gives the weaker mean `1/B`,
not the verified mean `97/(162 B)` or its boundary-discounted prefix.

The analytic and lattice theorems are imported, not reproved here. The
prefix-parametric window bridge below follows `actual_window_control`
in HercherVerifiedFloor, which credits Hercher and the Apache-2.0 port by
Azad and Shastri L. Nimmagadda. Project phase/clock/logarithm results retain
their existing authors' credit. This file adds certificate semantics and
the independent-floor consumer; it claims no new literature bound.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096

namespace CollatzConjecture.FinitePeriodBootstrap

open Finset HeavyCyclic HercherFloor Fin.CommRing

/-- Which mathematical input justifies a certificate's mean and prefix. -/
inductive FloorMode where
  | verified
  | endpoints
  deriving DecidableEq, Repr

def initialCap : FloorMode → ℕ → ℕ → ℚ
  | .verified, B, N => globalCap B N
  | .endpoints, B, N => (N : ℚ) / B

def remainderCap : FloorMode → ℕ → ℕ → ℚ
  | .verified, B, r => prefixCap B r
  | .endpoints, B, r => (r : ℚ) / B

def localWindowCap (P : ℕ → ℚ) (N H V W : ℕ) : ℚ :=
  P (N-H) + 1/((2:ℚ)^V-1) + (H-1:ℕ)/(2:ℚ)^W

def WindowControlWith (P : ℕ → ℚ) (N k s : ℕ) : Prop :=
  ∀ H V W : ℕ, 0<H → H≤N → 1≤V → 100*W≤158*(V-1) →
    (V:ℝ)*((N:ℝ)*(geom H:ℝ))≤(H:ℝ)*k →
    (s:ℝ)*Real.log 2-k*Real.log 3≤(localWindowCap P N H V W:ℝ)

theorem localWindowCap_real (P : ℕ → ℚ) (N H V W : ℕ) :
    (localWindowCap P N H V W:ℝ) =
      (P (N-H):ℝ)+1/((2:ℝ)^V-1)+(H-1:ℕ)/(2:ℝ)^W := by
  simp [localWindowCap]

/-- The existing actual-window argument only needs bounds for the
complementary prefix. No convergence assertion occurs in this bridge. -/
theorem actual_window_of_prefix (w : List ℕ) (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    [NeZero (heavy w).card] {N : ℕ} (hm : (heavy w).card≤N)
    (P : ℕ → ℚ) (hP0 : ∀ r,0≤P r) (hPmono : Monotone P)
    (hprefix : ∀ (s : Fin (heavy w).card) (r : ℕ),
      (∑ j∈range r,actualCost w (s+(j:Fin (heavy w).card)))≤(P r:ℝ)) :
    WindowControlWith P N w.length w.sum := by
  intro H V W hH hHN hV hW hsize
  let m := (heavy w).card
  let X : Fin m→ℝ := actualClock w
  let c : Fin m→ℝ := actualCost w
  have hδ : 1<delta := by linarith [delta_crude.1]
  have hδ0 : 0≤delta := by linarith
  have hVp : (0:ℝ)<V := by exact_mod_cast hV
  have hN : (0:ℝ)<N := by exact_mod_cast lt_of_lt_of_le hH hHN
  have hperiod : (w.length:ℝ)≤∑ i,X i := actual_period_le_clock w ha hd hi
    (Finset.card_pos.mp (Nat.pos_of_ne_zero (NeZero.ne m)))
  have hX : ∀ i,0<X i := actualClock_pos w hd
  have hstep : ∀ i,X (i+1)≤delta*X i := actualClock_step w ha hd hi
  have hdef : (w.sum:ℝ)*Real.log 2-w.length*Real.log 3=∑ i,c i :=
    defect_eq_sum_cost w ha hd hi
  have hG : (∑ j∈range H,delta^j)≤(geom H:ℝ) := exact_geom_le H
  have h3 (i : Fin m) : 3*c i≤phi (X i) := by
    have hh := actualCost_le_phi w hd i
    change c i≤phi (X i)/3 at hh
    linarith
  rw [localWindowCap_real]
  by_cases hsmall : m≤H
  · have hg : (∑ j∈range m,delta^j)≤(geom H:ℝ) := by
      apply le_trans ?_ hG
      exact sum_le_sum_of_subset_of_nonneg (range_mono hsmall)
        (fun j _ _ => pow_nonneg hδ0 j)
    have hbase : (V:ℝ)*(geom H:ℝ)≤w.length := by
      apply (mul_le_mul_iff_left₀ hN).mp
      calc
        ((V:ℝ)*(geom H:ℝ))*(N:ℝ)=(V:ℝ)*((N:ℝ)*(geom H:ℝ)) := by ring
        _≤(H:ℝ)*w.length := hsize
        _≤(N:ℝ)*w.length :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hHN) (Nat.cast_nonneg _)
        _=(w.length:ℝ)*N := by ring
    have hgsize : (V:ℝ)*(∑ j∈range m,delta^j)≤∑ i,X i :=
      ((mul_le_mul_of_nonneg_left hg hVp.le).trans hbase).trans hperiod
    have hb := cyclic_window_bound hδ X hX hstep hVp hgsize
    simp only [Real.rpow_natCast] at hb
    have hcost : 3*(∑ i,c i)≤∑ i,phi (X i) := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => h3 i
    have hc := phi_to_cost delta_crude.1 hV hW hcost hb
    have hratio : ((m-1:ℕ):ℝ)/(2:ℝ)^W≤((H-1:ℕ):ℝ)/(2:ℝ)^W :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le_sub_right hsmall 1)
        (by positivity)
    have hpre : (0:ℝ)≤(P (N-H):ℝ) := by exact_mod_cast hP0 (N-H)
    rw [hdef]
    linarith
  · have hHm : H < m := by omega
    obtain ⟨J,rfl⟩ : ∃ J,H=J+1 := ⟨H-1,by omega⟩
    have hprod : (m:ℝ)*(∑ j∈range (J+1),delta^j)≤(N:ℝ)*(geom (J+1):ℝ) :=
      mul_le_mul (by exact_mod_cast hm) hG
        (sum_nonneg fun j _ => pow_nonneg hδ0 j) (Nat.cast_nonneg N)
    have hsize' : (V:ℝ)*((m:ℝ)*(∑ j∈range (J+1),delta^j))≤(J+1:ℕ)*w.length :=
      (mul_le_mul_of_nonneg_left hprod hVp.le).trans hsize
    obtain ⟨s,hw⟩ := exists_bounded_window hδ X hX hstep hperiod hVp hsize'
    simp only [Real.rpow_natCast] at hw
    have hcost : 3*(∑ j∈range (J+1),c (s+(j:Fin m)))≤
        ∑ j∈range (J+1),phi (X (s+(j:Fin m))) := by
      rw [mul_sum]
      exact sum_le_sum fun j _ => h3 _
    have hc := phi_to_cost delta_crude.1 hV hW hcost hw
    have hout := hprefix (s+((J+1:ℕ):Fin m)) (m-(J+1))
    have hp : (P (m-(J+1)):ℝ)≤(P (N-(J+1)):ℝ) := by
      exact_mod_cast hPmono (Nat.sub_le_sub_right hm (J+1))
    have htotal := cyclic_sum_split c s hHm.le
    rw [hdef,htotal]
    simp only [Nat.add_sub_cancel]
    change (∑ j∈range (J+1),c (s+(j:Fin m)))+
      (∑ j∈range (m-(J+1)),c (s+((J+1:ℕ):Fin m)+(j:Fin m)))≤_
    linarith

/-- The cycle data required by the arithmetic checker. -/
structure Resources (mode : FloorMode) (B N k s : ℕ) : Prop where
  positive_period : 0<k
  nonnegative_defect : 0≤(s:ℝ)*Real.log 2-k*Real.log 3
  initial : (s:ℝ)*Real.log 2-k*Real.log 3≤(initialCap mode B N:ℝ)
  windows : WindowControlWith (remainderCap mode B) N k s

theorem resources_verified (w : List ℕ) (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1)
    [NeZero (heavy w).card] {B N : ℕ} (hB : 2≤B)
    (hv : CycleHeightGap.LowConverges B) (hm : (heavy w).card≤N) :
    Resources .verified B N w.length w.sum := by
  have hk : 0<w.length := by
    have hc := Nat.pos_of_ne_zero (NeZero.ne (heavy w).card)
    have hh := List.countP_le_length (p:=fun a:ℕ=>decide (2≤a)) (l:=w)
    rw [card_heavy] at hc
    omega
  refine ⟨hk,?_,?_,?_⟩
  · rw [defect_eq_sum_cost w ha hd hi]
    exact sum_nonneg fun i _ => actualCost_nonneg w hd i
  · have hh := defect_le_discrete_verified w ha hd hi hne hB hv
    have hmR : (w.countP (fun a=>decide (2≤a)):ℝ)≤N := by
      exact_mod_cast (show w.countP (fun a=>decide (2≤a))≤N by rwa [card_heavy] at hm)
    have hBN : (0:ℝ)≤97/(162*(B:ℝ)) := by positivity
    apply hh.trans
    simpa [initialCap,globalCap,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]
      using mul_le_mul_of_nonneg_right hmR hBN
  · exact actual_window_control w ha hd hi hne (by omega) hv hm

/-- An independent endpoint floor gives raw inverse-height prefix bounds.
It does not establish any finite-convergence verification. -/
theorem resources_endpoints (w : List ℕ) (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    [NeZero (heavy w).card] {B N : ℕ} (hB : 0<B)
    (hf : ∀ i : Fin (heavy w).card,B≤endpoint w i) (hm : (heavy w).card≤N) :
    Resources .endpoints B N w.length w.sum := by
  have hBR : (0:ℝ)<B := by exact_mod_cast hB
  have hc (i : Fin (heavy w).card) : actualCost w i≤1/(B:ℝ) := by
    -- Same inverse-height consequence used by NinetyThreeMinima;
    -- no finite three-rise certificate is needed for this elementary step.
    have he : (2:ℝ)^actualClock w i=(endpoint w i:ℝ)+1 :=
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
    have hiCost : actualCost w i≤1/(endpoint w i:ℝ) := by
      calc
        actualCost w i≤3/(endpoint w i:ℝ)/3 := by
          simpa only [phi,he,add_sub_cancel_right] using actualCost_le_phi w hd i
        _=1/(endpoint w i:ℝ) := by ring
    exact hiCost.trans (one_div_le_one_div_of_le hBR (by exact_mod_cast hf i))
  have hp (s : Fin (heavy w).card) (r : ℕ) :
      (∑ j∈range r,actualCost w (s+(j:Fin (heavy w).card)))≤
        (remainderCap .endpoints B r:ℝ) := by
    calc
      _≤∑ _j∈range r,(1:ℝ)/(B:ℝ) := sum_le_sum fun j _ => hc _
      _=(remainderCap .endpoints B r:ℝ) := by simp [remainderCap,div_eq_mul_inv]
  have hk : 0<w.length := by
    have hcard := Nat.pos_of_ne_zero (NeZero.ne (heavy w).card)
    have hh := List.countP_le_length (p:=fun a:ℕ=>decide (2≤a)) (l:=w)
    rw [card_heavy] at hcard
    omega
  refine ⟨hk,?_,?_,?_⟩
  · rw [defect_eq_sum_cost w ha hd hi]
    exact sum_nonneg fun i _ => actualCost_nonneg w hd i
  · rw [defect_eq_sum_cost w ha hd hi]
    calc
      _≤∑ _i : Fin (heavy w).card,(1:ℝ)/(B:ℝ) := sum_le_sum fun i _ => hc i
      _=(heavy w).card/(B:ℝ) := by simp;ring
      _≤N/(B:ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hm) hBR.le
      _=(initialCap .endpoints B N:ℝ) := by simp [initialCap]
  · apply actual_window_of_prefix w ha hd hi hm (remainderCap .endpoints B)
    · intro r;simp only [remainderCap];positivity
    · intro r t hrt
      simp only [remainderCap]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hrt) (by positivity)
    · exact hp

/-- Unimodular adjacent fractions and a rational error lower bound. -/
structure LatticePacket where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  error : ℚ
  deriving Repr

def LatticePacket.Valid (p : LatticePacket) (C : ℚ) : Prop :=
  ((p.a:ℤ)*p.d-p.b*p.c=1 ∨ (p.a:ℤ)*p.d-p.b*p.c= -1) ∧
  0<p.b ∧ 0<p.d ∧ 0<p.error ∧
  (((p.a:ℚ)-p.b*deltaLo≤ -p.error ∧ 0<(p.c:ℚ)-p.d*deltaHi) ∨
    (p.error≤(p.a:ℚ)-p.b*deltaHi ∧ (p.c:ℚ)-p.d*deltaLo<0)) ∧
  C<p.error*(693/1000)

instance (p : LatticePacket) (C : ℚ) : Decidable (p.Valid C) := by
  unfold LatticePacket.Valid
  infer_instance

inductive CapSource where
  | initial
  | window (H V W : ℕ)
  deriving Repr

def CapSource.cap (src : CapSource) (mode : FloorMode) (B N : ℕ) : ℚ :=
  match src with
  | .initial => initialCap mode B N
  | .window H V W => localWindowCap (remainderCap mode B) N H V W

def CapSource.Admissible (src : CapSource) (N K : ℕ) : Prop :=
  match src with
  | .initial => True
  | .window H V W => 0<H ∧ H≤N ∧ 1≤V ∧ 100*W≤158*(V-1) ∧
      (V:ℚ)*((N:ℚ)*geom H)≤(H:ℚ)*K

instance (src : CapSource) (N K : ℕ) : Decidable (src.Admissible N K) := by
  cases src <;> unfold CapSource.Admissible <;> infer_instance

structure Step where
  source : CapSource
  lattice : LatticePacket
  deriving Repr

def Step.Valid (step : Step) (mode : FloorMode) (B N K : ℕ) : Prop :=
  step.source.Admissible N K ∧ step.lattice.Valid (step.source.cap mode B N)

instance (step : Step) (mode : FloorMode) (B N K : ℕ) :
    Decidable (step.Valid mode B N K) := by
  unfold Step.Valid
  infer_instance

/-- Checks every step at the previously proved lower bound, never at a
conjectured upper bound or a desired output. -/
def check (mode : FloorMode) (B N : ℕ) : ℕ → List Step → Bool
  | _, [] => true
  | K, step::tail => decide (step.Valid mode B N K) &&
      check mode B N (max K step.lattice.d) tail

def lowerBound : ℕ → List Step → ℕ
  | K, [] => K
  | K, step::tail => lowerBound (max K step.lattice.d) tail

theorem source_sound {mode : FloorMode} {B N k s K : ℕ}
    (hr : Resources mode B N k s) (hK : K≤k) (src : CapSource)
    (hs : src.Admissible N K) :
    (s:ℝ)*Real.log 2-k*Real.log 3≤(src.cap mode B N:ℝ) := by
  cases src with
  | initial => exact hr.initial
  | window H V W =>
    rcases hs with ⟨hH,hHN,hV,hW,hshape⟩
    apply hr.windows H V W hH hHN hV hW
    have hshapeR : (V:ℝ)*((N:ℝ)*(geom H:ℝ))≤(H:ℝ)*(K:ℝ) := by
      exact_mod_cast hshape
    exact hshapeR.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hK) (Nat.cast_nonneg H))

/-- Kernel-checkable finite certificates imply period bounds for their
actual semantic resources, by induction over the entire chain. -/
theorem checked_sound {mode : FloorMode} {B N k s K : ℕ}
    (hr : Resources mode B N k s) (hK : K≤k) (cert : List Step)
    (hc : check mode B N K cert=true) : lowerBound K cert≤k := by
  induction cert generalizing K with
  | nil => exact hK
  | cons step tail ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
    rcases hc.1 with ⟨hsource,hdet,hb,hd,hE,hsign,hcap⟩
    have hbound := rational_lattice_step step.lattice.a step.lattice.b
      step.lattice.c step.lattice.d step.lattice.error
      (step.source.cap mode B N) hdet hb hd hE hsign hcap
      hr.positive_period hr.nonnegative_defect (source_sound hr hK step.source hsource)
    exact ih (max_le hK hbound) hc.2

/-- An actual input for the chosen mode. Endpoint floors never silently
become convergence verifications. -/
def ActualInput (mode : FloorMode) (B : ℕ) (w : List ℕ) : Prop :=
  match mode with
  | .verified => CycleHeightGap.LowConverges B
  | .endpoints => ∀ i : Fin (heavy w).card,B≤endpoint w i

/-- End-to-end soundness on every positive integral nontrivial actual
cycle, for either a verified range or an independent floor on all endpoints. -/
theorem checked_actual (w : List ℕ) (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1)
    {mode : FloorMode} {B N : ℕ} (hB : 2≤B)
    (hinput : ActualInput mode B w) (hm : (heavy w).card≤N)
    (cert : List Step) (hc : check mode B N 1 cert=true) :
    lowerBound 1 cert≤w.length := by
  have h12 := HeavyExponentDefect.twelve_le_heavy w ha hd hi hne
  have hcard : 0<(heavy w).card := by rw [card_heavy];omega
  let : NeZero (heavy w).card := ⟨Nat.ne_of_gt hcard⟩
  have hr : Resources mode B N w.length w.sum := by
    cases mode with
    | verified => exact resources_verified w ha hd hi hne hB hinput hm
    | endpoints => exact resources_endpoints w ha hd hi (by omega) hinput hm
  exact checked_sound hr hr.positive_period cert hc

/-- New parameter instance: at most 177 heavy destinations, every endpoint
at least 2^75. This has no assumption of convergence below 2^75. -/
def floor75Certificate : List Step := [
  ⟨.initial,⟨79641170620168673833,50247984153525417450,
    123139092617126647266,77692117359936589403,9/10^21⟩⟩,
  ⟨.window 87 88 137,⟨202780263237295321099,127940101513462006853,
    325919355854421968365,205632218873398596256,47/10^22⟩⟩]

theorem floor75Certificate_checked :
    check .endpoints (2^75) 177 1 floor75Certificate=true := by
  norm_num [check,Step.Valid,CapSource.Admissible,CapSource.cap,LatticePacket.Valid,
    floor75Certificate,initialCap,localWindowCap,remainderCap,deltaLo,deltaHi,
    geom,sum_range_succ]

/-- The same packet cannot certify a weaker floor, an inflated count,
or its window before the necessary period lower bound has been proved. -/
theorem floor75Certificate_rejects_invalid_contexts :
    check .endpoints (2^74) 177 1 floor75Certificate=false ∧
    check .endpoints (2^75) 500 1 floor75Certificate=false ∧
    check .endpoints (2^75) 177 1 floor75Certificate.reverse=false := by
  norm_num [check,Step.Valid,CapSource.Admissible,CapSource.cap,LatticePacket.Valid,
    floor75Certificate,initialCap,localWindowCap,remainderCap,deltaLo,deltaHi,
    geom,sum_range_succ]

theorem period_lower_177_floor75 (w : List ℕ) (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1)
    (hm : (heavy w).card≤177)
    (hf : ∀ i : Fin (heavy w).card,2^75≤endpoint w i) :
    205632218873398596256≤w.length := by
  have hh := checked_actual w ha hd hi hne (by norm_num : 2≤(2:ℕ)^75)
    (mode:=.endpoints) hf hm floor75Certificate floor75Certificate_checked
  simpa [lowerBound,floor75Certificate] using hh

/-- A least-endpoint bin supplies the required floor on all endpoints.
The upper end of the bin is not needed for this period lower bound. -/
theorem period_lower_177_of_least_floor75 (w : List ℕ) (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1)
    (hm : (heavy w).card≤177)
    (s : Fin (heavy w).card) (hs : ∀ i,endpoint w s≤endpoint w i)
    (hf : 2^75≤endpoint w s) : 205632218873398596256≤w.length :=
  period_lower_177_floor75 w ha hd hi hne hm (fun i=>hf.trans (hs i))

#print axioms actual_window_of_prefix
#print axioms resources_verified
#print axioms resources_endpoints
#print axioms checked_sound
#print axioms checked_actual
#print axioms floor75Certificate_checked
#print axioms floor75Certificate_rejects_invalid_contexts
#print axioms period_lower_177_floor75
#print axioms period_lower_177_of_least_floor75

end CollatzConjecture.FinitePeriodBootstrap


/-!
# Initial resources for the conditional 179-minimum argument

The existing 375-valley cutoff, finite logarithmic gap and actual clock
growth imply the initial height/period bounds without an external
E2/Rhin bootstrap assumption. No verified convergence range, Padé rate,
growth table, or minimum-height upper bound is assumed here.

The least-endpoint argument generalizes RowFreeCycleResources' existing
169-destination proof to every count below 375. Its authors and the
underlying valley/logarithm/clock authors retain credit. The new consumer
connects those resources to the 178-destination countercase of the
conditional 179 argument; it does not prove its remaining analytic inputs
or unrestricted cycle exclusion.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096

namespace CollatzConjecture.CycleBootstrapWithoutRhin

open Finset HeavyCyclic HercherFloor Fin.CommRing

/-- Every nontrivial actual cycle with fewer than 375 heavy destinations
has a least endpoint with clock at most 345, from canonical project proofs. -/
theorem least_endpoint_and_clock (w : List ℕ)
    (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1)
    (hm : (heavy w).card<375) :
    ∃ s : Fin (heavy w).card,
      (∀ i,endpoint w s≤endpoint w i) ∧
      endpoint w s≤374*10^101 ∧ actualClock w s≤345 := by
  classical
  have h12 := HeavyExponentDefect.twelve_le_heavy w ha hd hi hne
  have hcard : 0<(heavy w).card := by rw [card_heavy];omega
  let : NeZero (heavy w).card := ⟨Nat.ne_of_gt hcard⟩
  have hmR : ((heavy w).card:ℝ)≤374 := by exact_mod_cast (show (heavy w).card≤374 by omega)
  have hk : 0<w.length := by
    have hc := Nat.pos_of_ne_zero (NeZero.ne (heavy w).card)
    have hh := List.countP_le_length (p:=fun a:ℕ=>decide (2≤a)) (l:=w)
    rw [card_heavy] at hc
    omega
  have hsmall : w.length<2^334 := by
    by_contra! hlarge
    have hv := ValleyAnalytic.valley_count_ge_375 w ha hd hi hne hlarge
    have hc := HeavyExponentDefect.valleyCount_le_heavy w ha
    rw [←card_heavy] at hc
    omega
  let L : ℝ := (w.sum:ℝ)*Real.log 2-w.length*Real.log 3
  have hpos : 0≤L := by
    dsimp only [L]
    rw [defect_eq_sum_cost w ha hd hi]
    exact sum_nonneg fun i _ => actualCost_nonneg w hd i
  have hbr := hsmall.trans_le (show 2^334≤Logs23.qBr' by norm_num [Logs23.qBr'])
  have hlo := Logs23.bridge_value_thm.trans
    (Logs23.bridge_gap_thm w.length (w.sum:ℤ) hk hbr)
  simp only [Int.cast_natCast] at hlo
  change (1:ℝ)/10^101≤|L| at hlo
  rw [abs_of_nonneg hpos] at hlo
  obtain ⟨s,_,hsmin⟩ :=
    Finset.exists_min_image Finset.univ (endpoint w) Finset.univ_nonempty
  have hs : ∀ i,endpoint w s≤endpoint w i := fun i=>hsmin i (by simp)
  have hn : (0:ℝ)<endpoint w s := by
    exact_mod_cast BinaryAlphabet.phaseHeight_pos w hd _
  have hresources := FinitePeriodBootstrap.resources_endpoints w ha hd hi
    (BinaryAlphabet.phaseHeight_pos w hd _) hs (Nat.le_refl (heavy w).card)
  have hmass := hresources.initial
  simp only [FinitePeriodBootstrap.initialCap,Rat.cast_div,Rat.cast_natCast] at hmass
  change L≤(heavy w).card/(endpoint w s:ℝ) at hmass
  have hmul := ((le_div_iff₀ hn).mp hmass).trans hmR
  have hscale : (1/10^101:ℝ)*(endpoint w s:ℝ)≤374 :=
    (mul_le_mul_of_nonneg_right hlo hn.le).trans hmul
  have hnupR : (endpoint w s:ℝ)≤374*10^101 := by nlinarith
  have hnup : endpoint w s≤374*10^101 := by exact_mod_cast hnupR
  refine ⟨s,hs,hnup,?_⟩
  have hnat : endpoint w s+1≤(2:ℕ)^345 := by
    calc
      endpoint w s+1≤374*10^101+1 := Nat.add_le_add_right hnup 1
      _≤(2:ℕ)^345 := by norm_num
  unfold actualClock
  rw [Real.logb]
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
  have he : (endpoint w s:ℝ)+1≤(2:ℝ)^345 := by exact_mod_cast hnat
  have hl := Real.log_le_log (by positivity : (0:ℝ)<(endpoint w s:ℝ)+1) he
  rw [Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl ⊢
  exact hl

/-- Exact rational endpoint of the elementary clock-growth estimate. -/
theorem clock_sum_178_lt : (345:ℚ)*geom 178<(2:ℚ)^136 := by
  norm_num [geom,sum_range_succ]

/-- In the valid count branch of the 179 argument, the required period
cap follows from the derived least-clock cap. There is no circular root bound. -/
theorem initial_resources_179 (w : List ℕ)
    (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1)
    (hm : (heavy w).card≤178) :
    w.length<2^136 ∧
      ∃ s : Fin (heavy w).card,
        (∀ i,endpoint w s≤endpoint w i) ∧ actualClock w s≤345 := by
  have h12 := HeavyExponentDefect.twelve_le_heavy w ha hd hi hne
  have hcard : 0<(heavy w).card := by rw [card_heavy];omega
  let : NeZero (heavy w).card := ⟨Nat.ne_of_gt hcard⟩
  obtain ⟨s,hs,_,hclock⟩ := least_endpoint_and_clock w ha hd hi hne (by omega)
  -- Elementary clock iteration as in NinetyThreeMinima, directly from
  -- the canonical actualClock_step; no three-rise computation is imported.
  have hiter (j : ℕ) : actualClock w (s+(j:Fin (heavy w).card))≤
      (1585/1000:ℝ)^j*actualClock w s := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h0 := actualClock_step w ha hd hi (s+(j:Fin (heavy w).card))
      have hstep : actualClock w (s+((j+1:ℕ):Fin (heavy w).card))≤
          delta*actualClock w (s+(j:Fin (heavy w).card)) := by
        simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using h0
      calc
        _≤delta*actualClock w (s+(j:Fin (heavy w).card)) := hstep
        _≤(1585/1000:ℝ)*actualClock w (s+(j:Fin (heavy w).card)) :=
          mul_le_mul_of_nonneg_right delta_crude.2 (actualClock_pos w hd _).le
        _≤(1585/1000:ℝ)*((1585/1000:ℝ)^j*actualClock w s) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _=(1585/1000:ℝ)^(j+1)*actualClock w s := by rw [pow_succ];ring
  have hperiod := actual_period_le_clock w ha hd hi (Finset.card_pos.mp hcard)
  have hsplit := cyclic_sum_split (actualClock w) s (H:=0) (Nat.zero_le _)
  simp only [sum_range_zero,Nat.cast_zero,add_zero,zero_add,Nat.sub_zero] at hsplit
  rw [hsplit] at hperiod
  have hperiodCap : (w.length:ℝ)≤345*(geom (heavy w).card:ℝ) := by
    calc
      _≤∑ j∈range (heavy w).card,actualClock w (s+(j:Fin (heavy w).card)) := hperiod
      _≤∑ j∈range (heavy w).card,(1585/1000:ℝ)^j*345 :=
        sum_le_sum fun j _ => (hiter j).trans (mul_le_mul_of_nonneg_left hclock (by positivity))
      _=345*(geom (heavy w).card:ℝ) := by rw [←sum_mul,geom_real];ring
  have hgeomQ : geom (heavy w).card≤geom 178 := by
    unfold geom
    exact sum_le_sum_of_subset_of_nonneg (range_mono hm) (fun j _ _=>by positivity)
  have hgeom : (geom (heavy w).card:ℝ)≤(geom 178:ℝ) := by exact_mod_cast hgeomQ
  have hcap : (345:ℝ)*(geom 178:ℝ)<(2:ℝ)^136 := by exact_mod_cast clock_sum_178_lt
  have hkR : (w.length:ℝ)<(2:ℝ)^136 :=
    (hperiodCap.trans (mul_le_mul_of_nonneg_left hgeom (by norm_num))).trans_lt hcap
  exact ⟨by exact_mod_cast hkR,s,hs,hclock⟩

#print axioms least_endpoint_and_clock
#print axioms clock_sum_178_lt
#print axioms initial_resources_179

end CollatzConjecture.CycleBootstrapWithoutRhin
