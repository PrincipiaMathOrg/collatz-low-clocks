import Collatz.Community.Ledger.MarshallTwoRiseCheck
import Collatz.Community.Ledger.TwoRiseCertificateCore
import Collatz.Community.Ledger.Native113RiseCheck
import Collatz.Community.Ledger.CompleteRunNormalization

/-! Native113 integration bundle, GPT-6.1-Sol.
Original C4/row/physical/profile/marked/lattice authors retain all credit.
Only imports and outer section/module boundaries are reorganized; each
original declaration/proof body is retained unchanged and separately hashed.
This changes no mathematical hypothesis, definition, finite data or checker.
Final canonical server checks, not this source generation, establish validity.
-/

set_option Elab.async false

-- BEGIN unchanged declaration bodies: Collatz.Community.Ledger.MarshallTwoRiseActual
section
/-
LOCAL CHANGE NOTICE (Apache-2.0, section 4(b))
C6 published MarshallTwoRiseActual adapter, original SHA256
af75aedfbbf2129ffab43bd8055e9d5034410d385aa8c8074d7b61c4aa66affb, for the Alick/Marshall checker
pinned at commit 4c5dfafd793e408578ef41d1608aee876587e40d.
Local changes: one checker import redirect and this notice; original diagnostic commands are retained.
All mathematical declarations and proof bodies are unchanged.
Retained license, notices and provenance: marshall/upstream-LICENSE,
marshall/upstream-NOTICE and marshall/UPSTREAM-PROVENANCE.json.
-/


/-!
Exact algebraic compatibility with the published Alick/Marshall checker.
Source: LeeMarshall1113/collatz-m-cycles, pinned4c5dfafd793e408578ef41d1608aee876587e40d,
Collatz/TwoRiseCheck.lean (Apache-2.0; original source/license retained).
The checker/proofs/numerical tables are entirely those authors' work.
This file only translates their AllPairs theorem to the existing actual
Run API. It does NOT assert any un-replayed numerical AllPairs theorem.
No mathematical novelty or extra numerical row closure is claimed.
-/
namespace CollatzConjecture.MarshallTwoRiseActual
open Finset HeavyCyclic HercherThreeRise ActualTrueTrough ThreeRiseArithmetic
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

theorem cofactor_step {a e y b t v : ℕ}
    (hyt : 3^a*t=2^e*y+1) (hyv : y+1=2^b*v) :
    3^a*t+2^e=2^(e+b)*v+1 := by
  calc
    3^a*t+2^e=2^e*(y+1)+1 := by nlinarith
    _=2^e*(2^b*v)+1 := by rw [hyv]
    _=2^(e+b)*v+1 := by rw [pow_add];ring

theorem source_of_height
    (w : List ℕ) [NeZero (heavy w).card]
    (s : Fin (heavy w).card) (j N : ℕ) (hh : height w s j≤(N:ℝ)) :
    endpoint w (phase w s j)+1≤2^N := by
  have hp : 0<((endpoint w (phase w s j):ℝ)+1) := by positivity
  have hlog : Real.logb 2 ((endpoint w (phase w s j):ℝ)+1)≤
      Real.logb 2 ((2:ℝ)^N) := by
    change Real.logb 2 ((endpoint w (phase w s j):ℝ)+1)≤(N:ℝ) at hh
    rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one]
    exact hh
  have he:=(Real.logb_le_logb (by norm_num : (1:ℝ)<2) hp (by positivity)).mp hlog
  exact_mod_cast he

theorem universal_of_allPairs {N B a b e f x y z : ℕ}
    (h : Collatz.TwoRise.AllPairs N B)
    (r₁ : Run a e x y) (r₂ : Run b f y z)
    (hx : x+1≤2^N) : a+b≤B := by
  obtain ⟨t,_,hto,hxt,hyt⟩:=run_quotient r₁
  obtain ⟨v,_,_,hyv,_⟩:=run_quotient r₂
  have hrel:=cofactor_step hyt hyv
  exact h a r₁.apos (run_source_bound r₁ hx) t e b v hto
    (by simpa only [←hxt] using hx) r₁.epos hrel

theorem actual_of_allPairs {N B : ℕ} (h : Collatz.TwoRise.AllPairs N B)
    (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (s : Fin (heavy w).card) (j : ℕ) (hh : height w s j≤(N:ℝ)) :
    rise w s j+rise w s (j+1)≤B := by
  have hx:=source_of_height w s j N hh
  have r₁:=actual_run w ha hd hi (phase w s j)
  have r₂:=actual_run w ha hd hi (phase w s (j+1))
  rw [←at_succ] at r₁
  exact universal_of_allPairs h r₁ r₂ hx

#print axioms universal_of_allPairs
#print axioms actual_of_allPairs
end
end CollatzConjecture.MarshallTwoRiseActual

end
-- END Collatz.Community.Ledger.MarshallTwoRiseActual

-- BEGIN unchanged declaration bodies: Collatz.Community.Ledger.MarshallThreeRiseActual
section
/-
LOCAL CHANGE NOTICE (Apache-2.0, section 4(b))
C6 published MarshallThreeRiseActual adapter, original SHA256
259830b56ac444578a2c5b569ba592c6a617b93740924572f3feb91d9d77e1a2, for the Alick/Marshall checker
pinned at commit 4c5dfafd793e408578ef41d1608aee876587e40d.
Local changes: one checker import redirect and this notice; original diagnostic commands are retained.
All mathematical declarations and proof bodies are unchanged.
Retained license, notices and provenance: marshall/upstream-LICENSE,
marshall/upstream-NOTICE and marshall/UPSTREAM-PROVENANCE.json.
-/


/-!
Published Alick/Marshall bit-parallel ThreeRise.AllTriples to actual Runs.
All checker theory, discovery and original source credit stays with its
authors (pinned4c5dfafd, Apache-2.0). This is only an algebraic API adapter;
no numerical AllTriples theorem is assumed true or counted closed here.
-/
namespace CollatzConjecture.MarshallThreeRiseActual
open Finset HeavyCyclic HercherThreeRise ActualTrueTrough ThreeRiseArithmetic MarshallTwoRiseActual
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

theorem universal_of_allTriples {N B a b c e f g x y z u : ℕ}
    (h : Collatz.ThreeRise.AllTriples N B)
    (r₁ : Run a e x y) (r₂ : Run b f y z) (r₃ : Run c g z u)
    (hx : x+1≤2^N) : a+b+c≤B := by
  obtain ⟨t,_,hto,hxt,hyt⟩:=run_quotient r₁
  obtain ⟨v,_,_,hyv,hzv⟩:=run_quotient r₂
  obtain ⟨q,_,_,hzq,_⟩:=run_quotient r₃
  exact h a r₁.apos (run_source_bound r₁ hx) t e b v f c q hto
    (by simpa only [←hxt] using hx) r₁.epos r₂.apos r₂.epos r₃.apos
    (cofactor_step hyt hyv) (cofactor_step hzv hzq)

theorem actual_of_allTriples {N B : ℕ} (h : Collatz.ThreeRise.AllTriples N B)
    (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (s : Fin (heavy w).card) (j : ℕ) (hh : height w s j≤(N:ℝ)) :
    (∑ i∈range 3,rise w s (j+i))≤B := by
  have r₁:=actual_run w ha hd hi (phase w s j)
  have r₂:=actual_run w ha hd hi (phase w s (j+1))
  have r₃:=actual_run w ha hd hi (phase w s (j+2))
  rw [←at_succ] at r₁ r₂
  have hb:=universal_of_allTriples h r₁ r₂ r₃ (source_of_height w s j N hh)
  simpa only [rise,sum_range_succ,sum_range_zero,Nat.add_zero,zero_add] using hb

#print axioms universal_of_allTriples
#print axioms actual_of_allTriples
end
end CollatzConjecture.MarshallThreeRiseActual

end
-- END Collatz.Community.Ledger.MarshallThreeRiseActual

-- BEGIN unchanged declaration bodies: Collatz.Community.Ledger.ExactHeightWindow
section

/-!
Uniform exact-theta conversion from natural rise-window bounds to clock
windows. The actual episode/cofactor/peak authors retain their proofs.
No numeric row, Growth or prime estimate is assumed by the scalar lemma.
GPT-6.1-Sol.
-/
namespace CollatzConjecture.ExactHeightWindow
open Finset HeavyCyclic HercherFloor HercherThreeRise ActualTrueTrough CompleteRunNormalization
open Fin.CommRing
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

/-- The minimal heavy valuation gives the additive half-unit error. -/
theorem log_peak_step {P Q B : ℝ} (hQ : 0≤Q) (hB : 0<B)
    (hPB : B≤P+1) (hstep : 4*Q≤3*P+1) :
    Real.logb 2 (Q+1)≤Real.logb 2 (P+1)+theta-2+1/B := by
  let C : ℝ := (3/4)*(P+1)
  let u : ℝ := 1/(2*C)
  have hP : 0<P+1 := hB.trans_le hPB
  have hC : 0<C := by dsimp [C];positivity
  have hu : 0≤u := by dsimp [u];positivity
  have hl2 : (2/3:ℝ)≤Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hcl : (3/2:ℝ)*B≤2*C := by dsimp [C];linarith
  have hden : B≤2*C*Real.log 2 := by
    calc
      B=((3/2:ℝ)*B)*(2/3) := by ring
      _≤(2*C)*Real.log 2 := mul_le_mul hcl hl2 (by norm_num) (by positivity)
  have herr : u/Real.log 2≤1/B := by
    dsimp [u]
    rw [div_div]
    exact one_div_le_one_div_of_le hB hden
  have hlog : Real.log (1+u)≤u := by
    have hh := Real.log_le_sub_one_of_pos (by linarith : 0<1+u)
    linarith
  have hloge : Real.logb 2 (1+u)≤1/B := by
    exact (div_le_div_of_nonneg_right hlog (Real.log_pos (by norm_num)).le).trans herr
  have hmul : C+1/2=C*(1+u) := by
    dsimp [u]
    field_simp
  have h4 : Real.logb 2 (4:ℝ)=2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.logb_pow]
    norm_num
  have hc : Real.logb 2 C=Real.logb 2 (P+1)+theta-2 := by
    dsimp [C]
    rw [Real.logb_mul (by norm_num) (by positivity),
      Real.logb_div (by norm_num) (by norm_num),h4]
    dsimp [theta]
    ring
  have hqC : Q+1≤C+1/2 := by dsimp [C];linarith
  calc
    _≤Real.logb 2 (C+1/2) :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith) hqC
    _=Real.logb 2 C+Real.logb 2 (1+u) := by
      rw [hmul,Real.logb_mul (ne_of_gt hC) (by positivity)]
    _≤_ := by rw [hc];linarith

variable (w : List ℕ) [NeZero (heavy w).card]
variable (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
include ha hd hi

/-- One heavy destination costs at most 1/B in clock error, uniformly
in both its rise and descent lengths. The source floor is explicit. -/
theorem actual_clock_budget (i : Fin (heavy w).card) (B : ℕ) (hB : 0<B)
    (hf : B≤endpoint w i) :
    actualClock w (i+1)≤actualClock w i+(theta-1)*(episodeLength w i:ℝ)-1+1/(B:ℝ) := by
  have hp := SingleContraction.actual_peak_identity w ha hd hi i
  have hdsc := SingleContraction.descent_positive w ha hd hi i
  have hpw : (4:ℕ)≤2^(SingleContraction.descent w i+1) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℕ)≤2) (show 2≤SingleContraction.descent w i+1 by omega)
  have hqt : (4:ℕ)*endpoint w (i+1)≤3*SingleContraction.actualPeak w i+1 := by
    nlinarith [Nat.mul_le_mul_right (endpoint w (i+1)) hpw]
  have hpeak := SingleContraction.source_le_peak w ha hd hi i
  have hBR : (0:ℝ)<B := by exact_mod_cast hB
  have hPB : (B:ℝ)≤(SingleContraction.actualPeak w i:ℝ)+1 := by
    have hh : B≤SingleContraction.actualPeak w i := hf.trans hpeak
    have hhR : (B:ℝ)≤SingleContraction.actualPeak w i := by exact_mod_cast hh
    linarith
  have hstepR : (4:ℝ)*(endpoint w (i+1):ℝ)≤3*(SingleContraction.actualPeak w i:ℝ)+1 := by
    exact_mod_cast hqt
  have h := log_peak_step (by positivity : (0:ℝ)≤endpoint w (i+1)) hBR hPB hstepR
  change actualClock w (i+1)≤SingleContraction.peakHeight w i+theta-2+1/(B:ℝ) at h
  rw [SingleContraction.peak_height_identity w ha hd hi i] at h
  change actualClock w (i+1)≤actualClock w i+
    (theta-1)*((episodeLength w i:ℝ)-1)+theta-2+1/(B:ℝ) at h
  nlinarith only [h]

omit w ha hd hi in
theorem sum_budget (H : ℕ → ℝ) (A : ℕ → ℕ) (B : ℝ)
    (hs : ∀ n,H (n+1)≤H n+(theta-1)*(A n:ℝ)-1+1/B) (r : ℕ) :
    H r≤H 0+(theta-1)*(∑ n∈range r,(A n:ℝ))-(r:ℝ)+(r:ℝ)/B := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ,Nat.cast_add,Nat.cast_one,add_div]
    nlinarith only [ih,hs r]

/-- General exact-height window conversion. It works for ANY length and
ANY actual natural rise-sum bound; no fixed finite row is baked in. -/
theorem actual_window_of_rise_sum (s : Fin (heavy w).card) (r T B E : ℕ)
    (hB : 0<B) (hf : ∀ i : Fin (heavy w).card,B≤endpoint w i)
    (hrise : ∑ j∈range r,episodeLength w (s+(j:Fin (heavy w).card))≤T)
    (hE : r≤E) :
    actualClock w (s+(r:Fin (heavy w).card))≤actualClock w s+
      (theta-1)*(T:ℝ)-(r:ℝ)+(E:ℝ)/(B:ℝ) := by
  let H : ℕ → ℝ := fun j => actualClock w (s+(j:Fin (heavy w).card))
  let A : ℕ → ℕ := fun j => episodeLength w (s+(j:Fin (heavy w).card))
  have hstep : ∀ j,H (j+1)≤H j+(theta-1)*(A j:ℝ)-1+1/(B:ℝ) := by
    intro j
    have h := actual_clock_budget w ha hd hi (s+(j:Fin (heavy w).card)) B hB (hf _)
    simpa only [H,A,Nat.cast_add,Nat.cast_one,add_assoc] using h
  have h := sum_budget H A (B:ℝ) hstep r
  have hsum : (∑ j∈range r,(A j:ℝ))≤(T:ℝ) := by exact_mod_cast hrise
  have ht : 0≤theta-1 := by linarith [CompleteRunNormalization.theta_bounds.1]
  have hm := mul_le_mul_of_nonneg_left hsum ht
  have he : (r:ℝ)/(B:ℝ)≤(E:ℝ)/(B:ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hE) (Nat.cast_nonneg B)
  dsimp only [H] at h
  simp only [Nat.cast_zero,add_zero] at h
  linarith

omit [NeZero (heavy w).card] in
/-- Verified convergence supplies a floor on EVERY phase of a nontrivial
cycle, not merely on the minimum or on the start of one window. -/
theorem phase_floor_of_verified
    (verified : ∀ n : ℕ,0<n → n<2^71 → ReachesOne n)
    (hne : cycleRoot w≠1) (i : Fin (heavy w).card) :
    2^71≤endpoint w i := by
  by_contra! h
  have hp : 0<endpoint w i := BinaryAlphabet.phaseHeight_pos w hd _
  exact endpoint_not_reachesOne w ha hd hi hne i (verified _ hp h)

/-- Exact height-window API needed by the158 finite consumer inputs.
The natural rise bound remains an explicit mathematical obligation. -/
theorem window_of_rise_sum_F71
    (verified : ∀ n : ℕ,0<n → n<2^71 → ReachesOne n)
    (hne : cycleRoot w≠1) (s : Fin (heavy w).card) (r T E : ℕ)
    (hrise : ∑ j∈range r,episodeLength w (s+(j:Fin (heavy w).card))≤T)
    (hE : r≤E) :
    actualClock w (s+(r:Fin (heavy w).card))≤actualClock w s+
      (theta-1)*(T:ℝ)-(r:ℝ)+(E:ℝ)/(2:ℝ)^71 := by
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    actual_window_of_rise_sum w ha hd hi s r T (2^71) E (by positivity)
      (phase_floor_of_verified w ha hd hi verified hne) hrise hE

omit w ha hd hi in
def consumerError : ℕ → ℕ
  | 2 => 3
  | 3 => 4
  | 4 => 7
  | 5 => 10
  | 6 => 14
  | 7 => 19
  | r => r

omit w ha hd hi in
theorem consumerError_valid (r : ℕ) : r≤consumerError r := by
  unfold consumerError
  split <;> omega

theorem required_window_from_natural_bound
    (verified : ∀ n : ℕ,0<n → n<2^71 → ReachesOne n)
    (hne : cycleRoot w≠1) (s : Fin (heavy w).card) (r T : ℕ)
    (hrise : ∑ j∈range r,episodeLength w (s+(j:Fin (heavy w).card))≤T) :
    actualClock w (s+(r:Fin (heavy w).card))≤actualClock w s+
      (theta-1)*(T:ℝ)-(r:ℝ)+(consumerError r:ℝ)/(2:ℝ)^71 :=
  window_of_rise_sum_F71 w ha hd hi verified hne s r T (consumerError r) hrise (consumerError_valid r)

#print axioms log_peak_step
#print axioms actual_clock_budget
#print axioms actual_window_of_rise_sum
#print axioms required_window_from_natural_bound
end
end CollatzConjecture.ExactHeightWindow

end
-- END Collatz.Community.Ledger.ExactHeightWindow
