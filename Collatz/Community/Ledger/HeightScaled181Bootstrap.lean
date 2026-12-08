import Collatz.Community.Ledger.HeightScaledCycleGrowth
import Collatz.Community.Ledger.Minima181PeriodBootstrap

/-! F71-free actual-cycle consequence of the height-scaled growth estimate.
The existing normalization,32-state determinant certificate, pair telescope,
raised-floor endpoint transport and least-clock bootstrap retain their full
original credits. No table, supplied Growth, incoming or prime assumption.
This sharpens the initial period cutoff only; it does not prove181 minima
or replace the still-open fine1.40117 profile inputs. GPT-6.1-Sol. -/
namespace CollatzConjecture.HeightScaled181Bootstrap
open Finset HeavyCyclic HercherFloor HercherThreeRise ActualTrueTrough
open ActualLastLowTrough
open Fin.CommRing
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
noncomputable section

variable (w : List ℕ) [NeZero (heavy w).card]
variable (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
include ha hd hi

/-- Actual every-index transport; low visits and terminal interiors are included. -/
theorem transport_of_troughs (hne : cycleRoot w≠1) (hc : (heavy w).card≤180)
    (s : Fin (heavy w).card) (a : ℕ → ℕ) (ht : TroughIndices w s a) (i d : ℕ) :
    height w s (i+d)≤(13/10:ℝ)*(73/50:ℝ)^d*max (height w s i) 24000 := by
  apply RaisedFloorScalar.every_interval (height w s) a
    (73/50) (317/200) (59581/50000) (13/10) 22000 24000
    ht.1 ht.2.1 (fun n=>(actualClock_pos w hd _).le)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (ActualCap169Envelope.between_bound w ha hd hi hne s a ht)
    (ActualCap169Envelope.interior_nonincrease w ha hd hi hne s a ht)
  intro b r hbr hh
  exact HeightScaledCycleGrowth.high_segment_181 w ha hd hi hc s a ht b r hbr hh

/-- The least actual endpoint internally supplies the chronological troughs. -/
theorem transport (hne : cycleRoot w≠1) (hc : (heavy w).card≤180)
    (s : Fin (heavy w).card) (hs : ∀ k,endpoint w s≤endpoint w k) (i d : ℕ) :
    height w s (i+d)≤(13/10:ℝ)*(73/50:ℝ)^d*max (height w s i) 24000 := by
  obtain ⟨a,ht⟩ := least_has_troughIndices w ha hd hi hne s hs
  exact transport_of_troughs w ha hd hi hne hc s a ht i d

def envelopeSum (M : ℕ) : ℚ := 31200*∑ j∈range M,(73/50:ℚ)^j

omit ha hd hi in
theorem envelopeSum_180_lt : envelopeSum 180<(2:ℚ)^115 := by
  norm_num [envelopeSum,sum_range_succ]

/-- Sum the actual growth envelope, without any externally supplied height profile. -/
theorem period_le_envelope (hne : cycleRoot w≠1) (hc : (heavy w).card≤180)
    (s : Fin (heavy w).card) (hs : ∀ k,endpoint w s≤endpoint w k)
    (hclock : actualClock w s≤345) : (w.length:ℝ)≤(envelopeSum 180:ℝ) := by
  have hroot : height w s 0≤(24000:ℝ) := by
    have h := hclock.trans (by norm_num : (345:ℝ)≤24000)
    simpa only [height,phase,Nat.cast_zero,add_zero] using h
  have hprofile : ∀ j,height w s j≤(31200:ℝ)*(73/50:ℝ)^j := by
    intro j
    have h := transport w ha hd hi hne hc s hs 0 j
    simp only [Nat.zero_add,max_eq_right hroot] at h
    nlinarith only [h]
  have hperiod := ActualCap169Envelope.period_le_profile w ha hd hi s
    (fun j=>(31200:ℝ)*(73/50:ℝ)^j) (fun j _=>hprofile j)
  have hsum : (∑ j∈range (heavy w).card,(31200:ℝ)*(73/50:ℝ)^j)≤
      ∑ j∈range 180,(31200:ℝ)*(73/50:ℝ)^j := by
    exact sum_le_sum_of_subset_of_nonneg (range_mono hc) (fun j _ _=>by positivity)
  have heq : (∑ j∈range 180,(31200:ℝ)*(73/50:ℝ)^j)=(envelopeSum 180:ℝ) := by
    simp [envelopeSum,mul_sum]
  exact hperiod.trans (hsum.trans_eq heq)

/-- The elementary clock iteration already used by the original bootstrap. -/
theorem clock_le_elementary (s : Fin (heavy w).card) (j : ℕ) :
    height w s j≤(317/200:ℝ)^j*actualClock w s := by
  change actualClock w (s+(j:Fin (heavy w).card))≤_
  induction j with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,add_zero,one_mul]
    exact le_rfl
  | succ j ih =>
    have h0 := actualClock_step w ha hd hi (s+(j:Fin (heavy w).card))
    have hstep : actualClock w (s+((j+1:ℕ):Fin (heavy w).card))≤
        delta*actualClock w (s+(j:Fin (heavy w).card)) := by
      simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using h0
    have hdelta : delta≤(317/200:ℝ) := delta_crude.2.trans (by norm_num)
    calc
      _≤delta*actualClock w (s+(j:Fin (heavy w).card)) := hstep
      _≤(317/200:ℝ)*actualClock w (s+(j:Fin (heavy w).card)) :=
        mul_le_mul_of_nonneg_right hdelta (actualClock_pos w hd _).le
      _≤(317/200:ℝ)*((317/200:ℝ)^j*actualClock w s) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      _=(317/200:ℝ)^(j+1)*actualClock w s := by rw [pow_succ];ring

def shiftedEnvelope (j : ℕ) : ℚ :=
  if j<9 then 345*(317/200:ℚ)^j else 31200*(73/50:ℚ)^(j-9)
def shiftedEnvelopeSum (M : ℕ) : ℚ := ∑ j∈range M,shiftedEnvelope j

omit ha hd hi in
theorem shiftedEnvelopeSum_180_lt : shiftedEnvelopeSum 180<(2:ℚ)^110 := by
  norm_num [shiftedEnvelopeSum,shiftedEnvelope,sum_range_succ]

/-- Start the improved envelope at index9: the elementary clock estimate
still lies below the restart floor there, saving nine growth factors. -/
theorem period_le_shifted_envelope (hne : cycleRoot w≠1) (hc : (heavy w).card≤180)
    (s : Fin (heavy w).card) (hs : ∀ k,endpoint w s≤endpoint w k)
    (hclock : actualClock w s≤345) : (w.length:ℝ)≤(shiftedEnvelopeSum 180:ℝ) := by
  have hiter (j : ℕ) : height w s j≤(317/200:ℝ)^j*345 :=
    (clock_le_elementary w ha hd hi s j).trans
      (mul_le_mul_of_nonneg_left hclock (by positivity))
  have hseed : height w s 9≤(24000:ℝ) :=
    (hiter 9).trans (by norm_num)
  have hprofile (j : ℕ) : height w s j≤(shiftedEnvelope j:ℝ) := by
    by_cases hj : j<9
    · have heq : (shiftedEnvelope j:ℝ)=(345:ℝ)*(317/200:ℝ)^j := by
        simp [shiftedEnvelope,hj]
      rw [heq]
      nlinarith only [hiter j]
    · have hj9 : 9≤j := by omega
      have h := transport w ha hd hi hne hc s hs 9 (j-9)
      simp only [Nat.add_sub_of_le hj9,max_eq_right hseed] at h
      have heq : (shiftedEnvelope j:ℝ)=(31200:ℝ)*(73/50:ℝ)^(j-9) := by
        simp [shiftedEnvelope,hj]
      rw [heq]
      nlinarith only [h]
  have hperiod := ActualCap169Envelope.period_le_profile w ha hd hi s
    (fun j=>(shiftedEnvelope j:ℝ)) (fun j _=>hprofile j)
  have hsum : (∑ j∈range (heavy w).card,(shiftedEnvelope j:ℝ))≤
      ∑ j∈range 180,(shiftedEnvelope j:ℝ) := by
    apply sum_le_sum_of_subset_of_nonneg (range_mono hc)
    intro j _ _
    unfold shiftedEnvelope
    split_ifs <;> positivity
  have heq : (∑ j∈range 180,(shiftedEnvelope j:ℝ))=(shiftedEnvelopeSum 180:ℝ) := by
    simp [shiftedEnvelopeSum]
  exact hperiod.trans (hsum.trans_eq heq)

omit [NeZero (heavy w).card] in
/-- Sharper initial resource for every181 candidate, with F71 deliberately absent. -/
theorem initial_resources_181 (hne : cycleRoot w≠1) (hc : (heavy w).card≤180) :
    w.length<2^110 ∧ ∃ s : Fin (heavy w).card,
      (∀ k,endpoint w s≤endpoint w k) ∧ actualClock w s≤345 := by
  have h12 := HeavyExponentDefect.twelve_le_heavy w ha hd hi hne
  have hcard : 0<(heavy w).card := by rw [card_heavy];omega
  let : NeZero (heavy w).card := ⟨Nat.ne_of_gt hcard⟩
  obtain ⟨s,hs,_,hclock⟩ := CycleBootstrapWithoutRhin.least_endpoint_and_clock
    w ha hd hi hne (by omega)
  have hk := period_le_shifted_envelope w ha hd hi hne hc s hs hclock
  have hq : (shiftedEnvelopeSum 180:ℝ)<(2:ℝ)^110 := by exact_mod_cast shiftedEnvelopeSum_180_lt
  have hn : w.length<2^110 := by exact_mod_cast hk.trans_lt hq
  exact ⟨hn,s,hs,hclock⟩

#print axioms transport_of_troughs
#print axioms transport
#print axioms envelopeSum_180_lt
#print axioms period_le_envelope
#print axioms clock_le_elementary
#print axioms shiftedEnvelopeSum_180_lt
#print axioms period_le_shifted_envelope
#print axioms initial_resources_181
end
end CollatzConjecture.HeightScaled181Bootstrap
