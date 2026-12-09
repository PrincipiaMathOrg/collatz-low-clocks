import Collatz.Community.Ledger.ActualSingleContraction
import Collatz.Community.Ledger.ActualChronologicalCertificate

/-! Actual states and rise rewards for the exact frozen171-bin partition.
Reuses existing cofactor identities and parameter bounds unchanged. The
state and cofactor/rise estimates are derived from actual cycle data, not
supplied as physical hypotheses. No F71, Growth, table, prime or numerical
profile hypothesis is used. This does not establish the remaining matrices,
strong1.40117 growth or full literal Y/F/E/R profiles.
Partition source outer-growth.json SHA256:
602318c7757da452045e96646d5eb1bc7bed995e938b37854f9d26c8df2d92d9.
Original actual-cycle/cofactor/state-bin and171 partition authors retain
their mathematics and credit. GPT-6.1-Sol. -/
namespace CollatzConjecture.Minima181ActualStates
open Finset HeavyCyclic HercherFloor HercherThreeRise ActualTrueTrough
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
noncomputable section

def cuts : Array ℕ := #[0,16,32,48,64,80,84,88,92,96,100,104,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,136,140,144,146,148,150,152,154,156,158,160,162,164,166,168,170,172,174,176,178,180,182,184,186,188,190,192,194,196,198,200,202,204,206,208,216,224,232,240,248,256,264,272,280,288,296,304,320,336,352,368,384,400,416,432,448,464,480,496,512,528,544,560,576,592,600,608,616,624,632,640,648,656,664,672,680,688,696,704,712,720,728,736,738,740,742,744,746,748,750,752,754,756,758,760,762,764,766,768,776,784,792,800,808,810,812,814,816,818,820,822,824,826,828,830,832,835,838,841,844,847,850,853,856,868,880,928,992,1056,1136,1216,1312,1408,1504,1600]
def numerator (i : Fin 171) : ℕ := cuts[i.val]?.getD 0
def lower (i : Fin 171) : ℝ := (numerator i:ℝ)/1600
def upper (i : Fin 171) : ℝ := ((cuts[i.val+1]?.getD 0:ℕ):ℝ)/1600

theorem checked : ∀ i : Fin 171,
    numerator i≤cuts[i.val+1]?.getD 0 ∧ cuts[i.val+1]?.getD 0≤1600 := by decide +kernel

theorem bin_bounds (i : Fin 171) : 0≤lower i ∧ lower i≤upper i ∧ upper i≤1 := by
  have hh := checked i
  unfold lower upper
  refine ⟨by positivity,?_,?_⟩
  · exact div_le_div_of_nonneg_right (by exact_mod_cast hh.1) (by norm_num)
  · exact (div_le_one (by norm_num)).2 (by exact_mod_cast hh.2)

theorem first : lower ⟨0,by decide⟩=0 := by norm_num [lower,numerator,cuts]
theorem last : upper ⟨170,by decide⟩=1 := by norm_num [upper,cuts]

theorem neighbor {i : Fin 171} (h : i.val+1<171) :
    upper i=lower ⟨i.val+1,h⟩ := rfl

/-- The closed bins cover both endpoints and all boundary points. -/
theorem exists_bin (x : ℝ) (hx : 0≤x ∧ x≤1) :
    ∃ i : Fin 171,lower i≤x ∧ x≤upper i := by
  classical
  let lows : Finset (Fin 171) := univ.filter (fun i=>lower i≤x)
  have hzero : (⟨0,by decide⟩:Fin 171)∈lows :=
    mem_filter.mpr ⟨mem_univ _,by rw [first];exact hx.1⟩
  have hne : lows.Nonempty := ⟨_,hzero⟩
  let i := lows.max' hne
  have hi := max'_mem lows hne
  refine ⟨i,(mem_filter.mp hi).2,?_⟩
  by_cases hend : i.val=170
  · have he : i=(⟨170,by decide⟩:Fin 171) := Fin.ext hend
    rw [he,last];exact hx.2
  · have hn : i.val+1<171 := by have hh:=i.isLt;omega
    by_contra hupper
    have hnmem : (⟨i.val+1,hn⟩:Fin 171)∈lows :=
      mem_filter.mpr ⟨mem_univ _,by rw [←neighbor hn];exact (lt_of_not_ge hupper).le⟩
    have hmax := le_max' lows _ hnmem
    have hval : i.val + 1 ≤ i.val := hmax
    omega

def choose (x : ℝ) (hx : 0≤x ∧ x≤1) : Fin 171 := Classical.choose (exists_bin x hx)
theorem choose_spec (x : ℝ) (hx : 0≤x ∧ x≤1) :
    lower (choose x hx)≤x ∧ x≤upper (choose x hx) := Classical.choose_spec (exists_bin x hx)

def fixedAlpha : ChronologicalCertificate.FixedPoint.Alpha (Fin 171) where
  num := numerator
  den := fun _=>1600
  den_pos := fun _=>by decide
  num_le := fun i=>(checked i).1.trans (checked i).2

theorem fixedAlpha_real (i : Fin 171) : fixedAlpha.real i=lower i := rfl

variable (w : List ℕ) [NeZero (heavy w).card]
variable (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)

def actualAlpha (i : Fin (heavy w).card) : ℝ :=
  Real.logb 2 (cofactor w i:ℝ)/actualClock w i

include ha hd hi
theorem actualAlpha_bounds (i : Fin (heavy w).card) : 0≤actualAlpha w i ∧ actualAlpha w i≤1 := by
  have h := SingleContraction.actual_parameter_bounds w ha hd hi i
  exact ⟨h.1,h.2.1⟩

def state (i : Fin (heavy w).card) : Fin 171 := choose (actualAlpha w i) (actualAlpha_bounds w ha hd hi i)

/-- The state is attached to the actual minimum, so shared endpoints
use exactly the same state, independent of a chosen marked origin. -/
theorem state_spec (i : Fin (heavy w).card) :
    lower (state w ha hd hi i)≤actualAlpha w i ∧
      actualAlpha w i≤upper (state w ha hd hi i) := choose_spec _ _

theorem cofactor_lower (i : Fin (heavy w).card) :
    lower (state w ha hd hi i)*actualClock w i≤Real.logb 2 (cofactor w i:ℝ) := by
  have hp := actualClock_pos w hd i
  exact (le_div_iff₀ hp).mp (state_spec w ha hd hi i).1

theorem rise_reward (i : Fin (heavy w).card) :
    (episodeLength w i:ℝ)≤(1-lower (state w ha hd hi i))*actualClock w i := by
  have hid := rise_cofactor_identity w ha hd hi i 0
  change (episodeLength w (i+0):ℝ)+Real.logb 2 (cofactor w (i+0):ℝ)=actualClock w (i+0) at hid
  simp only [add_zero] at hid
  have hco := cofactor_lower w ha hd hi i
  nlinarith only [hid,hco]

def phaseState (s : Fin (heavy w).card) (j : ℕ) : Fin 171 := state w ha hd hi (phase w s j)

/-- Directly fills the cofactor hypothesis of the existing181 profile
and suffix consumers for the concrete171-state labelling. -/
theorem chronology_cofactor_lower (s : Fin (heavy w).card) (j : ℕ) :
    fixedAlpha.real (phaseState w ha hd hi s j)*height w s j≤
      Real.logb 2 (cofactor w (phase w s j):ℝ) := cofactor_lower w ha hd hi _

theorem chronology_rise_reward (s : Fin (heavy w).card) (j : ℕ) :
    (ActualTrueTrough.rise w s j:ℝ)≤
      (1-fixedAlpha.real (phaseState w ha hd hi s j))*height w s j := rise_reward w ha hd hi _

/-- No spurious upper cofactor fraction or negative reward can occur. -/
theorem actual_reward_nonneg (s : Fin (heavy w).card) (j : ℕ) :
    0≤1-fixedAlpha.real (phaseState w ha hd hi s j) := by
  have hh := bin_bounds (phaseState w ha hd hi s j)
  rw [fixedAlpha_real]
  linarith only [hh.2.1,hh.2.2]

#print axioms checked
#print axioms exists_bin
#print axioms state_spec
#print axioms cofactor_lower
#print axioms rise_reward
#print axioms chronology_cofactor_lower
#print axioms chronology_rise_reward
#print axioms actual_reward_nonneg
end
end CollatzConjecture.Minima181ActualStates
