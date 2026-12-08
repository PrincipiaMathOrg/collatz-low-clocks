import Collatz.Community.Ledger.ChronologicalCertificateSoundness
import Collatz.Community.Ledger.FixedPointChronologyCertificate
import Collatz.Community.Ledger.Minima181CarriedRestart
import Collatz.Community.Ledger.Minima181ClusterSuffixBounds

/-! Actual specialization of the all-horizon profile certificate.
Reuses C7's complete public chronological proof packet, source SHA256
7d7e4b1a69b5287b72f3d3e7f982ea00b858ec50a44197ee68fb6a0b27c221f2.
The raw bound is exported explicitly, and the existing actual clock/carry/rise
results are assembled into the original 181-24 target. All finite scalar and
physical/window/growth inputs remain explicit. Original chronology, actual
run, reset, reward and suffix authors retain credit. GPT-6.1-Sol. -/
namespace CollatzConjecture.ChronologicalCertificate
open Finset HeavyCyclic HercherFloor HercherThreeRise ActualTrueTrough
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
variable (w : List ℕ) [NeZero (heavy w).card]

/-- Local physical/window facts, not the Y/F/E/R conclusions to be proved. -/
structure Physical {ι τ : Type*} (s : Fin (heavy w).card) (M : ℕ)
    (d : Data ι τ) (rows : List Window) : Prop where
  positive : ∀ a∈w,0<a
  denominator : 0 < cycleDenominator w
  integral : (cycleRoot w).den=1
  nontrivial : cycleRoot w≠1
  root : height w s 0 ≤ d.root
  delta_le : delta ≤ d.D
  C_ge : 1 ≤ d.C
  mu_ge : 1 ≤ d.mu
  HP_nonneg : 0 ≤ d.HP
  H_nonneg : ∀ t,0 ≤ d.H t
  W_nonneg : ∀ t i k,0 ≤ d.W t i k
  matrix : ∀ t b j,edge w s b j → j ≤ M →
    d.H t ≤ height w s b → d.H t ≤ height w s j →
    height w s j ≤ d.W t (d.state b) (d.state j)*height w s b
  window : ∀ q∈rows,∀ j,q.length ≤ j → j ≤ M →
    height w s (j-q.length) ≤ (q.ceiling:ℝ) →
    height w s j ≤ height w s (j-q.length)+q.gain d.D
  growth : Minima181.CompletePathGrowth w s d.C d.mu d.HP

private theorem floor_two {ι τ : Type*} (s : Fin (heavy w).card) (M : ℕ)
    (d : Data ι τ) (rows : List Window) (p : Physical w s M d rows)
    (i : Fin (heavy w).card) : 2 ≤ endpoint w i := by
  have hp : 0 < endpoint w i := BinaryAlphabet.phaseHeight_pos w p.denominator _
  by_contra! hh
  have he : endpoint w i=1 := by omega
  exact endpoint_not_reachesOne w p.positive p.denominator p.integral p.nontrivial i
    ⟨0,by simpa only [Function.iterate_zero_apply] using he⟩

theorem carrier_zero (s : Fin (heavy w).card) :
    Minima181.carriedClock w s 0=height w s 0 := by
  have he : Minima181.carryIndex w s 0=0 := by
    have hh := Minima181.carryIndex_le w s 0
    omega
  exact congrArg (height w s) he

theorem carrier_true (s : Fin (heavy w).card) (j : ℕ) (ht : trough w s j) :
    Minima181.carriedClock w s j=height w s j := by
  have he := Nat.le_antisymm (Minima181.carryIndex_le w s j)
    (Minima181.true_le_carryIndex w s le_rfl ht)
  exact congrArg (height w s) he

theorem carrier_stays (s : Fin (heavy w).card) (j : ℕ) (ht : ¬trough w s j) :
    Minima181.carriedClock w s j=Minima181.carriedClock w s (j-1) := by
  have hle : Minima181.carryIndex w s j ≤ Minima181.carryIndex w s (j-1) := by
    rcases Minima181.carryIndex_zero_or_true w s j with he | hh
    · omega
    · have hneq : Minima181.carryIndex w s j≠j := by
        intro he
        rw [he] at hh
        exact ht hh
      have hbound : Minima181.carryIndex w s j ≤ j-1 := by
        have hh' := Minima181.carryIndex_le w s j
        omega
      exact Minima181.true_le_carryIndex w s hbound hh
  have hge := Minima181.carryIndex_mono w s (Nat.sub_le j 1)
  exact congrArg (height w s) (Nat.le_antisymm hle hge)

/-- The actual raw profile is derived from finite scalar rows and local
window/elementary facts, without an assumed chronological Y conclusion. -/
theorem actual_raw {ι τ : Type*} (s : Fin (heavy w).card) (M : ℕ)
    (d : Data ι τ) (rows : List Window) (p : Physical w s M d rows)
    (hy : RawCertificate M d rows) :
    ∀ j,j ≤ M → height w s j ≤ d.Y j := by
  have hD : 1 ≤ d.D := by linarith only [p.delta_le,delta_crude.1]
  exact raw_replay M d rows hy (height w s) (zero_le_one.trans hD) p.root
    (fun j hj _ => by
      have hh := height_step w p.positive p.denominator p.integral s (j-1)
      rw [show j-1+1=j by omega] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right p.delta_le
        (actualClock_pos w p.denominator _).le)) p.window

/-- All actual clock and carried-clock bounds, derived from scalar
certificate inequalities and local physical/window inputs. -/
theorem actual_sound {ι τ : Type*} (s : Fin (heavy w).card) (M : ℕ)
    (d : Data ι τ) (rows : List Window) (p : Physical w s M d rows)
    (hy : RawCertificate M d rows) (hc : Certificate M d) :
    ∀ j,j ≤ M → (trough w s j → height w s j ≤ d.F j (d.state j)) ∧
      Minima181.carriedClock w s j ≤ d.E j := by
  classical
  have hD : 1 ≤ d.D := by linarith only [p.delta_le,delta_crude.1]
  have hfloor := floor_two w s M d rows p
  have hraw := actual_raw w s M d rows p hy
  apply replay M d hc (height w s) (Minima181.carriedClock w s) (trough w s)
    (fun b j => edge w s b j ∧ j ≤ M) hD p.H_nonneg p.W_nonneg p.root
    (carrier_zero w s) hraw
  · intro j hj hjM ht
    by_cases hex : ∃ b,b < j ∧ trough w s b
    · obtain ⟨b,hbj,hbt⟩ := hex
      have hmem : j∈Minima181.trueEvents w s b j :=
        (Minima181.mem_trueEvents w s b j j).mpr ⟨hbj,le_rfl,ht⟩
      obtain ⟨b',hb',_⟩ := Minima181.events_are_complete_edges w s hbt j hmem
      exact Or.inr ⟨b',hb'.2.1,hb'.2.2.1,hb'.2,hjM⟩
    · have hnone : ∀ k,k < j → ¬trough w s k := by
        intro k hk hkt
        exact hex ⟨k,hk,hkt⟩
      exact Or.inl ((Minima181.first_true_clock_le_start w p.positive p.denominator
        p.integral s hfloor j hnone).trans p.root)
  · intro b j he
    exact (edge_height_bound w p.positive p.denominator p.integral s hfloor he.1).trans
      (mul_le_mul_of_nonneg_right p.delta_le (actualClock_pos w p.denominator _).le)
  · intro t b j he hb hj
    exact p.matrix t b j he.1 he.2 hb hj
  · intro j _ ht;exact carrier_true w s j ht
  · intro j _ _ ht;exact carrier_stays w s j ht
  · intro t j htj _ hEt
    have hg := Minima181.high_growth_of_complete_paths w s _ _ _ p.growth
    have hh := Minima181.carried_restart w p.positive p.denominator p.integral s p.nontrivial
      d.C d.mu d.HP p.C_ge p.mu_ge p.HP_nonneg hg t j htj (d.E t) hEt
    have hbase : max (d.E t) (delta*d.HP) ≤ max (d.E t) (d.D*d.HP) :=
      max_le_max le_rfl (mul_le_mul_of_nonneg_right p.delta_le p.HP_nonneg)
    have hm0 : 0 ≤ d.C*d.mu^(j-t) := by
      have hC0 : 0 ≤ d.C := by linarith [p.C_ge]
      have hmu0 : 0 ≤ d.mu := by linarith [p.mu_ge]
      positivity
    exact hh.trans (mul_le_mul_of_nonneg_left hbase hm0)

structure ChargeCertificate {ι τ : Type*} (M : ℕ) (d : Data ι τ)
    (alpha : ι → ℝ) (R : ℕ → ℝ) : Prop where
  one : ∀ j,j ≤ M → 1 ≤ R j
  bound : ∀ j,j ≤ M → (d.E j ≤ R j) ∨
    (∀ i,(1-alpha i)*d.F j i ≤ R j)

theorem actual_reward {ι τ : Type*} (s : Fin (heavy w).card) (M : ℕ)
    (d : Data ι τ) (rows : List Window) (p : Physical w s M d rows)
    (j : ℕ) (a : ℝ)
    (hco : a*height w s j ≤ Real.logb 2 (cofactor w (phase w s j):ℝ)) :
    (ActualTrueTrough.rise w s j:ℝ) ≤ (1-a)*height w s j := by
  have hid := rise_cofactor_identity w p.positive p.denominator p.integral s j
  nlinarith only [hid,hco]

/-- The carry and cofactor alternatives both give the actual rise cap.
Interior rises use exactly one, including before the first true trough. -/
theorem actual_rise_bound {ι τ : Type*} (s : Fin (heavy w).card) (M : ℕ)
    (d : Data ι τ) (rows : List Window) (p : Physical w s M d rows)
    (hy : RawCertificate M d rows) (hc : Certificate M d)
    (alpha : ι → ℝ) (ha : ∀ i,alpha i ≤ 1) (R : ℕ → ℝ)
    (hr : ChargeCertificate M d alpha R)
    (hco : ∀ j,j ≤ M → trough w s j → alpha (d.state j)*height w s j ≤
      Real.logb 2 (cofactor w (phase w s j):ℝ)) :
    ∀ j,j ≤ M → (ActualTrueTrough.rise w s j:ℝ) ≤ R j := by
  intro j hj
  by_cases ht : trough w s j
  · rcases hr.bound j hj with he | hs
    · calc
        (ActualTrueTrough.rise w s j:ℝ) ≤ height w s j :=
          length_le_clock w p.positive p.denominator p.integral _
        _=Minima181.carriedClock w s j := (carrier_true w s j ht).symm
        _≤d.E j := (actual_sound w s M d rows p hy hc j hj).2
        _≤R j := he
    · have hreward := actual_reward w s M d rows p j _ (hco j hj ht)
      have hcoef : 0 ≤ 1-alpha (d.state j) := by linarith [ha (d.state j)]
      exact hreward.trans ((mul_le_mul_of_nonneg_left
        ((actual_sound w s M d rows p hy hc j hj).1 ht) hcoef).trans (hs _))
  · rw [interior_rise w s j ht]
    exact hr.one j hj

/-- Selecting any sound inherited matrix at the higher cluster threshold
validates its entrywise minimum/upper majorant without another actual-edge
assumption. The selection and threshold comparisons are finite data. -/
theorem selected_matrix {ι τ : Type*} (s : Fin (heavy w).card) (M : ℕ)
    (d : Data ι τ) (rows : List Window) (p : Physical w s M d rows)
    (Hc : ℝ) (Wc : ι → ι → ℝ)
    (hselect : ∀ i k,∃ t,d.H t ≤ Hc ∧ d.W t i k ≤ Wc i k) :
    ∀ b j,edge w s b j → j ≤ M → Hc ≤ height w s b → Hc ≤ height w s j →
      height w s j ≤ Wc (d.state b) (d.state j)*height w s b := by
  intro b j he hj hb hjh
  obtain ⟨t,hH,hW⟩ := hselect (d.state b) (d.state j)
  exact (p.matrix t b j he hj (hH.trans hb) (hH.trans hjh)).trans
    (mul_le_mul_of_nonneg_right hW (actualClock_pos w p.denominator _).le)

/-- Constructs the actual chronology required by the suffix theorem,
instead of assuming its F-clock, E-clock or R-rise conclusions. -/
def actualChronology {ι τ : Type*} (s : Fin (heavy w).card) (M : ℕ)
    (d : Data ι τ) (rows : List Window) (p : Physical w s M d rows)
    (hy : RawCertificate M d rows) (hc : Certificate M d)
    (alpha : ι → ℝ) (ha : ∀ i,alpha i ≤ 1) (R : ℕ → ℝ)
    (hr : ChargeCertificate M d alpha R)
    (hco : ∀ j,j ≤ M → trough w s j → alpha (d.state j)*height w s j ≤
      Real.logb 2 (cofactor w (phase w s j):ℝ))
    (Hc : ℝ) (Wc : ι → ι → ℝ)
    (hselect : ∀ i k,∃ t,d.H t ≤ Hc ∧ d.W t i k ≤ Wc i k) :
    Minima181.ClusterChronology w s ι M Hc where
  state := d.state
  F := d.F
  R := R
  alpha := alpha
  W := Wc
  clock := fun j hj ht => (actual_sound w s M d rows p hy hc j hj).1 ht
  rise := actual_rise_bound w s M d rows p hy hc alpha ha R hr hco
  reward := fun j hj ht => actual_reward w s M d rows p j _ (hco j hj ht)
  matrix := selected_matrix w s M d rows p Hc Wc hselect

/-- End-to-end all-M implication from the finite chronological, reward,
cluster and suffix inequalities plus local physical/window inputs.
No actual Y/F/E/R or suffix interpretation is supplied by the caller. -/
theorem suffix_bound_from_certificates {ι τ : Type*} (s : Fin (heavy w).card) (M : ℕ)
    (d : Data ι τ) (rows : List Window) (p : Physical w s M d rows)
    (hy : RawCertificate M d rows) (hc : Certificate M d)
    (alpha : ι → ℝ) (ha : ∀ i,alpha i ≤ 1) (R : ℕ → ℝ)
    (hr : ChargeCertificate M d alpha R)
    (hco : ∀ j,j ≤ M → trough w s j → alpha (d.state j)*height w s j ≤
      Real.logb 2 (cofactor w (phase w s j):ℝ))
    (Hc : ℝ) (hHc : 1 ≤ Hc) (hHP : d.HP ≤ Hc) (Wc : ι → ι → ℝ)
    (hselect : ∀ i k,∃ t,d.H t ≤ Hc ∧ d.W t i k ≤ Wc i k)
    (A : ℕ → ι → ℝ) (hA : Minima181.RewardRecurrence M alpha Wc A)
    (B : ℕ → ℕ → ℝ) (hB : Minima181.ClusterRows M d.C d.mu Hc d.F A B)
    (g : ℕ) (hgm : g ≤ M) (V : ℕ → ℝ)
    (hV : Minima181.SuffixRows g R (fun j => min (R j) Hc) B V
      (fun j => ∃ i,Hc ≤ d.F j i)) (cap : ℝ) (hcap : V 1 ≤ cap) :
    (∑ r∈range g,(ActualTrueTrough.rise w s (r+1):ℝ)) ≤ cap := by
  let q := actualChronology w s M d rows p hy hc alpha ha R hr hco Hc Wc hselect
  have hg := Minima181.clusterPathGrowth_of_higher_threshold w s d.C d.mu d.HP Hc hHP p.growth
  have hC0 : 0 ≤ d.C := by linarith [p.C_ge]
  have hmu0 : 0 ≤ d.mu := by linarith [p.mu_ge]
  exact Minima181.actual_suffix_bound w s p.positive p.denominator p.integral
    M d.C d.mu Hc hC0 hmu0 hHc hg q A hA B hB g hgm V hV cap hcap

#print axioms actual_sound
#print axioms actual_raw
#print axioms carrier_stays
#print axioms actual_rise_bound
#print axioms actualChronology
#print axioms selected_matrix
#print axioms suffix_bound_from_certificates
end
end CollatzConjecture.ChronologicalCertificate

namespace CollatzConjecture.ChronologicalCertificate.FixedPoint
open Finset
set_option autoImplicit false
noncomputable section

/-- Exact prefix memory before position j, matching the original verifier. -/
def memory {ι τ : Type*} (d : Frame ι τ) (j : ℕ) (i : ι) : ℕ :=
  (range j).sup (fun b => d.F b i)

theorem earlier_le_memory {ι τ : Type*} (d : Frame ι τ) (j : ℕ) (i : ι)
    {b : ℕ} (hb : b < j) : d.F b i ≤ memory d j i := by
  exact Finset.le_sup (f:=fun b : ℕ => d.F b i) (Finset.mem_range.mpr hb)

theorem memory_succ {ι τ : Type*} (d : Frame ι τ) (j : ℕ) (i : ι) :
    memory d (j+1) i = max (memory d j i) (d.F j i) := by
  rw [memory,Finset.range_add_one,Finset.sup_insert]
  exact max_comm _ _

def globalMemory {ι τ : Type*} [Fintype ι] (d : Frame ι τ) (j : ℕ) : ℕ :=
  univ.sup (memory d j)

theorem memory_le_global {ι τ : Type*} [Fintype ι]
    (d : Frame ι τ) (j : ℕ) (i : ι) : memory d j i ≤ globalMemory d j := by
  exact Finset.le_sup (f:=memory d j) (Finset.mem_univ i)

/-- Direct finite-state integer rules using prefix maxima, exactly as in
the frozen verifier. Their all-earlier-index interpretation is proved below. -/
structure MemoryClock {ι τ : Type*} [Fintype ι] (M : ℕ)
    (d : Frame ι τ) (P : ℕ → ℕ) : Prop where
  rootF : d.root*d.U ≤ d.F 0 (d.state 0)
  rootE : d.root*d.U ≤ d.E 0
  first : ∀ j,0 < j → j ≤ M → ∀ k,min (d.Y j) (d.root*d.U) ≤ d.F j k
  clock : ∀ j,0 < j → j ≤ M → ∀ k,
    (d.Y j ≤ d.F j k) ∨
    (d.theta*globalMemory d j ≤ d.U*d.F j k) ∨
    (∃ t,d.theta*d.H t ≤ d.F j k ∧
      ∀ i,d.W t i k*memory d j i ≤ d.S*d.F j k) ∨
    (∃ t,t < j ∧ P (j-t)*max (d.E t) (d.theta*d.HP) ≤ d.U*d.F j k)
  carry : ∀ j,0 < j → j ≤ M →
    (∃ t,t < j ∧ P (j-t)*max (d.E t) (d.theta*d.HP) ≤ d.U*d.E j) ∨
    (d.E (j-1) ≤ d.E j ∧ ∀ i,d.F j i ≤ d.E j)

/-- Prefix maxima control every possible previous true trough, with no
assumption about spacing, marker arrangement or optimizer segmentation. -/
theorem memory_sound {ι τ : Type*} [Fintype ι] (M : ℕ)
    (d : Frame ι τ) (P : ℕ → ℕ) (h : MemoryClock M d P) : Clock M d P := by
  refine ⟨h.rootF,h.rootE,h.first,?_,h.carry⟩
  intro j hj hM k
  rcases h.clock j hj hM k with hr | he | hm | hs
  · exact Or.inl hr
  · apply Or.inr;apply Or.inl
    intro b hb i
    exact (Nat.mul_le_mul_left d.theta
      ((earlier_le_memory d j i hb).trans (memory_le_global d j i))).trans he
  · apply Or.inr;apply Or.inr;apply Or.inl
    obtain ⟨t,hreset,hmat⟩ := hm
    exact ⟨t,hreset,fun b hb i =>
      (Nat.mul_le_mul_left (d.W t i k) (earlier_le_memory d j i hb)).trans (hmat i)⟩
  · exact Or.inr (Or.inr (Or.inr hs))

#print axioms memory_succ
#print axioms memory_sound
end
end CollatzConjecture.ChronologicalCertificate.FixedPoint

namespace CollatzConjecture.Minima181
open HeavyCyclic ActualTrueTrough ChronologicalCertificate
set_option autoImplicit false
noncomputable section
variable (w : List ℕ) [NeZero (heavy w).card]

/-- Original 181-24 semantic target, uniformly for every finite horizon.
All four actual Y/F/E/R conclusions follow from scalar certificate conditions
and the named local physical inputs; none is a premise. In particular M=180
is covered without extending a theorem capped at 169. Literal certificate
acceptance and physical table/matrix/growth inputs remain separate tasks. -/
theorem chronologicalProfiles {ι τ : Type*} (s : Fin (heavy w).card) (M : ℕ)
    (d : Data ι τ) (rows : List Window) (p : Physical w s M d rows)
    (hy : RawCertificate M d rows) (hc : Certificate M d)
    (alpha : ι → ℝ) (ha : ∀ i,alpha i ≤ 1) (R : ℕ → ℝ)
    (hr : ChargeCertificate M d alpha R)
    (hco : ∀ j,j ≤ M → trough w s j → alpha (d.state j)*height w s j ≤
      Real.logb 2 (cofactor w (phase w s j):ℝ)) :
    (∀ j,j ≤ M → height w s j ≤ d.Y j) ∧
    (∀ j,j ≤ M → (trough w s j → height w s j ≤ d.F j (d.state j)) ∧
      carriedClock w s j ≤ d.E j) ∧
    (∀ j,j ≤ M → (ActualTrueTrough.rise w s j:ℝ) ≤ R j) :=
  ⟨actual_raw w s M d rows p hy,
   actual_sound w s M d rows p hy hc,
   actual_rise_bound w s M d rows p hy hc alpha ha R hr hco⟩

#print axioms chronologicalProfiles

/-- Original integer-encoded profiles imply all four actual bounds.
The fixed-point conversion justifies every scalar comparison and upward
restart rounding. Power bounds are needed only up to the finite horizon.
Literal acceptance of the frozen arrays and the local physical/table/growth
inputs remain explicit, separate obligations. -/
theorem chronologicalProfiles_fixedPoint {ι τ : Type*}
    (s : Fin (heavy w).card) (M : ℕ) (d : FixedPoint.Frame ι τ)
    (rows : List FixedPoint.Row) (P : ℕ → ℕ)
    (hP : ∀ n,n ≤ M → d.C*d.mu^n ≤ (P n:ℝ)/d.U)
    (p : Physical w s M d.real (rows.map (fun q => q.real d.U)))
    (hy : FixedPoint.Raw M d rows) (hc : FixedPoint.Clock M d P)
    (alpha : FixedPoint.Alpha ι) (R : ℕ → ℕ)
    (hr : FixedPoint.Charge M d alpha R)
    (hco : ∀ j,j ≤ M → trough w s j → alpha.real (d.state j)*height w s j ≤
      Real.logb 2 (cofactor w (phase w s j):ℝ)) :
    ∀ j,j ≤ M →
      height w s j ≤ (d.Y j:ℝ)/d.U ∧
      (trough w s j → height w s j ≤ (d.F j (d.state j):ℝ)/d.U) ∧
      carriedClock w s j ≤ (d.E j:ℝ)/d.U ∧
      (ActualTrueTrough.rise w s j:ℝ) ≤ (R j:ℝ)/d.U := by
  have hcharge := FixedPoint.charge_sound M d alpha R hr
  have hh := chronologicalProfiles w s M d.real (rows.map (fun q => q.real d.U)) p
    (FixedPoint.raw_sound M d rows hy) (FixedPoint.clock_sound M d P hP hc)
    alpha.real (FixedPoint.alpha_le_one alpha) (fun j => (R j:ℝ)/d.U)
    ⟨hcharge.1,hcharge.2⟩ hco
  intro j hj
  exact ⟨hh.1 j hj,(hh.2.1 j hj).1,(hh.2.1 j hj).2,hh.2.2 j hj⟩

#print axioms chronologicalProfiles_fixedPoint
end
end CollatzConjecture.Minima181
