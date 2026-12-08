import Collatz.Community.Ledger.NinetyThreeMinima
import Collatz.Community.Ledger.TrueTroughEnvelope

/-!
# Actual cycle words feed the true-trough population envelope

This file supplies the actual-dynamics interpretation left external in
TrueTroughEnvelope. The original true-trough envelope, state-reward idea and
174-minimum written calculation retain their authors' credit. The actual
heavy-episode and clock APIs are imported unchanged from the earlier cycle
work. No Padé, state-bin, numerical certificate or 174-minimum claim is proved
here. The final consumer exposes those inputs on actual cycle data.
-/
set_option maxHeartbeats 2000000
namespace CollatzConjecture.ActualTrueTrough
open Finset HeavyCyclic HercherFloor HercherThreeRise ThreeRiseArithmetic Fin.CommRing

variable (w : List ℕ) [NeZero (heavy w).card]

/-- Chronological enumeration, rotated to the chosen initial minimum. -/
def phase (s : Fin (heavy w).card) (j : ℕ) : Fin (heavy w).card := s + (j : Fin _)

noncomputable def height (s : Fin (heavy w).card) (j : ℕ) : ℝ :=
  actualClock w (phase w s j)

def rise (s : Fin (heavy w).card) (j : ℕ) : ℕ := episodeLength w (phase w s j)

/-- Rise at least two distinguishes true troughs from interior shortcut minima. -/
def trough (s : Fin (heavy w).card) (j : ℕ) : Prop := 2 ≤ rise w s j

/-- Consecutive true troughs in the unwrapped chronological enumeration. -/
def edge (s : Fin (heavy w).card) (b j : ℕ) : Prop :=
  b < j ∧ trough w s b ∧ trough w s j ∧
    ∀ k, b < k → k < j → rise w s k = 1

def cofactor (i : Fin (heavy w).card) : ℕ :=
  (endpoint w i + 1) / 2 ^ episodeLength w i

theorem at_succ (s : Fin (heavy w).card) (j : ℕ) :
    phase w s (j+1) = phase w s j + 1 := by
  simp only [phase, Nat.cast_add, Nat.cast_one, add_assoc]

theorem rise_pos (s : Fin (heavy w).card) (j : ℕ) : 0 < rise w s j :=
  episodeLength_pos w _

theorem interior_rise (s : Fin (heavy w).card) (j : ℕ)
    (h : ¬trough w s j) : rise w s j = 1 := by
  have := rise_pos w s j
  unfold trough at h
  omega

theorem run_one_drop {e x y : ℕ} (r : Run 1 e x y) (hx : 2 ≤ x) : y < x := by
  obtain ⟨t, ht, hto, hxt, hyt⟩ := run_quotient r
  have he : 2 ≤ 2^e := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1:ℕ) ≤ 2) r.epos)
  norm_num at hxt hyt
  have hh : 2*y + 1 ≤ 3*t := by nlinarith
  omega

variable (ha : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
  (hi : (cycleRoot w).den = 1)
include ha hd hi

theorem interior_endpoint_drop (s : Fin (heavy w).card) (j : ℕ)
    (hj : rise w s j = 1) (hfloor : 2 ≤ endpoint w (phase w s j)) :
    endpoint w (phase w s (j+1)) < endpoint w (phase w s j) := by
  have r := actual_run w ha hd hi (phase w s j)
  change episodeLength w (phase w s j) = 1 at hj
  rw [hj] at r
  simpa only [at_succ] using run_one_drop r hfloor

theorem interior_height_drop (s : Fin (heavy w).card) (j : ℕ)
    (hj : rise w s j = 1) (hfloor : 2 ≤ endpoint w (phase w s j)) :
    height w s (j+1) ≤ height w s j := by
  have he := interior_endpoint_drop w ha hd hi s j hj hfloor
  unfold height actualClock
  apply (Real.logb_le_logb (by norm_num : (1:ℝ) < 2)
    (by positivity) (by positivity)).mpr
  exact_mod_cast Nat.add_le_add_right he.le 1

theorem height_step (s : Fin (heavy w).card) (j : ℕ) :
    height w s (j+1) ≤ delta * height w s j := by
  have hs := actualClock_step w ha hd hi (phase w s j)
  rw [← at_succ] at hs
  exact hs

/-- Only the first episode pays for growth. Every interior episode decreases
height, irrespective of how many such episodes occur. -/
theorem interior_span_bound (s : Fin (heavy w).card)
    (hfloor : ∀ i, 2 ≤ endpoint w i) {b j : ℕ} (hbj : b < j)
    (hint : ∀ k, b < k → k < j → rise w s k = 1) :
    height w s j ≤ delta * height w s b := by
  have hmono : ∀ k, b+1 ≤ k → k ≤ j → height w s k ≤ height w s (b+1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ k hk ih =>
      intro hkj
      exact (interior_height_drop w ha hd hi s k
        (hint k (by omega) (by omega)) (hfloor _)).trans (ih (by omega))
  exact (hmono j (by omega) le_rfl).trans (height_step w ha hd hi s b)

/-- A globally least endpoint cannot have a single-rise outgoing episode. -/
theorem least_is_trough (s : Fin (heavy w).card)
    (hfloor : ∀ i, 2 ≤ endpoint w i)
    (hmin : ∀ i, endpoint w s ≤ endpoint w i) : trough w s 0 := by
  by_contra h
  have he := interior_endpoint_drop w ha hd hi s 0 (interior_rise w s 0 h) (hfloor _)
  have hm := hmin (phase w s (0+1))
  have he' : endpoint w (phase w s (0+1)) < endpoint w s := by simpa [phase] using he
  exact (not_lt_of_ge hm) he'

omit ha hd hi in
/-- Take the last earlier true trough; all intervening rises are one. -/
theorem previous_trough (s : Fin (heavy w).card) (hroot : trough w s 0)
    {j : ℕ} (hj : 0 < j) (ht : trough w s j) :
    ∃ b, b < j ∧ trough w s b ∧ edge w s b j := by
  classical
  let A := (range j).filter (trough w s)
  have hA : A.Nonempty := ⟨0, by simp [A, hj, hroot]⟩
  let b := A.max' hA
  have hb : b ∈ A := Finset.max'_mem A hA
  obtain ⟨hbj, htb⟩ := Finset.mem_filter.mp hb
  have hbj' := Finset.mem_range.mp hbj
  refine ⟨b, hbj', htb, hbj', htb, ht, ?_⟩
  intro k hbk hkj
  apply interior_rise w s k
  intro htk
  have hkm : k ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkj, htk⟩
  have hkb := Finset.le_max' A k hkm
  omega

theorem edge_height_bound (s : Fin (heavy w).card)
    (hfloor : ∀ i, 2 ≤ endpoint w i) {b j : ℕ} (he : edge w s b j) :
    height w s j ≤ delta * height w s b :=
  interior_span_bound w ha hd hi s hfloor he.1 he.2.2.2

omit ha hd hi in
theorem total_rises (s : Fin (heavy w).card) :
    ∑ j ∈ range (heavy w).card, (rise w s j : ℝ) = (w.length : ℝ) := by
  have hsum : (∑ i, (episodeLength w i : ℝ)) = (w.length : ℝ) := by
    exact_mod_cast sum_episodeLength w (Finset.card_pos.mp
      (Nat.pos_of_ne_zero (NeZero.ne (heavy w).card)))
  have hs := cyclic_sum_split (fun i => (episodeLength w i : ℝ)) s
    (H := (heavy w).card) le_rfl
  simpa [rise, phase] using hs.symm.trans hsum

theorem cofactor_spec (i : Fin (heavy w).card) :
    0 < cofactor w i ∧
      endpoint w i + 1 = 2 ^ episodeLength w i * cofactor w i := by
  obtain ⟨t, ht, hto, hxt, hyt⟩ := run_quotient (actual_run w ha hd hi i)
  have hc : cofactor w i = t := by
    unfold cofactor
    rw [hxt, Nat.mul_div_right _ (by positivity)]
  exact ⟨hc ▸ ht, by simpa [hc] using hxt⟩

theorem rise_cofactor_identity (s : Fin (heavy w).card) (j : ℕ) :
    (rise w s j : ℝ) + Real.logb 2 (cofactor w (phase w s j) : ℝ) = height w s j := by
  obtain ⟨ht, hid⟩ := cofactor_spec w ha hd hi (phase w s j)
  have hreal : (endpoint w (phase w s j) : ℝ) + 1 =
      (2:ℝ) ^ rise w s j * (cofactor w (phase w s j) : ℝ) := by
    exact_mod_cast hid
  unfold height actualClock
  rw [hreal, Real.logb_mul (by positivity) (ne_of_gt (by exact_mod_cast ht)),
    Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  ring

theorem cofactor_odd (i : Fin (heavy w).card) : cofactor w i % 2 = 1 := by
  obtain ⟨t, ht, ho, hx, hy⟩ := run_quotient (actual_run w ha hd hi i)
  have hc : cofactor w i = t := by
    unfold cofactor
    rw [hx, Nat.mul_div_right _ (by positivity)]
  simpa [hc] using ho

/-- This is the arithmetic true-trough test, not an arbitrary label. -/
theorem trough_iff_mod_four (s : Fin (heavy w).card) (j : ℕ) :
    trough w s j ↔ endpoint w (phase w s j) % 4 = 3 := by
  obtain ⟨hc, hx⟩ := cofactor_spec w ha hd hi (phase w s j)
  have ho := cofactor_odd w ha hd hi (phase w s j)
  change endpoint w (phase w s j) + 1 = 2 ^ rise w s j * cofactor w (phase w s j) at hx
  constructor
  · intro ht
    have hpow : 2 ^ rise w s j = 4 * 2 ^ (rise w s j - 2) := by
      have hr : rise w s j = 2 + (rise w s j - 2) := by unfold trough at ht; omega
      conv_lhs => rw [hr]
      rw [pow_add]
      norm_num
    rw [hpow] at hx
    have hm := congrArg (fun n : ℕ => n % 4) hx
    norm_num [Nat.mul_mod] at hm
    omega
  · intro hm
    by_contra ht
    have hr := interior_rise w s j ht
    rw [hr] at hx
    norm_num at hx
    omega

omit ha hd hi in
/-- A finite nonempty cycle always admits a least endpoint for the rotation. -/
theorem exists_least_endpoint :
    ∃ s : Fin (heavy w).card, ∀ i, endpoint w s ≤ endpoint w i := by
  classical
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (heavy w).card))
    (endpoint w) Finset.univ_nonempty
  exact ⟨s, fun i => hmin i (Finset.mem_univ i)⟩

/-- Precisely the numerical/analytic data still to be supplied. In particular,
there are no assumed predecessor, interior-height, rise-reward or total-period
identities: those are proved from the actual word above. Matrix data are only
requested on the finite chronological domain, with both thresholds tested. -/
structure EnvelopeData (s : Fin (heavy w).card) (ι τ : Type*) where
  D : ℝ
  delta_le : delta ≤ D
  Y : ℕ → ℝ
  state : ℕ → ι
  F : ℕ → ι → ℝ
  H : τ → ℝ
  W : τ → ι → ι → ℝ
  a : ι → ℝ
  R : ℕ → ℝ
  threshold_nonneg : ∀ t, 0 ≤ H t
  matrix_nonneg : ∀ t i k, 0 ≤ W t i k
  fraction_le_one : ∀ i, a i ≤ 1
  root : height w s 0 ≤ F 0 (state 0)
  raw : ∀ j, j < (heavy w).card → height w s j ≤ Y j
  cofactor_lower : ∀ j, j < (heavy w).card → trough w s j →
    a (state j) * height w s j ≤ Real.logb 2 (cofactor w (phase w s j) : ℝ)
  matrix : ∀ t b j, edge w s b j → j < (heavy w).card →
    H t ≤ height w s b → H t ≤ height w s j →
    height w s j ≤ W t (state b) (state j) * height w s b
  certificate : ∀ j, 0 < j → j < (heavy w).card → ∀ k,
    (Y j ≤ F j k) ∨
    (∀ b, b < j → ∀ i, D * F b i ≤ F j k) ∨
    (∃ t, D * H t ≤ F j k ∧ ∀ b, b < j → ∀ i, W t i k * F b i ≤ F j k)
  one_le_charge : ∀ j, j < (heavy w).card → 1 ≤ R j
  charge : ∀ j, j < (heavy w).card → ∀ i, (1 - a i) * F j i ≤ R j

/-- Actual cycle heights satisfy the abstract envelope without assuming the
missing actual-cycle interpretation from the generic consumer. -/
theorem actual_height_envelope {ι τ : Type*} (s : Fin (heavy w).card)
    (hfloor : ∀ i, 2 ≤ endpoint w i)
    (hmin : ∀ i, endpoint w s ≤ endpoint w i)
    (d : EnvelopeData w s ι τ) :
    ∀ j, j < (heavy w).card → trough w s j → height w s j ≤ d.F j (d.state j) := by
  have hroot := least_is_trough w ha hd hi s hfloor hmin
  apply TrueTroughEnvelope.true_trough_height_bound (heavy w).card (height w s)
    d.Y (trough w s) (fun b j => edge w s b j ∧ j < (heavy w).card)
    d.state d.F d.D d.H d.W (by linarith [delta_crude.1, d.delta_le])
    d.threshold_nonneg d.matrix_nonneg d.root d.raw
  · intro j hj hjm ht
    obtain ⟨b, hbj, htb, heb⟩ := previous_trough w s hroot hj ht
    exact ⟨b, hbj, htb, heb, hjm⟩
  · intro b j he
    exact (edge_height_bound w ha hd hi s hfloor he.1).trans
      (mul_le_mul_of_nonneg_right d.delta_le (actualClock_pos w hd _).le)
  · intro t b j he hb hj
    exact d.matrix t b j he.1 he.2 hb hj
  · exact d.certificate

/-- True troughs charge only their actual rise, and every interior minimum
charges exactly one. The sum consequently bounds the actual odd period. -/
theorem actual_rise_envelope {ι τ : Type*} (s : Fin (heavy w).card)
    (hfloor : ∀ i, 2 ≤ endpoint w i)
    (hmin : ∀ i, endpoint w s ≤ endpoint w i)
    (d : EnvelopeData w s ι τ) :
    ∀ j, j < (heavy w).card → (rise w s j : ℝ) ≤ d.R j := by
  apply TrueTroughEnvelope.odd_population_bound (heavy w).card (height w s)
    (fun j => (rise w s j : ℝ)) d.R (trough w s) d.state d.F (fun i => 1-d.a i)
    (actual_height_envelope w ha hd hi s hfloor hmin d)
  · intro i; linarith [d.fraction_le_one i]
  · intro j hj ht
    have hid := rise_cofactor_identity w ha hd hi s j
    have hlo := d.cofactor_lower j hj ht
    nlinarith
  · intro j hj ht
    exact_mod_cast (interior_rise w s j ht).le
  · exact d.one_le_charge
  · exact d.charge

/-- The last incoming-rise cap is charged exactly once; the equality between
the total rises and the actual word length is a conclusion of the dynamics. -/
theorem actual_period_le_capped_budget {ι τ : Type*} (s : Fin (heavy w).card)
    (hfloor : ∀ i, 2 ≤ endpoint w i)
    (hmin : ∀ i, endpoint w s ≤ endpoint w i)
    (d : EnvelopeData w s ι τ) (C : ℝ)
    (hcap : (rise w s ((heavy w).card-1) : ℝ) ≤ C) :
    (w.length : ℝ) ≤ ∑ j ∈ range (heavy w).card,
      if j = (heavy w).card-1 then min (d.R j) C else d.R j := by
  rw [←total_rises w s]
  apply Finset.sum_le_sum
  intro j hj
  have hr := actual_rise_envelope w ha hd hi s hfloor hmin d j (Finset.mem_range.mp hj)
  split_ifs with he
  · exact le_min hr (he ▸ hcap)
  · exact hr

/-- Finite analytic/table certificates now exclude an actual integral cycle
word directly. No 174-specific certificate or outside theorem is hidden here. -/
theorem actual_population_exclusion {ι τ : Type*} (s : Fin (heavy w).card)
    (hfloor : ∀ i, 2 ≤ endpoint w i)
    (hmin : ∀ i, endpoint w s ≤ endpoint w i)
    (d : EnvelopeData w s ι τ) (C : ℝ)
    (hcap : (rise w s ((heavy w).card-1) : ℝ) ≤ C)
    (hbudget : (∑ j ∈ range (heavy w).card,
      if j = (heavy w).card-1 then min (d.R j) C else d.R j) < (w.length : ℝ)) : False :=
  (not_lt_of_ge (actual_period_le_capped_budget w ha hd hi s hfloor hmin d C hcap)) hbudget

#print axioms interior_span_bound
#print axioms least_is_trough
#print axioms previous_trough
#print axioms total_rises
#print axioms rise_cofactor_identity
#print axioms trough_iff_mod_four
#print axioms actual_height_envelope
#print axioms actual_rise_envelope
#print axioms actual_period_le_capped_budget
#print axioms actual_population_exclusion

end CollatzConjecture.ActualTrueTrough
