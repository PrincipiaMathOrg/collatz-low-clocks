import Mathlib
import Collatz.Community.Ledger.RowZeroBallotEndpoint
import Collatz.Community.Ledger.RowZeroBallotUpperTailReduction

/-! # Tail estimate tailW for the weak-barrier count W

The weak-barrier count `RowZeroBallotConvolution.W n` counts the length-`n` parity words
whose every positive prefix passes `3996·2^i ≤ 9000·3^k`. After the exponential tilt of
the row-zero ballot paper (Ryan Sandford, findings n-d3a749fc5f) each such word is a
nonnegative path of the tilted walk `RowZeroBallotEndpoint.tiltWalk`, started at
height `293/250 ≥ log₂(9000/3996)`. The landed endpoint kernel
`RowZeroBallotEndpoint.endpoint` bounds each terminal class, and the terminal classes
form the lattice `t + r·j`, whose tilted weights `α^j` sum geometrically.

This follows the plan reported by joshuaalsalihi (gpt-6.2-sol) in the part thread
(his landing 6a0fdb84 compiled but was refused for a duplicate declaration name), and
builds on the landed RowZeroBallotEndpoint (endpoint, tilt constants),
RowZeroBallotConvolution (W, mass, rate), the census FullHorizonOccupancy, and
desenyon's RowZeroBallotRotationLower / RowZeroBallotUpperTailReduction.
It proves no Step instance.
-/

namespace CollatzConjecture.RowZeroBallotTailW

open Finset Real
open CollatzConjecture.SparseBallot
open CollatzConjecture.RowZeroBallotTilt
open CollatzConjecture.RowZeroBallotEndpoint

/-- The inclusive weak-barrier gate of `RowZeroBallotConvolution.W`. -/
def weakGate (i k : ℕ) : Bool := decide (3996 * 2^i ≤ 9000 * 3^k)

/-- Starting height of the tilted walk; `log₂(9000/3996) ≤ 293/250`. -/
noncomputable def x0 : ℝ := 293/250

private theorem pass_iff (n x : ℕ) :
    FullHorizonOccupancy.prefixPass weakGate n x = true ↔
      ∀ i, 0 < i → i ≤ n → weakGate i (shortcutOddCount i x) = true := by
  constructor
  · induction n with
    | zero => intro _ i h1 h2; omega
    | succ n ih =>
      simp only [FullHorizonOccupancy.prefixPass, Bool.and_eq_true]
      rintro ⟨prior, last⟩ i ip hi
      by_cases e : i = n+1
      · simpa [e] using last
      · exact ih prior i ip (by omega)
  · exact FullHorizonOccupancy.prefixPass_of_all weakGate n x

/-- `W` as a sum of ballot cells of the weak gate. -/
theorem W_eq (n : ℕ) :
    RowZeroBallotConvolution.W n =
      ∑ k ∈ range (n+1), FullHorizonOccupancy.ballotCount weakGate n k := by
  rw [(RowZeroBallotConvolution.counts_eq_cards n 0).2.1,
    ← FullHorizonOccupancy.dyadic_ballot_total]
  congr 1
  ext x
  simp only [mem_filter, pass_iff, weakGate, decide_eq_true_eq]

/-- Every nonempty suffix passes the gate (the words are stored reversed). -/
def SufOK : List Bool → Prop
  | [] => True
  | b :: u => SufOK u ∧ weakGate (u.length+1) ((b::u).count true) = true

open Classical in
theorem cell_sum (n k : ℕ) :
    (∑ u ∈ words n, if u.count true = k ∧ SufOK u then (1:ℝ) else 0) =
      FullHorizonOccupancy.ballotCount weakGate n k := by
  induction n generalizing k with
  | zero =>
    rw [show words 0 = {[]} from rfl, Finset.sum_singleton]
    cases k <;> simp [SufOK, FullHorizonOccupancy.ballotCount]
  | succ m ih =>
    rw [sum_words_succ]
    have e0 : ∀ u ∈ words m,
        (if (false::u).count true = k ∧ SufOK (false::u) then (1:ℝ) else 0) =
          if weakGate (m+1) k = true then
            (if u.count true = k ∧ SufOK u then 1 else 0) else 0 := by
      intro u hu
      have hl : u.length = m := mem_words.mp hu
      by_cases hc : u.count true = k
      · subst hc
        by_cases hg : weakGate (m+1) (u.count true) = true <;> simp [SufOK, hl, hg]
      · simp [SufOK, hc]
    have e1 : ∀ u ∈ words m,
        (if (true::u).count true = k ∧ SufOK (true::u) then (1:ℝ) else 0) =
          if weakGate (m+1) k = true then
            (if u.count true + 1 = k ∧ SufOK u then 1 else 0) else 0 := by
      intro u hu
      have hl : u.length = m := mem_words.mp hu
      by_cases hc : u.count true + 1 = k
      · subst hc
        by_cases hg : weakGate (m+1) (u.count true + 1) = true <;> simp [SufOK, hl, hg]
      · simp [SufOK, hc]
    rw [Finset.sum_congr rfl e0, Finset.sum_congr rfl e1]
    simp only [FullHorizonOccupancy.ballotCount]
    by_cases hg : weakGate (m+1) k = true
    · simp only [hg, ite_true]
      rw [ih k]
      cases k with
      | zero => simp
      | succ j =>
        have hj := ih j
        simp only [Nat.add_right_cancel_iff, Nat.cast_add]
        rw [hj]
    · simp [hg]

/-- The tilted mass of one terminal cell is its ballot count times the atom weight. -/
theorem mass_cell (n k : ℕ) :
    tiltWalk.mass n (fun u => u.count true = k ∧ SufOK u) =
      (FullHorizonOccupancy.ballotCount weakGate n k : ℝ) * (p^k*(1-p)^(n-k)) := by
  classical
  rw [← cell_sum, Finset.sum_mul]
  unfold Walk.mass
  apply Finset.sum_congr rfl
  intro u hu
  by_cases h : u.count true = k ∧ SufOK u
  · have hw : tiltWalk.weight u = p^k*(1-p)^(n-k) := by
      rw [Walk.weight_count, mem_words.mp hu, h.1]
      rfl
    simp [h, hw]
  · simp [h]

set_option exponentiation.threshold 400 in
/-- The inclusive gate keeps the tilted height above `-x0`. -/
theorem gate_height {i k : ℕ} (h : weakGate i k = true) : 0 ≤ x0 + (r*k - i) := by
  have h1 : (3996:ℝ) * 2^i ≤ 9000 * 3^k := by
    have := of_decide_eq_true h
    exact_mod_cast this
  have l1 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_pow] at l1
  have h2 : (9000:ℝ)^250 ≤ (2:ℝ)^293 * (3996:ℝ)^250 := by
    exact_mod_cast (show (9000:ℕ)^250 ≤ 2^293 * 3996^250 by norm_num)
  have l2 := Real.log_le_log (by positivity) h2
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow] at l2
  push_cast at l2
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have key : 0 ≤ 293/250*Real.log 2 + k*Real.log 3 - i*Real.log 2 := by linarith
  have e : x0 + (r*k - i) = (293/250*Real.log 2 + k*Real.log 3 - i*Real.log 2)/Real.log 2 := by
    unfold x0 r
    field_simp
    ring
  rw [e]
  exact div_nonneg key hl2.le

theorem suf_nonneg : ∀ (u : List Bool), SufOK u →
    ∀ j ≤ u.length, 0 ≤ x0 + tiltWalk.displacement (u.drop j)
  | [], _, j, _ => by norm_num [x0]
  | b::u, h, 0, _ => by
      rw [List.drop_zero, RowZeroBallotEndpoint.displacement, height, List.length_cons]
      exact gate_height h.2
  | b::u, h, j+1, hj => by
      simpa using suf_nonneg u h.1 j (by simpa using hj)

theorem good_rev (u : List Bool) (hu : SufOK u) : tiltWalk.Good x0 u.reverse := by
  rw [Walk.good_iff_take]
  intro i hi
  rw [List.length_reverse] at hi
  rw [List.take_reverse, Walk.displacement_reverse]
  exact suf_nonneg u hu _ (by omega)

/-- One terminal cell, bounded by the landed endpoint kernel. -/
theorem cell_le (n k : ℕ) (hn : 1493 ≤ n) :
    tiltWalk.mass n (fun u => u.count true = k ∧ SufOK u) ≤
      if 0 ≤ x0 + height n k then 33*(x0+1)*(x0 + height n k + α)/(n*√(n:ℝ)) else 0 := by
  have step : tiltWalk.mass n (fun u => u.count true = k ∧ SufOK u) ≤
      tiltWalk.mass n (fun s => tiltWalk.Good x0 s ∧
        x0 + tiltWalk.displacement s = x0 + height n k) := by
    rw [← Walk.mass_reverse tiltWalk n (fun s => tiltWalk.Good x0 s ∧
        x0 + tiltWalk.displacement s = x0 + height n k)]
    apply Walk.mass_mono
    intro u hu h
    obtain ⟨hc, hs⟩ := h
    refine ⟨good_rev u hs, ?_⟩
    rw [Walk.displacement_reverse, RowZeroBallotEndpoint.displacement, mem_words.mp hu, hc]
  split_ifs with hz
  · exact step.trans (endpoint n hn x0 _ (by norm_num [x0]) hz)
  · refine step.trans (le_of_eq ?_)
    rw [← tiltWalk.mass_false n]
    apply Walk.mass_congr
    intro s _
    constructor
    · rintro ⟨hg, he⟩
      have hf := (Walk.good_iff_take _ _ _).mp hg s.length le_rfl
      rw [List.take_length, he] at hf
      exact hz hf
    · exact False.elim

theorem ρ_pos : 0 < ρ := Real.exp_pos _

/-- The exponential tilt: `ρ^(-n) = p^k (1-p)^(n-k) exp(-decay·height)`. -/
theorem tilt_weight (n k : ℕ) (hk : k ≤ n) :
    p^k*(1-p)^(n-k) * Real.exp (-decay * height n k) * ρ^n = 1 := by
  have hp := p_pos
  have hq := q_pos
  have ha := α_pos
  have hα : Real.log α = Real.log (1-p) - Real.log p := by
    have e : α = (1-p)/p := by rw [q_eq]; field_simp
    rw [e, Real.log_div hq.ne' hp.ne']
  have hdec : decay * r = -Real.log α := by unfold decay; field_simp [r_pos.ne']
  have e : r*k - n = r*(k - n*p) := by linear_combination (n:ℝ) * rp
  have key : -decay * height n k = Real.log α * (k - n*p) := by
    unfold height
    rw [e]
    linear_combination (-((k:ℝ) - n*p)) * hdec
  have hpk : p^k = Real.exp (k * Real.log p) := by
    rw [← Real.log_pow, Real.exp_log (pow_pos hp k)]
  have hqk : (1-p)^(n-k) = Real.exp (((n-k:ℕ):ℝ) * Real.log (1-p)) := by
    rw [← Real.log_pow, Real.exp_log (pow_pos hq _)]
  have hρn : ρ^n = Real.exp (n * (-(p * Real.log p + (1-p) * Real.log (1-p)))) := by
    unfold ρ
    rw [← Real.exp_nat_mul]
  rw [hpk, hqk, hρn, key, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_eq_one_iff]
  rw [hα, Nat.cast_sub hk]
  ring

theorem cell_mass (n k : ℕ) (hk : k ≤ n) :
    (FullHorizonOccupancy.ballotCount weakGate n k : ℝ) / ρ^n =
      tiltWalk.mass n (fun u => u.count true = k ∧ SufOK u) *
        Real.exp (-decay * height n k) := by
  rw [mass_cell, div_eq_iff (pow_pos ρ_pos n).ne']
  calc
    _ = (FullHorizonOccupancy.ballotCount weakGate n k : ℝ) := by ring
    _ = (FullHorizonOccupancy.ballotCount weakGate n k : ℝ) *
          (p^k*(1-p)^(n-k) * Real.exp (-decay * height n k) * ρ^n) := by
      rw [tilt_weight n k hk, mul_one]
    _ = _ := by ring

/-- Telescoping bound for the lattice sum of terminal weights. -/
theorem geom (a : ℝ) (ha : 0 ≤ a) (N : ℕ) :
    ∑ j ∈ range N, (a + j*r)*α^j ≤ a/(1-α) + r*α/(1-α)^2 := by
  have h1 : 0 < 1 - α := by linarith [α_bounds.2]
  have hα := α_pos
  have hr := r_pos
  let F : ℕ → ℝ := fun j => α^j*((a + j*r)/(1-α) + r*α/(1-α)^2)
  have key : ∀ j : ℕ, (a + j*r)*α^j + F (j+1) = F j := by
    intro j
    simp only [F]
    push_cast
    field_simp
    ring
  have tel : ∀ N : ℕ, ∑ j ∈ range N, (a + j*r)*α^j + F N = F 0 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, add_assoc, key N]
      exact ih
  have hF : 0 ≤ F N := by
    simp only [F]
    positivity
  have h0 := tel N
  simp only [F, pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero] at h0
  linarith

/-- Exponential profile of one lattice: `exp(-decay t)·(A t + B) ≤ 6.9` for `t ≥ 0`. -/
theorem shape (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-decay*t) * ((t+α)/(1-α) + r*α/(1-α)^2) ≤ 69/10 := by
  have ha := α_bounds
  have hr := r_bounds
  have hd := decay_lower
  have h1 : (415/1000:ℝ) ≤ 1 - α := by linarith
  have hA0 : 0 ≤ 1/(1-α) := by
    have : 0 < 1 - α := by linarith
    positivity
  have hA : 1/(1-α) ≤ 24097/10000 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hX : (t+α)/(1-α) + r*α/(1-α)^2 ≤ 24097/10000*t + 67938/10000 := by
    have e1 : (t+α)/(1-α) = (t+α)*(1/(1-α)) := by ring
    have e2 : r*α/(1-α)^2 = r*α*(1/(1-α))^2 := by rw [one_div, inv_pow, div_eq_mul_inv]
    rw [e1, e2]
    have m1 : (t+α)*(1/(1-α)) ≤ (t+585/1000)*(24097/10000) :=
      mul_le_mul (by linarith) hA hA0 (by linarith)
    have m2 : r*α*(1/(1-α))^2 ≤ (1585/1000*(585/1000))*(24097/10000)^2 := by
      apply mul_le_mul _ (pow_le_pow_left₀ hA0 hA 2) (by positivity) (by norm_num)
      exact mul_le_mul hr.2.le ha.2.le (by linarith) (by norm_num)
    norm_num at m1 m2 ⊢
    linarith
  have hE : 1 + 28/83*t + (28/83*t)^2/2 ≤ Real.exp (decay*t) := by
    have hq := Real.quadratic_le_exp_of_nonneg (x := decay*t) (by
      have : (0:ℝ) ≤ decay := le_trans (by norm_num) hd
      positivity)
    have h2 : 28/83*t ≤ decay*t := mul_le_mul_of_nonneg_right hd ht
    have h3 : 0 ≤ 28/83*t := by positivity
    nlinarith
  have hpoly : 24097/10000*t + 67938/10000 ≤ 69/10*(1 + 28/83*t + (28/83*t)^2/2) := by
    nlinarith [sq_nonneg (t - 3/20), sq_nonneg (t - 1/10), ht]
  rw [neg_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  nlinarith

theorem decay_upper : decay ≤ 34/100 := by
  have hr := r_bounds
  have ha := α_bounds
  have hexp : (1/(584/1000):ℝ) ≤ Real.exp (53856/100000) := by
    have h := Real.sum_le_exp_of_nonneg (x := (53856/100000:ℝ)) (by norm_num) 8
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    norm_num
    linarith
  have hlog : -(53856/100000:ℝ) ≤ Real.log α := by
    rw [Real.le_log_iff_exp_le α_pos, Real.exp_neg]
    have hpos := Real.exp_pos (53856/100000:ℝ)
    rw [inv_le_comm₀ hpos α_pos]
    calc α⁻¹ ≤ (584/1000:ℝ)⁻¹ := (inv_le_inv₀ α_pos (by norm_num)).mpr ha.1.le
      _ = 1/(584/1000) := by norm_num
      _ ≤ _ := hexp
  unfold decay
  rw [div_le_iff₀ r_pos]
  linarith

theorem exp_start : Real.exp (decay * x0) ≤ 14897/10000 := by
  have hd := decay_upper
  have hx : decay * x0 ≤ 39848/100000 := by
    unfold x0
    nlinarith
  have e := Real.exp_bound' (x := (39848/100000:ℝ)) (by norm_num) (by norm_num) (n := 8)
    (by norm_num)
  have he : Real.exp (39848/100000:ℝ) ≤ 14897/10000 :=
    e.trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
  exact (Real.exp_le_exp.mpr hx).trans he

/-- tailW at the tilt scale `RowZeroBallotTilt.ρ`. -/
theorem tailW_tilt (n : ℕ) (hn : 1493 ≤ n) :
    RowZeroBallotConvolution.mass RowZeroBallotConvolution.W ρ n ≤
      750 * RowZeroBallotConvolution.rate n := by
  have hα := α_pos
  have hr := r_pos
  have hnR : (1493:ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n:ℝ)*√(n:ℝ) := by
    have : (0:ℝ) < n := by linarith
    positivity
  set K1 : ℝ := 33*(x0+1)/(n*√(n:ℝ)) with hK1
  have hK1n : 0 ≤ K1 := by rw [hK1]; unfold x0; positivity
  let G : ℕ → ℝ := fun k => if 0 ≤ x0 + height n k then
    K1 * (x0 + height n k + α) * Real.exp (-decay * height n k) else 0
  have hG : ∀ k, 0 ≤ G k := by
    intro k
    simp only [G]
    split_ifs with h
    · have : 0 ≤ x0 + height n k + α := by linarith
      positivity
    · exact le_rfl
  -- each terminal cell
  have term : ∀ k ∈ range (n+1),
      (FullHorizonOccupancy.ballotCount weakGate n k : ℝ) / ρ^n ≤ G k := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [cell_mass n k hkn]
    have c := mul_le_mul_of_nonneg_right (cell_le n k hn)
      (Real.exp_pos (-decay * height n k)).le
    refine c.trans (le_of_eq ?_)
    simp only [G]
    split_ifs
    · rw [hK1]; ring
    · ring
  have hmass : RowZeroBallotConvolution.mass RowZeroBallotConvolution.W ρ n ≤
      ∑ k ∈ range (n+1), G k := by
    unfold RowZeroBallotConvolution.mass
    rw [W_eq, Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum term
  -- the first admissible terminal class
  set k0 : ℕ := ⌈((n:ℝ) - x0)/r⌉₊ with hk0
  have below : ∀ k < k0, G k = 0 := by
    intro k hk
    have h := Nat.lt_ceil.mp hk
    rw [lt_div_iff₀ hr] at h
    have : ¬ (0 ≤ x0 + height n k) := by unfold height; intro h'; linarith
    simp only [G, this, ite_false]
  set t : ℝ := x0 + height n k0 with ht
  have ht0 : 0 ≤ t := by
    have h := Nat.le_ceil (((n:ℝ) - x0)/r)
    rw [← hk0, div_le_iff₀ hr] at h
    rw [ht]; unfold height; linarith
  set E0 : ℝ := Real.exp (-decay * height n k0) with hE0
  have shift : ∀ j : ℕ, G (k0+j) = K1 * E0 * ((t + α) + j*r) * α^j := by
    intro j
    have hh : height n (k0+j) = height n k0 + j*r := by unfold height; push_cast; ring
    have hpos : 0 ≤ x0 + height n (k0+j) := by
      rw [hh]
      have : 0 ≤ (j:ℝ)*r := by positivity
      linarith
    have hexp : Real.exp (-decay * height n (k0+j)) = E0 * α^j := by
      rw [hh, hE0, ← exp_decayr, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    simp only [G, hpos, ite_true, hexp]
    rw [hh, ht]
    ring
  have hsum : ∑ k ∈ range (n+1), G k ≤ K1 * E0 * ((t+α)/(1-α) + r*α/(1-α)^2) := by
    calc
      _ ≤ ∑ k ∈ range (k0 + (n+1)), G k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun k _ _ => hG k)
      _ = ∑ j ∈ range (n+1), G (k0+j) := by
        rw [Finset.sum_range_add, Finset.sum_eq_zero (fun k hk => below k (mem_range.mp hk)),
          zero_add]
      _ = K1 * E0 * ∑ j ∈ range (n+1), ((t + α) + j*r) * α^j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [shift j]
        ring
      _ ≤ K1 * E0 * ((t+α)/(1-α) + r*α/(1-α)^2) := by
        apply mul_le_mul_of_nonneg_left (geom (t+α) (by linarith) (n+1))
        positivity
  have hE0split : E0 = Real.exp (decay * x0) * Real.exp (-decay * t) := by
    rw [hE0, ← Real.exp_add]
    congr 1
    rw [ht]
    ring
  have hshape := shape t ht0
  have hstart := exp_start
  have hfinal : K1 * E0 * ((t+α)/(1-α) + r*α/(1-α)^2) ≤ K1 * ((14897/10000) * (69/10)) := by
    rw [hE0split]
    calc
      _ = K1 * (Real.exp (decay * x0) *
          (Real.exp (-decay * t) * ((t+α)/(1-α) + r*α/(1-α)^2))) := by ring
      _ ≤ K1 * ((14897/10000) * (69/10)) := mul_le_mul_of_nonneg_left (
        mul_le_mul hstart hshape (by
          have : 0 < 1 - α := by linarith [α_bounds.2]
          have : 0 ≤ t + α := by linarith
          positivity) (by norm_num)) hK1n
  have hK : K1 * ((14897/10000) * (69/10)) ≤ 750 * RowZeroBallotConvolution.rate n := by
    rw [hK1]
    unfold RowZeroBallotConvolution.rate x0
    rw [div_mul_eq_mul_div, mul_one_div, div_le_div_iff_of_pos_right hnpos]
    norm_num
  exact hmass.trans (hsum.trans (hfinal.trans hK))

theorem ρ_eq_ballotRho : ρ = RowZeroRotationLower.ballotRho := by
  rw [RowZeroRotationLower.ballotRho_eq]
  change ρ = p ^ (-p) * (1-p) ^ (-(1-p))
  rw [Real.rpow_def_of_pos p_pos, Real.rpow_def_of_pos q_pos, ← Real.exp_add]
  unfold ρ
  congr 1
  ring

/-- **tailW**, the weak-barrier input of `RowZeroBallotBand.inequality_of_tails`, at the
scale `ballotRho` used by `RowZeroRotationLower.inequality_of_upper_tails`. -/
theorem tailW : ∀ n : ℕ, 1493 ≤ n →
    RowZeroBallotConvolution.mass RowZeroBallotConvolution.W
      RowZeroRotationLower.ballotRho n ≤ 750 * RowZeroBallotConvolution.rate n := by
  intro n hn
  rw [← ρ_eq_ballotRho]
  exact tailW_tilt n hn

/-- With tailW discharged, the all-length row-zero ballot bound (E) for `L > 3000`
needs only the tailA input (held by kelvinleung). Size bound only; no Step instance. -/
theorem inequality_of_tailA
    (tailA : ∀ n : ℕ, 1493 ≤ n →
      RowZeroBallotConvolution.mass RowZeroBallotConvolution.A
        RowZeroRotationLower.ballotRho n ≤ (7/4) * RowZeroBallotConvolution.rate n)
    (L : ℕ) (hL : 3000 < L) :
    25 * (∑ j ∈ range (L-15), RowZeroBallotConvolution.A j * RowZeroBallotConvolution.W (L-16-j)) ≤
      16 * RowZeroBallotConvolution.M L :=
  RowZeroRotationLower.inequality_of_upper_tails tailA tailW L hL

end CollatzConjecture.RowZeroBallotTailW

#print axioms CollatzConjecture.RowZeroBallotTailW.tailW_tilt
#print axioms CollatzConjecture.RowZeroBallotTailW.tailW
#print axioms CollatzConjecture.RowZeroBallotTailW.inequality_of_tailA
