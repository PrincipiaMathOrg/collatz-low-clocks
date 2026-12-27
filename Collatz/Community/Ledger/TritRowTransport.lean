import Collatz.Community.Ledger.TritSquareSlope

/-
Prepared for the Principia Collatz project by Fabian Franz with OpenAI ChatGPT.
SPDX-License-Identifier: Apache-2.0

Uses Collatz from the low clocks (Hou, Kolpakov, Kudeba, Shakov,
Ullrich and contributors), the project's port of Lech Mazur's work,
and community modules by jtsonis, uimspeedrun and fabianfranz.
See the upstream NOTICE and CITATION.cff. Adaptations are identified
below. No assertion of either open Collatz step.
-/

/-!
# Transport of individual increases of the odd trit table

Put R_k(y)=(h_{k+1}(y)-h_k(y))/y for odd 0<y<3^k and zero
elsewhere. Here h_k is 3^k times the community Syracuse law.
A row is large at threshold c when R_k(y)>c.

* gale_test. All orbits are bounded iff for every c>0 there
  are arbitrarily late tables with no large row at threshold c.
* gale_persist. Every sufficiently late large row is an unbounded
  vertex. At every further date t its exact t-th odd successor
  still has R_{k+t}>c/2. The result holds for either sign.
* gale_except, gale_witnesses. Away from zero, at all but finitely
  many thresholds the large sets are eventually carried bijectively
  by every odd iterate. If any trajectory escapes, this happens for
  some c>0 with finite nonempty sets of escaping vertices.

The bound needed in gale_test remains open. No effective onset of
the eventual conclusions and no theorem excluding cycles are claimed.
The proof uses gale_transfer for arbitrary finite sets. Omitting their
successors loses only newly entering source mass. Thus all descendants
can be followed at a cost bounded by the same decreasing budget.
-/

namespace CollatzConjecture.Ceiling.TritRowTransport
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

/-!
## Consecutive raw tables tested in one common window

Both signs can be used. The left edge is the old table's cutoff.
-/

noncomputable def galeRow (k y : ℕ) :=
  if Odd y then pulse (k+1) y - pulse k y else 0

noncomputable def galeTest (σ : ℝ) (k : ℕ) (g : ℕ → ℝ) :=
  σ * (oddReading (k+1) g - oddReading k g)

lemma gale_off (d : 3^k ≤ y) : galeRow k y = 0 := by
  have v : k+1 ≤ kk y := by
    apply Nat.lt_of_not_ge
    intro e
    exact d.not_gt ((level_top y).trans_le (Nat.pow_le_pow_right (by decide) e))
  simp [galeRow,pulse_out v,pulse_boundary d]

theorem gale_raw (k y : ℕ) :
    galeRow k y =
      if y < 3^k ∧ Odd y then (h (k+1) y - h k y) / (y:ℝ) else 0 := by
  by_cases d : y < 3^k
  · by_cases o : Odd y
    · have l : 0 < k := Nat.pos_of_ne_zero (fun e => by
        subst k
        exact (Nat.not_lt.mpr o.pos) (show y < 1 from d))
      have c := (fits_trits l).mpr d
      simp only [galeRow,ite_eq_left o,ite_eq_left (And.intro d o),pulse_inside c,
        pulse_inside (Nat.le_succ_of_le c),sub_sub_sub_cancel_right,hRow,sub_div]
    simp [galeRow,o]
  simp [gale_off (le_of_not_gt d),d]

theorem gale_rows (σ : ℝ) (k : ℕ) (g : ℕ → ℝ) :
    galeTest σ k g = ∑ y ∈ range (3^k), g y * (σ * galeRow k y) := by
  rw [galeTest,oddReading,oddReading,finite_defect
    (a:=3^k) (fun y d => by
      have v : k+1 ≤ kk y := by
        apply Nat.lt_of_not_ge
        intro e
        exact d.not_gt ((level_top y).trans_le (Nat.pow_le_pow_right (by decide) e))
      simp [pulse_out v]) (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_succ k)),
    ← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases o : Odd y
  · simp only [galeRow,ite_eq_left o]
    ring
  simp [galeRow,o]

theorem gale_origins (σ : ℝ) (k : ℕ) (g : ℕ → ℝ) :
    galeTest σ k g = ∑ x ∈ range (3^k), g (foilFront k x) * (σ * swellEdge k x) := by
  rw [galeTest,pulse_transport,pulse_transport,
    ← (foil_line_sum (k+1) _).tsum_sub (foil_line_sum k _)]
  simp_rw [← sub_mul,foil_single]
  rw [tsum_eq_sum (s:=range (3^k)) (fun x hx => by
    rw [foil_off (le_of_not_gt (mt mem_range.mpr hx)),mul_zero]),mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm .. 

theorem gale_renewal (σ : ℝ) (k : ℕ) (g : ℕ → ℝ) :
    galeTest σ (k+1) g = galeTest σ k (nextReading g) +
      ∑ x ∈ Ico (3^k) (3^(k+1)), g (oddStem x) * (σ * newTrit 0 x) := by
  rw [galeTest,galeTest,odd_renewal,odd_renewal k g]
  simp_rw [← mul_left_comm σ (g _) (newTrit 0 _),← mul_sum,
    sum_Ico_eq_sub _ (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_succ k))]
  ring

end CollatzConjecture.Ceiling.TritRowTransport

namespace CollatzConjecture.Ceiling.TritRowTransport
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

noncomputable def galeMass (σ : ℝ) (k y : ℕ) := max (σ * galeRow k y) 0

noncomputable def galeTotal (σ : ℝ) (k : ℕ) :=
  ∑ y ∈ range (3^k), galeMass σ k y

noncomputable def galeHit (σ : ℝ) (k : ℕ) (S : Finset ℕ) :=
  ∑ y ∈ S, galeMass σ k y

noncomputable def galeMask (σ : ℝ) (k : ℕ) (S : Finset ℕ) (y : ℕ) : ℝ :=
  if y ∉ S ∧ 0 < σ * galeRow k y then 1 else 0

lemma gale_nonneg (σ : ℝ) (k y : ℕ) : 0 ≤ galeMass σ k y := le_max_right _ _

lemma gale_mask_range (σ : ℝ) (k : ℕ) (S : Finset ℕ) (y : ℕ) :
    galeMask σ k S y ∈ Set.Icc (0:ℝ) 1 := by
  unfold galeMask
  split <;> simp

lemma gale_mask_zero (σ : ℝ) (k : ℕ) (h : y ∈ S) : galeMask σ k S y = 0 := by
  simp [galeMask,h]

lemma gale_mask_value (σ : ℝ) (k : ℕ) (S : Finset ℕ) (y : ℕ) :
    galeMask σ k S y * (σ * galeRow k y) =
      galeMass σ k y - (if y ∈ S then galeMass σ k y else 0) := by
  by_cases a : y ∈ S
  · simp [gale_mask_zero σ k a,a]
  by_cases b : 0 < σ * galeRow k y
  · simp [galeMask,galeMass,a,b,max_eq_left b.le]
  simp [galeMask,galeMass,a,b,max_eq_right (le_of_not_gt b)]

lemma gale_hit_eq (σ : ℝ) (k : ℕ) (S : Finset ℕ) :
    (∑ y ∈ range (3^k), if y ∈ S then galeMass σ k y else 0) = galeHit σ k S := by
  rw [← sum_filter,galeHit]
  apply sum_subset (fun _ q => (mem_filter.mp q).2)
  intro x hx f
  have t := le_of_not_gt (fun h => f (mem_filter.mpr ⟨mem_range.mpr h,hx⟩))
  simp [galeMass,gale_off t]

lemma gale_mask (σ : ℝ) (k : ℕ) (S : Finset ℕ) :
    galeTest σ k (galeMask σ k S) = galeTotal σ k - galeHit σ k S := by
  rw [gale_rows]
  simp_rw [gale_mask_value,sum_sub_distrib,gale_hit_eq,galeTotal]

lemma gale_mul (v : a₁ ∈ Set.Icc (0:ℝ) 1) (a₂ : ℝ) :
    a₁ * a₂ ≤ max a₂ 0 := by
  rcases le_total a₂ 0 with j|j
  · exact (mul_nonpos_of_nonneg_of_nonpos v.1 j).trans (le_max_right ..)
  exact (mul_le_of_le_one_left j v.2).trans (le_max_left ..)

lemma gale_dual (σ : ℝ) (k : ℕ) (v : ∀ y, F y ∈ Set.Icc (0:ℝ) 1)
    (j : ∀ y ∈ S, F y = 0) :
    galeTest σ k F ≤ galeTotal σ k - galeHit σ k S := by
  rw [gale_rows,galeTotal,← gale_hit_eq,← sum_sub_distrib]
  refine sum_le_sum fun y _ => ?_
  by_cases h : y ∈ S
  · simp [h,j y h]
  rw [ite_eq_right h,sub_zero]
  exact gale_mul (v y) _

lemma gale_total_zero (σ : ℝ) (k : ℕ) : 0 ≤ galeTotal σ k :=
  sum_nonneg fun _ _ => gale_nonneg .. 

lemma gale_removed (σ : ℝ) (k : ℕ) (S : Finset ℕ) :
    galeHit σ k S ≤ galeTotal σ k := by
  rw [← gale_hit_eq,galeTotal]
  exact sum_le_sum fun y _ => by split <;> first | exact le_rfl | exact gale_nonneg ..

end CollatzConjecture.Ceiling.TritRowTransport

namespace CollatzConjecture.Ceiling.TritRowTransport
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

/-- Only sources with the chosen sign can increase the complementary sum. -/
noncomputable def galeSource (σ : ℝ) (x : ℕ) := max (σ * newTrit 0 x) 0

noncomputable def galeTail (σ : ℝ) (k : ℕ) :=
  (∑' x, galeSource σ x) - ∑ x ∈ range (3^k), galeSource σ x

noncomputable def galeBudget (σ : ℝ) (k : ℕ) :=
  galeTotal σ k + galeTail σ k

lemma gale_summable (σ : ℝ) : Summable (galeSource σ) := by
  refine Summable.of_nonneg_of_le (fun _ => le_max_right ..) (fun x => ?_)
    (newTrit_first.mul_left σ).norm
  exact max_le (le_abs_self _) (norm_nonneg _)

lemma gale_tail_nonneg (σ : ℝ) (k : ℕ) : 0 ≤ galeTail σ k :=
  sub_nonneg.mpr ((gale_summable σ).sum_le_tsum _ (fun _ _ => le_max_right ..))

lemma gale_tail_zero (σ : ℝ) : Tendsto (galeTail σ) atTop (𝓝 0) := by
  have t : Tendsto (fun n : ℕ => (3:ℕ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have f := ((gale_summable σ).hasSum.tendsto_sum_nat.comp t).const_sub (∑' x, galeSource σ x)
  rw [sub_self] at f
  exact f

lemma gale_next (v : ∀ y, F y ∈ Set.Icc (0:ℝ) 1) (y : ℕ) :
    nextReading F y ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (factor_pos _).le (v _).1,
   (mul_le_of_le_one_left (v _).1 (factor_le _)).trans (v _).2⟩

lemma gale_shell (σ : ℝ) (k : ℕ) (v : ∀ y, F y ∈ Set.Icc (0:ℝ) 1) :
    galeTest σ (k+1) F ≤ galeTest σ k (nextReading F) +
      (galeTail σ k - galeTail σ (k+1)) := by
  rw [gale_renewal]
  refine add_le_add le_rfl (le_trans (b:=∑ x ∈ Ico (3^k) (3^(k+1)), galeSource σ x)
    (sum_le_sum fun _ _ => gale_mul (v _) _) (le_of_eq ?_))
  rw [galeTail,galeTail,sum_Ico_eq_sub _ (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_succ k))]
  ring

/-- All excluded rows move together. No injectivity of their successor map is required. -/
theorem gale_transfer (σ : ℝ) (k : ℕ) (S : Finset ℕ) :
    galeBudget σ (k+1) - galeHit σ (k+1) (S.image oddAdvance) ≤
      galeBudget σ k - galeHit σ k S := by
  let G := galeMask σ (k+1) (S.image oddAdvance)
  have v := gale_mask_range σ (k+1) (S.image oddAdvance)
  have h := gale_shell σ k v
  have q : ∀ y ∈ S, nextReading G y = 0 := by
    intro y e
    unfold nextReading G
    rw [gale_mask_zero _ _ (mem_image_of_mem _ e),mul_zero]
  have z := gale_dual σ k (gale_next v) q
  rw [gale_mask] at h
  unfold galeBudget
  linarith

lemma gale_anti (σ : ℝ) : Antitone (galeBudget σ) := by
  apply antitone_nat_of_succ_le
  intro k
  simpa [galeHit] using gale_transfer σ k ∅

lemma gale_budget_pos (σ : ℝ) (k : ℕ) : 0 ≤ galeBudget σ k :=
  add_nonneg (gale_total_zero ..) (gale_tail_nonneg ..)

end CollatzConjecture.Ceiling.TritRowTransport

namespace CollatzConjecture.Ceiling.TritRowTransport
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

noncomputable def galeLimit (σ : ℝ) := ⨅ k, galeBudget σ k

lemma gale_lower (σ : ℝ) : BddBelow (Set.range (galeBudget σ)) :=
  ⟨0,fun _ ⟨_,e⟩ => e ▸ gale_budget_pos ..⟩

lemma gale_event (σ : ℝ) : Tendsto (galeBudget σ) atTop (𝓝 (galeLimit σ)) :=
  tendsto_atTop_ciInf (gale_anti σ) (gale_lower σ)

lemma gale_limit_le (σ : ℝ) (k : ℕ) : galeLimit σ ≤ galeBudget σ k :=
  ciInf_le (gale_lower σ) _

lemma gale_total_limit (σ : ℝ) : Tendsto (galeTotal σ) atTop (𝓝 (galeLimit σ)) := by
  have t := (gale_event σ).sub (gale_tail_zero σ)
  rw [sub_zero] at t
  exact t.congr fun k => add_sub_cancel_right _ _

lemma gale_net : netLimit ≤ galeLimit 1 := by
  refine le_of_tendsto_of_tendsto' swell_increment (gale_total_limit 1) fun k => ?_
  have h := gale_dual (S:=∅) 1 k (F:=fun _ => 1) (fun _ => by simp) (by simp)
  simpa [galeTest,galeHit,swellSigned] using h

/-- A single total loss works for every finite set through all later times. -/
theorem gale_follow (σ : ℝ) (k : ℕ) (S : Finset ℕ) (t : ℕ) :
    galeBudget σ (k+t) - galeHit σ (k+t) (S.image (oddAdvance^[t])) ≤
      galeBudget σ k - galeHit σ k S := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc,Function.iterate_succ',← image_image]
    exact (gale_transfer σ (k+t) _).trans ih

lemma gale_track (σ : ℝ) (k y t : ℕ) :
    galeMass σ k y - (galeBudget σ k - galeLimit σ) ≤
      galeMass σ (k+t) (oddAdvance^[t] y) := by
  have v := gale_follow σ k {y} t
  simp only [galeHit,image_singleton,sum_singleton] at v
  linarith [gale_limit_le σ (k+t)]

lemma gale_coast (σ : ℝ) (l : 0 < C) :
    ∀ᶠ k in atTop, ∀ y t, galeMass σ k y - C < galeMass σ (k+t) (oddAdvance^[t] y) := by
  filter_upwards [(gale_event σ).eventually (gt_mem_nhds (lt_add_of_pos_right (galeLimit σ) l))]
    with k h
  exact fun y t => lt_of_lt_of_le (by linarith) (gale_track σ k y t)

end CollatzConjecture.Ceiling.TritRowTransport

namespace CollatzConjecture.Ceiling.TritRowTransport
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

/-!
## Simultaneous decay on every bounded trajectory

All bounded sources can be charged together. The test on the left
only uses two consecutive trit tables.
-/

noncomputable def galeFate (σ : ℝ) (k x : ℕ) : ℝ :=
  if Bounded x then ‖σ * swellEdge k x‖ else 0

lemma gale_bound (σ : ℝ) (k x : ℕ) :
    ‖σ * swellEdge k x‖ ≤ ‖σ * newTrit 0 x‖ := by
  rw [norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (swell_edge_bound ..) (norm_nonneg _)

lemma gale_fate_cost (σ : ℝ) (k x : ℕ) :
    0 ≤ galeFate σ k x ∧ galeFate σ k x ≤ ‖σ * newTrit 0 x‖ := by
  by_cases q : Bounded x
  · rw [galeFate,ite_eq_left q]
    exact ⟨norm_nonneg _,gale_bound ..⟩
  rw [galeFate,ite_eq_right q]
  exact ⟨le_rfl,norm_nonneg _⟩

lemma gale_fate_zero (σ : ℝ) :
    Tendsto (fun k => ∑' x, galeFate σ k x) atTop (𝓝 0) := by
  rw [← tsum_zero (α:=ℝ) (β:=ℕ)]
  refine tendsto_tsum_of_dominated_convergence (newTrit_first.mul_left σ).norm
    (fun x => ?_) (Eventually.of_forall fun k x => ?_)
  · by_cases q : Bounded x
    · simpa only [galeFate,ite_eq_left q,foil_zero q,mul_zero,norm_zero] using
        ((foil_edge x).const_mul σ).norm
    simp [galeFate,q]
  rw [Real.norm_eq_abs,abs_of_nonneg (gale_fate_cost σ k x).1]
  exact (gale_fate_cost σ k x).2

lemma gale_fate_pay (σ : ℝ) (k : ℕ) (v : ∀ y, F y ∈ Set.Icc (0:ℝ) 1)
    (w : ∀ y, ¬Bounded y → F y = 0) :
    galeTest σ k F ≤ ∑' x, galeFate σ k x := by
  rw [gale_origins]
  have s := Summable.of_nonneg_of_le (fun x => (gale_fate_cost σ k x).1)
    (fun x => (gale_fate_cost σ k x).2) (newTrit_first.mul_left σ).norm
  refine le_trans (sum_le_sum ?_) (s.sum_le_tsum (range (3^k)) (fun x _ => (gale_fate_cost σ k x).1))
  intro x _
  by_cases q : Bounded x
  · rw [galeFate,ite_eq_left q]
    exact (gale_mul (v _) _).trans (max_le (le_abs_self _) (norm_nonneg _))
  rw [foilFront,w _ (escaping_later q (odd_reached x _)),zero_mul]
  exact (gale_fate_cost ..).1

lemma gale_bounded_hit (σ : ℝ) (k : ℕ) (q : ∀ y ∈ S, Bounded y) :
    galeHit σ k S ≤ ∑' x, galeFate σ k x := by
  let g := fun y => if y ∈ S ∧ 0 < σ * galeRow k y then (1:ℝ) else 0
  have v (y : ℕ) : g y ∈ Set.Icc (0:ℝ) 1 := by unfold g;split <;> simp
  have w (y : ℕ) (b : ¬Bounded y) : g y = 0 := by simp [g,mt (q y) b]
  refine le_trans (le_of_eq ?_) (gale_fate_pay σ k v w)
  rw [← gale_hit_eq,gale_rows]
  refine sum_congr rfl fun y _ => ?_
  by_cases a : y ∈ S
  · by_cases b : 0 < σ * galeRow k y
    · simp [g,a,b,galeMass,max_eq_left b.le]
    simp [g,a,b,galeMass,max_eq_right (le_of_not_gt b)]
  simp [g,a]

lemma gale_fade (σ : ℝ) (l : 0 < C) :
    ∀ᶠ k in atTop, ∀ y, Bounded y → galeMass σ k y < C := by
  filter_upwards [(gale_fate_zero σ).eventually (gt_mem_nhds l)] with k h y q
  have a : ∀ x ∈ ({y} : Finset ℕ), Bounded x := by simpa
  simpa only [galeHit,sum_singleton] using (gale_bounded_hit σ k a).trans_lt h

end CollatzConjecture.Ceiling.TritRowTransport

namespace CollatzConjecture.Ceiling.TritRowTransport
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

/-- The mass of any set of bounded vertices is already paid for
in the remaining drop of the decreasing budget. -/
theorem gale_rebate (σ : ℝ) (k : ℕ) (q : ∀ y ∈ S, Bounded y) :
    galeLimit σ ≤ galeBudget σ k - galeHit σ k S := by
  have t := ((gale_event σ).sub (gale_fate_zero σ)).comp (tendsto_add_atTop_nat k)
  rw [sub_zero] at t
  refine le_of_tendsto' t fun i => ?_
  have e : ∀ y ∈ S.image (oddAdvance^[i]), Bounded y := by
    intro y h
    obtain ⟨x,g,rfl⟩ := mem_image.mp h
    exact (ancestor_bounded (clock_reach odd_advance_clock x i)).mp (q x g)
  change galeBudget σ (i+k) - (∑' x, galeFate σ (i+k) x) ≤ _
  rw [Nat.add_comm i k]
  exact (sub_le_sub_left (gale_bounded_hit σ (k+i) e) _).trans (gale_follow σ k S i)

theorem gale_one (σ : ℝ) (k : ℕ) (q : Bounded y) :
    galeMass σ k y ≤ galeBudget σ k - galeLimit σ := by
  have a : ∀ x ∈ ({y} : Finset ℕ), Bounded x := by simpa
  have g := gale_rebate σ k a
  simp only [galeHit,sum_singleton] at g
  linarith

theorem gale_finite (σ : ℝ) (k : ℕ) (q : ∀ y < 3^k, Bounded y) :
    galeLimit σ ≤ galeTail σ k := by
  have a : ∀ x ∈ range (3^k), Bounded x := by simpa using q
  simpa only [galeBudget,galeTotal,galeHit,add_sub_cancel_left] using gale_rebate σ k a

theorem gale_zero (σ : ℝ) (q : NoDivergentOrbit) : galeLimit σ = 0 := by
  have b (x : ℕ) : Bounded x := by
    by_contra v
    exact v (q x (escaping_pos v))
  exact le_antisymm
    (ge_of_tendsto' (gale_tail_zero σ) (fun k => gale_finite σ k (fun y _ => b y)))
    (ge_of_tendsto' (gale_event σ) (gale_budget_pos σ))

theorem gale_small_iff : galeLimit 1 = 0 ↔ NoDivergentOrbit := by
  refine ⟨fun h x _ => ?_,gale_zero 1⟩
  by_contra v
  exact (net_pos v).not_ge (gale_net.trans_eq h)

/-- Every positive row of fixed size is eventually a genuine
escaping vertex, and remains visible at its exact odd dates forever. -/
theorem gale_persist (σ : ℝ) (l : 0 < C) :
    ∀ᶠ k in atTop, ∀ y, C ≤ galeMass σ k y →
      ¬Bounded y ∧ ∀ t, C/2 < galeMass σ (k+t) (oddAdvance^[t] y) := by
  filter_upwards [(gale_event σ).eventually (gt_mem_nhds
    (lt_add_of_pos_right (galeLimit σ) (half_pos l)))] with k h y p
  exact ⟨fun q => (gale_one σ k q).not_gt (by linarith),
    fun t => lt_of_lt_of_le (by linarith) (gale_track σ k y t)⟩

end CollatzConjecture.Ceiling.TritRowTransport

namespace CollatzConjecture.Ceiling.TritRowTransport
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

/-- The descendants of one finite table capture all later positive
changes up to the as-yet unused source budget of that table. -/
theorem gale_capture (σ : ℝ) (m t : ℕ) :
    galeBudget σ (m+t) -
      galeHit σ (m+t) ((range (3^m)).image (oddAdvance^[t])) ≤ galeTail σ m := by
  simpa only [galeHit,galeBudget,galeTotal,add_sub_cancel_left] using
    gale_follow σ m (range (3^m)) t

lemma gale_cover (σ : ℝ) (m k : ℕ) :
    ∃ S : Finset ℕ, S.card ≤ 3^m ∧ galeTotal σ k - galeHit σ k S ≤ galeTail σ m := by
  rcases le_total k m with a|a
  · refine ⟨range (3^k),by rw [card_range];exact Nat.pow_le_pow_right (by decide) a,?_⟩
    rw [galeTotal,galeHit,sub_self]
    exact gale_tail_nonneg ..
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le a
  refine ⟨(range (3^m)).image (oddAdvance^[t]),card_image_le.trans (card_range _).le,le_trans ?_ (gale_capture σ m t)⟩
  exact sub_le_sub (le_add_of_nonneg_right (gale_tail_nonneg ..)) le_rfl

lemma gale_height (u : 0 ≤ C) (h : ∀ y, galeMass a₁ k y ≤ C) (m : ℕ) :
    galeTotal a₁ k ≤ (3:ℝ)^m * C + galeTail a₁ m := by
  obtain ⟨S,g,b⟩ := gale_cover a₁ m k
  have t : galeHit a₁ k S ≤ (3:ℝ)^m * C := by
    refine le_trans (sum_le_sum (s:=S) fun y _ => h y) ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast g) u
  linarith

theorem gale_positive (e : 0 < galeLimit a₁) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, ∃ y, c < galeMass a₁ k y := by
  obtain ⟨m,h⟩ := ((gale_tail_zero a₁).eventually (gt_mem_nhds (half_pos e))).exists
  let c := (galeLimit a₁/4) / (3:ℝ)^m
  have u : 0 < c := by unfold c;positivity
  refine ⟨c,u,?_⟩
  filter_upwards [(gale_total_limit a₁).eventually
    (lt_mem_nhds (show 3*(galeLimit a₁/4) < galeLimit a₁ by linarith))] with k g
  by_contra! p
  have t := gale_height u.le p m
  rw [show (3:ℝ)^m*c=galeLimit a₁/4 from mul_div_cancel₀ _ (by positivity)] at t
  linarith

end CollatzConjecture.Ceiling.TritRowTransport

namespace CollatzConjecture.Ceiling.TritRowTransport
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

/-- Finite test. Only positive increases of old odd rows count. -/
def GaleSmall :=
  ∀ c : ℝ, 0 < c → ∀ M : ℕ, ∃ k ≥ M, ∀ y < 3^k, Odd y →
    h (k+1) y - h k y ≤ c*(y:ℝ)

lemma gale_unit (o : Odd y) (r : y < 3^k) (v : 0 ≤ C) :
    galeMass 1 k y ≤ C ↔ h (k+1) y - h k y ≤ C*(y:ℝ) := by
  rw [galeMass,gale_raw,ite_eq_left (And.intro r o),one_mul,max_le_iff,
    and_iff_left v,div_le_iff₀ (by exact_mod_cast o.pos)]

lemma gale_unit_hot (v : 0 < C) (a : C < galeMass 1 k y) :
    y < 3^k ∧ Odd y ∧ C*(y:ℝ) < h (k+1) y - h k y := by
  by_cases d : y < 3^k ∧ Odd y
  · exact ⟨d.1,d.2,lt_of_not_ge (mt (gale_unit d.2 d.1 v.le).mpr a.not_ge)⟩
  have t : galeMass 1 k y = 0 := by simp [galeMass,gale_raw,d]
  exact ((v.trans a).ne t.symm).elim

theorem gale_dichotomy (p : ¬Bounded x) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop,
      (∃ y, c < galeMass 1 k y) ∧
      ∀ y, c ≤ galeMass 1 k y → ¬Bounded y ∧
        ∀ t, c/2 < galeMass 1 (k+t) (oddAdvance^[t] y) := by
  obtain ⟨c,l,h⟩ := gale_positive ((net_pos p).trans_le gale_net)
  exact ⟨c,l,h.and (gale_persist 1 l)⟩

theorem gale_test : GaleSmall ↔ NoDivergentOrbit := by
  constructor
  · intro test x _
    by_contra v
    obtain ⟨c,l,h⟩ := gale_dichotomy v
    obtain ⟨M,q⟩ := eventually_atTop.mp h
    obtain ⟨k,g,b⟩ := test c l M
    obtain ⟨y,d⟩ := (q k g).1
    obtain ⟨t,o,e⟩ := gale_unit_hot l d
    exact e.not_ge (b y t o)
  intro h c l M
  obtain ⟨k,u,v⟩ := ((eventually_ge_atTop M).and (gale_fade 1 l)).exists
  exact ⟨k,u,fun y r o => (gale_unit o r l.le).mp (v y (h y o.pos)).le⟩

end CollatzConjecture.Ceiling.TritRowTransport

namespace CollatzConjecture.Ceiling.TritRowTransport
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

/-!
## Along a fixed orbit the mass has finite variation

It is the difference of two decreasing, nonnegative quantities.
-/

noncomputable def galeLine (σ : ℝ) (m x t : ℕ) :=
  galeMass σ (m+t) (oddAdvance^[t] x)

noncomputable def galeRest (σ : ℝ) (m x t : ℕ) :=
  galeBudget σ (m+t) - galeLine σ m x t

noncomputable def galeEnd (σ : ℝ) (m x : ℕ) :=
  galeLimit σ - ⨅ t, galeRest σ m x t

lemma gale_rest_anti (σ : ℝ) (m x : ℕ) : Antitone (galeRest σ m x) := by
  apply antitone_nat_of_succ_le
  intro t
  have v := gale_transfer σ (m+t) {oddAdvance^[t] x}
  simp only [galeHit,image_singleton,sum_singleton] at v
  simpa only [galeRest,galeLine,Function.iterate_succ_apply',Nat.add_assoc] using v

lemma gale_rest_nonneg (σ : ℝ) (m x t : ℕ) : 0 ≤ galeRest σ m x t := by
  apply sub_nonneg.mpr
  have h := gale_removed σ (m+t) {oddAdvance^[t] x}
  simp only [galeHit,sum_singleton] at h
  exact h.trans (le_add_of_nonneg_right (gale_tail_nonneg ..))

lemma gale_line_limit (σ : ℝ) (m x : ℕ) :
    Tendsto (galeLine σ m x) atTop (𝓝 (galeEnd σ m x)) := by
  have b : BddBelow (Set.range (galeRest σ m x)) :=
    ⟨0,fun _ ⟨_,e⟩ => e ▸ gale_rest_nonneg ..⟩
  have s := tendsto_atTop_ciInf (gale_rest_anti σ m x) b
  refine (((gale_event σ).comp (tendsto_add_atTop_nat m)).sub s).congr fun t => ?_
  simp only [Function.comp_apply,Nat.add_comm t m,galeRest,sub_sub_cancel]

lemma gale_outside (σ : ℝ) (m t : ℕ)
    (b : y ∉ (range (3^m)).image (oddAdvance^[t])) :
    galeMass σ (m+t) y ≤ galeTail σ m := by
  let S := (range (3^m)).image (oddAdvance^[t])
  change y ∉ S at b
  have q : galeMass σ (m+t) y + galeHit σ (m+t) S ≤ galeTotal σ (m+t) := by
    simpa only [galeHit,sum_insert b] using gale_removed σ (m+t) (insert y S)
  have f : galeBudget σ (m+t) - galeHit σ (m+t) S ≤ galeTail σ m :=
    gale_capture σ m t
  rw [galeBudget] at f
  linarith [gale_tail_nonneg σ (m+t)]

lemma gale_from (v : galeTail a₁ m < galeMass a₁ (m+t) y) :
    ∃ x ∈ range (3^m), oddAdvance^[t] x = y :=
  mem_image.mp (Classical.byContradiction fun b => v.not_ge (gale_outside _ _ _ b))

end CollatzConjecture.Ceiling.TritRowTransport

namespace CollatzConjecture.Ceiling.TritRowTransport
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

/-- Finitely many orbits can have only finitely many first mergers. -/
lemma gale_merge (x y : ℕ) :
    ∀ᶠ i in atTop, ∀ t : ℕ, oddAdvance^[t+i] x = oddAdvance^[t+i] y →
      oddAdvance^[i] x = oddAdvance^[i] y := by
  by_cases q : ∃ n, oddAdvance^[n] x = oddAdvance^[n] y
  · obtain ⟨n,h⟩ := q
    filter_upwards [eventually_ge_atTop n] with i v t _
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le v
    rw [add_comm,Function.iterate_add_apply,Function.iterate_add_apply,h]
  exact Eventually.of_forall fun _ _ e => (q ⟨_,e⟩).elim

lemma gale_merge_finite (S : Finset ℕ) :
    ∀ᶠ i in atTop, ∀ x ∈ S, ∀ y ∈ S, ∀ t : ℕ,
      oddAdvance^[t+i] x = oddAdvance^[t+i] y → oddAdvance^[i] x = oddAdvance^[i] y :=
  (eventually_all_finset _).mpr fun x _ =>
    (eventually_all_finset _).mpr fun y _ => gale_merge x y

lemma gale_separate (v : galeEnd a₁ m x ≠ C) :
    ∀ᶠ i in atTop, C < galeLine a₁ m x i ↔ C < galeEnd a₁ m x := by
  rcases lt_or_gt_of_ne v with h|h
  · filter_upwards [(gale_line_limit a₁ m x).eventually (gt_mem_nhds h)] with i e
    exact iff_of_false e.not_gt h.not_gt
  filter_upwards [(gale_line_limit a₁ m x).eventually (lt_mem_nhds h)] with i e
  exact iff_of_true e h

def galeHot (σ c : ℝ) (k : ℕ) := {y : ℕ | c < galeMass σ k y}

/-- At any threshold avoiding the relevant finite list of limits,
all subsequent odd maps eventually give exact bijections of the large rows. -/
theorem gale_stable (h : galeTail a₁ m < C)
    (v : ∀ x ∈ range (3^m), galeEnd a₁ m x ≠ C) :
    ∀ᶠ k in atTop, ∀ t : ℕ, Set.BijOn (oddAdvance^[t])
      (galeHot a₁ C k) (galeHot a₁ C (k+t)) := by
  let S := range (3^m)
  obtain ⟨M,p⟩ := eventually_atTop.mp (gale_merge_finite S)
  have f : ∀ᶠ i in atTop, ∀ x ∈ S, C < galeLine a₁ m x i ↔ C < galeEnd a₁ m x :=
    (eventually_all_finset S).mpr fun x q => gale_separate (v x q)
  obtain ⟨L,q⟩ := eventually_atTop.mp f
  filter_upwards [eventually_ge_atTop (m+M+L)] with k b t
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ k by omega)
  have e : ∀ j, ∀ y ∈ galeHot a₁ C (m+j), ∃ x ∈ S, oddAdvance^[j] x = y :=
    fun j _ b => gale_from (h.trans b)
  have r (x) (u : x ∈ S) :
      oddAdvance^[i] x ∈ galeHot a₁ C (m+i) ↔
      oddAdvance^[t] (oddAdvance^[i] x) ∈ galeHot a₁ C (m+i+t) := by
    rw [← Function.iterate_add_apply,Nat.add_assoc,Nat.add_comm i t]
    exact (q i (by omega) x u).trans (q (t+i) (by omega) x u).symm
  refine ⟨?_,?_,?_⟩
  · intro y z
    obtain ⟨x,u,rfl⟩ := e i y z
    exact (r x u).mp z
  · intro y a z d g
    obtain ⟨x,u,rfl⟩ := e i y a
    obtain ⟨w,j,rfl⟩ := e i z d
    rw [← Function.iterate_add_apply,← Function.iterate_add_apply] at g
    exact p i (by omega) x u w j t g
  intro y z
  rw [Nat.add_assoc,Nat.add_comm i t] at z
  obtain ⟨x,u,rfl⟩ := e (t+i) y z
  rw [Function.iterate_add_apply] at z ⊢
  refine ⟨_,(r x u).mpr ?_,rfl⟩
  rwa [Nat.add_assoc,Nat.add_comm i t]

end CollatzConjecture.Ceiling.TritRowTransport

namespace CollatzConjecture.Ceiling.TritRowTransport
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

/-- In every interval bounded away from zero there are only finitely
many thresholds for which eventual exact transport could fail. -/
theorem gale_except (σ : ℝ) (u : 0 < C) :
    ∃ B : Finset ℝ, ∀ c ≥ C, c ∉ B →
      ∀ᶠ k in atTop, ∀ t : ℕ, Set.BijOn (oddAdvance^[t])
        (galeHot σ c k) (galeHot σ c (k+t)) := by
  obtain ⟨m,h⟩ := ((gale_tail_zero σ).eventually (gt_mem_nhds u)).exists
  refine ⟨(range (3^m)).image (galeEnd σ m),fun c e b => gale_stable (h.trans_le e) ?_⟩
  exact fun x p r => b (mem_image.mpr ⟨x,p,r⟩)

lemma gale_threshold (σ : ℝ) (u : 0 < a₁) (q : a₁ < a₂) :
    ∃ c ∈ Set.Ioo a₁ a₂, ∀ᶠ k in atTop,
      (∀ y ∈ galeHot σ c k, ¬Bounded y) ∧
      ∀ t : ℕ, Set.BijOn (oddAdvance^[t]) (galeHot σ c k) (galeHot σ c (k+t)) := by
  obtain ⟨B,h⟩ := gale_except σ u
  obtain ⟨c,e,b⟩ := (Set.Ioo_infinite q).exists_notMem_finset B
  refine ⟨c,e,?_⟩
  filter_upwards [h c e.1.le b,gale_fade σ (u.trans e.1)] with k r v
  exact ⟨fun y g p => (v y p).not_gt g,r⟩

lemma gale_hot_finite (σ : ℝ) (k : ℕ) (u : 0 < C) :
    (galeHot σ C k).Finite := by
  refine (finite_toSet (range (3^k))).subset ?_
  intro y e
  apply mem_range.mpr
  by_contra! p
  have g : galeMass σ k y = 0 := by simp [galeMass,gale_off p]
  exact ((show C < galeMass σ k y from e).trans_eq g).not_ge u.le

theorem gale_witnesses (p : ¬Bounded x) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, (galeHot 1 c k).Finite ∧
      (galeHot 1 c k).Nonempty ∧ (∀ y ∈ galeHot 1 c k, ¬Bounded y) ∧
      ∀ t : ℕ, Set.BijOn (oddAdvance^[t]) (galeHot 1 c k) (galeHot 1 c (k+t)) := by
  obtain ⟨u,l,h⟩ := gale_positive ((net_pos p).trans_le gale_net)
  obtain ⟨c,q,f⟩ := gale_threshold 1 (half_pos l) (half_lt_self l)
  have w := (half_pos l).trans q.1
  refine ⟨c,w,?_⟩
  filter_upwards [h,f] with k v e
  obtain ⟨y,g⟩ := v
  exact ⟨gale_hot_finite _ _ w,⟨y,q.2.trans g⟩,e⟩

end CollatzConjecture.Ceiling.TritRowTransport
