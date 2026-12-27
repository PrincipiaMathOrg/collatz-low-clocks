import Collatz.Community.Ledger.PositiveStopLaw
import Collatz.Community.Ledger.CertifiedTargetMargin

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
# A finite first-stop criterion with explicit error for the two-parent test

For the ordinary target expression T_K of LocalVisitTests.
Uses PositiveStopLaw (following Matthew Hart), CertifiedTargetMargin,
and the project's explicit trit estimates by jtsonis based on work
of Lech Mazur. DeltaStop is the bottom interval and the slow sites
of PassageCount, based on the approach of Eric Hou.

* jetty_uniform. For any test bounded by one and of finite support,
  the sum of tilted weights on starts first stopping at r+1, times
  the test at that stop, differs from the limiting stop integral by
  at most jettyError c r. The bound is uniform even in the support.
* jetty_series, jetty_rate. One summable decreasing error for every
  terminal test, bounded at r by the log moment divided by r+1.
* jetty_arrival. Test whether a further n steps reach {1,2}.
  jettyArrival c r n approximates scale minus the delay at n,
  with no restriction relating n to r.
* jetty_explicit. For r >= 45300 j and j >= 1, the error for DeltaStop
  is at most 270 ledgerC/j^5 + 149600/16^j.
* jetty_certificate. For each fixed K >= 16, one finite sum plus
  the explicit error suffices for the sign of T_K if its deficit
  passes the stated inequality.
* jetty_exact. With r = n = 45300 j the existence of one passing
  index per cutoff is equivalent to Collatz.

The error bound does not assert that these finite sums pass the test.
The constants can be extremely large.
-/

namespace CollatzConjecture.Ceiling.StoppingDateMargin
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicParity ParitySurvivors PositiveStopLaw
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open CertifiedTargetMargin (branches mass_bounds diagonal_bound diagonal_pos diagonal weight active margin parents_count excess_mono_list)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

open Erdos1135.Tao Erdos1135.ND.PositiveDensity in
theorem ledger_oscillation : 0 < ledgerC ∧ PondOsc ledgerC := by
  refine ⟨ledger_bound.1,fun k m p v => ?_⟩
  have r := explicitSyracuseMixing_six m k p v
  have f : ∑ y ∈ range (3^m), |h m y - h k y| =
      3^m * syracFineScaleOscillation k m := by
    unfold syracFineScaleOscillation taoZModPowOscillation
    rw [← sum_range_zmod m,mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [zmodPowFiberSum_syracPMFMassVector_eq_projection v,
      taoZModThreeProjection_natCast]
    unfold h zmodPowFiberAverageScale
    rw [← abs_of_pos (show (0:ℝ) < 3^m by positivity),← abs_mul,
      abs_of_pos (show (0:ℝ) < 3^m by positivity)]
    congr 1
    push_cast
    field_simp
  rw [f]
  exact mul_le_mul_of_nonneg_left (r.trans (div_le_div_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (by positivity))) (by positivity)

end CollatzConjecture.Ceiling.StoppingDateMargin

namespace CollatzConjecture.Ceiling.StoppingDateMargin
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicParity ParitySurvivors PositiveStopLaw
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open CertifiedTargetMargin (branches mass_bounds diagonal_bound diagonal_pos diagonal weight active margin parents_count excess_mono_list)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {w : ℕ → ℕ → ℝ} {b : ℕ → ℝ}

/-- A nonnegative excess forces enough missing starts that the endpoint
W=1 is the worst possible value of the captured mass. -/
lemma deficit_algebra {T d W D m : ℝ} (h : 2 ≤ m)
    (lo : d ≤ W) (hi : W ≤ 1) (t : 0 ≤ T)
    (s : W^2 ≤ m * D) (e : T + D ≤ 2 * (W-d) * (1-d)) :
    1 ≤ m*(1-d) ∧ m*T + 1 + (m*D-W^2) ≤ 2*m*(1-d)^2 := by
  have pm : 0 < m := by linarith
  have q := mul_le_mul_of_nonneg_left e pm.le
  have a : 1 ≤ m*(1-d) := by
    by_contra! r
    have d1 : 0 ≤ 1-d := by linarith
    have d2 : 1 < 2*d := by nlinarith only [r,mul_le_mul_of_nonneg_right h d1]
    have w : 0 ≤ W-d := sub_nonneg.mpr lo
    nlinarith only [q,s,d2,mul_nonneg pm.le t,
      mul_le_mul_of_nonneg_right r.le w,sq_nonneg (1-W)]
  refine ⟨a,?_⟩
  have v : 0 ≤ 2*(m*(1-d))-1-W := by linarith
  nlinarith only [q,mul_nonneg (sub_nonneg.mpr hi) v]

theorem deficit_with_spread (p : DensityList b) (c : CellLaw w) (hr : 1 ≤ R)
    (k : K ≤ 3*R+3) (t : 0 ≤ targetExcess K b) {m : ℝ}
    (h : 2 ≤ m) (q : ((active R).card:ℝ) ≤ m) :
    m * targetExcess K b + 1 + (m * diagonal R (w R) - weight R (w R) ^ 2)
      ≤ 2 * m * (1-b 1)^2 := by
  have s := (margin c R).trans (mul_le_mul_of_nonneg_right q (diagonal_pos p c hr).le)
  obtain ⟨lo,hi⟩ := mass_bounds p c hr
  exact (deficit_algebra h lo hi t s (diagonal_bound p c hr k)).2

theorem deficit (p : DensityList b) (k : 16 ≤ K) (t : 0 ≤ targetExcess K b) :
    (branches K : ℝ) * targetExcess K b + 1 ≤
      2 * branches K * (1-b 1)^2 := by
  obtain ⟨w,c⟩ := has_cell_law
  have h : (2:ℝ) ≤ branches K := by
    exact_mod_cast (show 2 ≤ branches K by unfold branches;omega)
  have r : 1 ≤ (K-1)/3 := by omega
  have q : ((active ((K-1)/3)).card:ℝ) ≤ branches K := Nat.cast_le.mpr (parents_count K)
  have u := deficit_with_spread p c r (by omega) t h q
  exact (le_add_of_nonneg_right (sub_nonneg.mpr ((margin c _).trans
    (mul_le_mul_of_nonneg_right q (diagonal_pos p c r).le)))).trans u

theorem certified_by_density (p : DensityList b) (k : 16 ≤ K)
    (t : 2 * branches K * (1-b 1)^2 ≤ 1) :
    targetExcess K b ≤ 0 := by
  by_contra! a
  have g : 0 < (branches K:ℝ) := by
    exact_mod_cast (show 0 < branches K by unfold branches;omega)
  linarith [deficit p k a.le,mul_pos g a]

end CollatzConjecture.Ceiling.StoppingDateMargin

namespace CollatzConjecture.Ceiling.StoppingDateMargin
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicParity ParitySurvivors PositiveStopLaw
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open CertifiedTargetMargin (branches mass_bounds diagonal_bound diagonal_pos diagonal weight active margin parents_count excess_mono_list)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

/-- The observations at the stop can vary with the truncation date. -/
noncomputable def jettyPart (c : DeltaGate P) (r : ℕ) (f : ℕ → ℝ) (x : ℕ) :=
  if deltaDate c x ≤ r then f (deltaSite c x) else 0

noncomputable def jettyCost (c : DeltaGate P) (r x : ℕ) :=
  flag (r < deltaDate c x) * |supply x| +
    flag (r < deltaDate c (T x)) * deltaMark P x

variable (c : DeltaGate P)

lemma jetty_part (b : ∀ i, |f i| ≤ 1) (r x : ℕ) : |jettyPart c r f x| ≤ 1 := by
  rw [jettyPart]
  split
  · exact b _
  norm_num

lemma jetty_nonneg (r x : ℕ) : 0 ≤ jettyCost c r x :=
  add_nonneg (mul_nonneg (flag_bounds _).1 (abs_nonneg _))
    (mul_nonneg (flag_bounds _).1 (delta_positive _ _))

lemma jetty_sum (r : ℕ) : Summable (jettyCost c r) := by
  refine Summable.of_nonneg_of_le (jetty_nonneg c r) (fun x => ?_)
    (supply_summable.abs.add (delta_mark_sum c))
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (flag_bounds _).2)
    (mul_le_of_le_one_left (delta_positive _ _) (flag_bounds _).2)

lemma jetty_count (N j : ℕ) : ∑ r ∈ range N, flag (r < j) ≤ (j:ℝ) := by
  have e : (range N).filter (fun r => r<j) ⊆ range j :=
    fun _ h => mem_range.mpr (mem_filter.mp h).2
  have g : (∑ r ∈ range N, flag (r < j)) =
      ∑ _r ∈ (range N).filter (fun r => r<j), (1:ℝ) := by
    rw [sum_filter]
    refine sum_congr rfl fun r _ => ?_
    by_cases v : r < j
    · rw [ite_eq_left v,flag_yes v]
    rw [ite_eq_right v,flag_no v]
  rw [g,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast ((card_le_card e).trans_eq (card_range _))

lemma jetty_payment (N x : ℕ) :
    ∑ r ∈ range N, jettyCost c r x ≤ deltaBudget P x := by
  unfold jettyCost
  rw [sum_add_distrib,← sum_mul,← sum_mul,deltaBudget,← mul_assoc,← mul_assoc 601]
  exact add_le_add
    (mul_le_mul_of_nonneg_right ((jetty_count ..).trans (by exact_mod_cast delta_short c x))
      (abs_nonneg _))
    (mul_le_mul_of_nonneg_right ((jetty_count ..).trans
      (by exact_mod_cast (Nat.le_succ _).trans (delta_again c x))) (delta_positive ..))

end CollatzConjecture.Ceiling.StoppingDateMargin

namespace CollatzConjecture.Ceiling.StoppingDateMargin
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicParity ParitySurvivors PositiveStopLaw
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open CertifiedTargetMargin (branches mass_bounds diagonal_bound diagonal_pos diagonal weight active margin parents_count excess_mono_list)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

noncomputable def jettyError (c : DeltaGate P) (r : ℕ) := ∑' x, jettyCost c r x
noncomputable def jettyConstant (P : ℕ → Prop) := ∑' x, deltaBudget P x

variable (c : DeltaGate P)

lemma jetty_nn (r : ℕ) : 0 ≤ jettyError c r := tsum_nonneg (jetty_nonneg c r)

lemma jetty_mono : Antitone (jettyError c) := by
  intro i j l
  have v (x : ℕ) : flag (j < x) ≤ flag (i < x) := by
    by_cases h : j < x
    · rw [flag_yes h,flag_yes (l.trans_lt h)]
    rw [flag_no h]
    exact (flag_bounds _).1
  refine Summable.tsum_le_tsum (fun x => ?_) (jetty_sum c j) (jetty_sum c i)
  exact add_le_add (mul_le_mul_of_nonneg_right (v _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (v _) (delta_positive ..))

lemma jetty_all (N : ℕ) :
    ∑ r ∈ range N, jettyError c r ≤ jettyConstant P := by
  have h (i : ℕ) (_ : i ∈ range N) : Summable (jettyCost c i) := jetty_sum c i
  unfold jettyError
  rw [← Summable.tsum_finsetSum h]
  exact (summable_sum h).tsum_le_tsum (jetty_payment c N) (delta_budget c)

/-- A single summable error schedule for all terminal tests. -/
theorem jetty_series : Summable (jettyError c) :=
  summable_of_sum_range_le (jetty_nn c) (jetty_all c)

lemma jetty_rate (r : ℕ) : ((r+1:ℕ):ℝ)*jettyError c r ≤ jettyConstant P := by
  have h := (sum_le_sum (s:=range (r+1)) (f:=fun _ => jettyError c r)
    (g:=jettyError c) (fun _ m => jetty_mono c (Nat.le_of_lt_succ (mem_range.mp m)))).trans
      (jetty_all c (r+1))
  rwa [sum_const,nsmul_eq_mul,card_range] at h

end CollatzConjecture.Ceiling.StoppingDateMargin

namespace CollatzConjecture.Ceiling.StoppingDateMargin
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicParity ParitySurvivors PositiveStopLaw
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open CertifiedTargetMargin (branches mass_bounds diagonal_bound diagonal_pos diagonal weight active margin parents_count excess_mono_list)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

variable (c : DeltaGate P)

lemma jetty_skip (b : ∀ i, |f i| ≤ 1) (r x : ℕ) :
    |f (deltaSite c x) - jettyPart c r f x| ≤ flag (r < deltaDate c x) := by
  by_cases a : r < deltaDate c x
  · rw [jettyPart,ite_eq_right a.not_ge,sub_zero,flag_yes a]
    exact b _
  rw [jettyPart,ite_eq_left (le_of_not_gt a),sub_self,abs_zero,flag_no a]

lemma jetty_entry (b : ∀ i, |f i| ≤ 1) (r x : ℕ) :
    ‖deltaEntry P (f ∘ deltaSite c) x - deltaEntry P (jettyPart c r f) x‖ ≤
      jettyCost c r x := by
  have v : (f (deltaSite c x)-jettyPart c r f x) * deltaMark P x = 0 := by
    by_cases h : P x
    · rw [jettyPart,ite_eq_left ((delta_zero c h).trans_le (Nat.zero_le _)),sub_self,zero_mul]
    rw [deltaMark,flag_no h,zero_mul,mul_zero]
  have e : deltaEntry P (f ∘ deltaSite c) x - deltaEntry P (jettyPart c r f) x =
      (f (deltaSite c x)-jettyPart c r f x) * supply x -
      (f (deltaSite c (T x))-jettyPart c r f (T x)) * deltaMark P x := by
    simp only [deltaEntry,Function.comp_apply]
    linear_combination v
  rw [Real.norm_eq_abs,e,jettyCost]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (delta_positive P x)]
  exact add_le_add (mul_le_mul_of_nonneg_right (jetty_skip c b r x) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (jetty_skip c b r (T x)) (delta_positive P _))

theorem jetty_compare (b : ∀ i, |f i| ≤ 1) (r : ℕ) :
    |deltaMass c f - deltaFlux P (jettyPart c r f)| ≤ jettyError c r := by
  have v := delta_entry_sum c (f:=f ∘ deltaSite c) (fun _ => b _)
  have w := delta_entry_sum c (jetty_part c b r)
  rw [deltaMass,deltaFlux,deltaFlux,← v.tsum_sub w,← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm (v.sub w).norm).trans
    ((v.sub w).norm.tsum_le_tsum (jetty_entry c b r) (jetty_sum c r))

end CollatzConjecture.Ceiling.StoppingDateMargin

namespace CollatzConjecture.Ceiling.StoppingDateMargin
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicParity ParitySurvivors PositiveStopLaw
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open CertifiedTargetMargin (branches mass_bounds diagonal_bound diagonal_pos diagonal weight active margin parents_count excess_mono_list)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

variable (c : DeltaGate P)

lemma jetty_part_end (v : ∀ x ≥ R, f x = 0) (r : ℕ) :
    ∀ x ≥ 2^r * R, jettyPart c r f x = 0 := by
  intro x a
  rw [jettyPart]
  split
  · rename_i h
    have d : x ≤ 2^r*deltaSite c x := (lower_clock x (deltaDate c x)).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h))
    exact v _ (le_of_not_gt fun t =>
      (Nat.mul_lt_mul_of_pos_left t (by positivity : 0 < 2^r)).not_ge (a.trans d))
  rfl

/-- At time r+1 we keep exactly the starts making their first stop then. -/
noncomputable def jettyTerm (c : DeltaGate P) (r : ℕ) (f : ℕ → ℝ) (x : ℕ) :=
  flag (deltaDate c x = r+1) * f (deltaSite c x) * TaoDensity.H x

lemma jetty_boundary (r : ℕ) (f : ℕ → ℝ) (x : ℕ) :
    (jettyPart c r f (T x) - jettyPart c r f x) * TaoDensity.H x +
    (jettyPart c r f x - jettyPart c r f (T x)) * deltaMark P x =
    jettyTerm c r f x := by
  by_cases h : P x
  · rw [deltaMark,flag_yes h,one_mul,jettyTerm,delta_zero c h,
      flag_no (by omega : 0 ≠ r+1)]
    ring
  rw [deltaMark,flag_no h,zero_mul,mul_zero,add_zero,jettyTerm,
    jettyPart,jettyPart,delta_next c h,delta_inherit c h]
  rcases lt_trichotomy (deltaDate c (T x)) r with l|l|l
  · rw [ite_eq_left l.le,ite_eq_left (by omega),
      flag_no (show deltaDate c (T x)+1 ≠ r+1 by omega),sub_self,zero_mul,zero_mul,zero_mul]
  · rw [l,ite_eq_left le_rfl,ite_eq_right (by omega),flag_yes rfl,one_mul,sub_zero]
  rw [ite_eq_right l.not_ge,ite_eq_right (by omega),
    flag_no (show deltaDate c (T x)+1 ≠ r+1 by omega),sub_self,zero_mul,zero_mul,zero_mul]

end CollatzConjecture.Ceiling.StoppingDateMargin

namespace CollatzConjecture.Ceiling.StoppingDateMargin
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicParity ParitySurvivors PositiveStopLaw
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open CertifiedTargetMargin (branches mass_bounds diagonal_bound diagonal_pos diagonal weight active margin parents_count excess_mono_list)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

/-- The finite transport identity with the restart correction kept. -/
lemma jetty_transport (P : ℕ → Prop) (v : ∀ x ≥ R, f x = 0) :
    deltaFlux P f =
      ∑ x ∈ range (2*R), ((f (T x)-f x) * TaoDensity.H x +
        (f x-f (T x))*deltaMark P x) := by
  have r : R ≤ 2*R := by omega
  have u : ∀ x ≥ 2*R, f (T x) = 0 := by
    intro x h
    have q : x ≤ 2*T x := by simpa using lower_clock x 1
    exact v _ (by omega)
  have e : ∑ x ∈ range (2*R), f x*supply x = ∑ x ∈ range R, f x*supply x := by
    symm
    apply sum_subset (range_mono r)
    intro x _ h
    rw [v x (le_of_not_gt (fun b => h (mem_range.mpr b))),zero_mul]
  have z : deltaFlux P f = ∑ x ∈ range (2*R), deltaEntry P f x := by
    apply tsum_eq_sum
    intro x l
    have m : 2*R ≤ x := le_of_not_gt (fun b => l (mem_range.mpr b))
    rw [deltaEntry,u x m,v x (r.trans m),sub_self,zero_mul,zero_mul,add_zero]
  rw [z]
  unfold deltaEntry
  rw [sum_add_distrib,e,finite_transport v (le_refl _),sum_add_distrib]

variable (c : DeltaGate P)

theorem jetty_finite (v : ∀ x ≥ R, f x = 0) (r : ℕ) :
    deltaFlux P (jettyPart c r f) =
      ∑ x ∈ range (2*(2^r*R)), jettyTerm c r f x := by
  rw [jetty_transport P (jetty_part_end c v r)]
  exact sum_congr rfl (fun x _ => jetty_boundary c r f x)

theorem jetty_uniform (a : ∀ i, |f i| ≤ 1) (v : ∀ x ≥ R, f x = 0) (r : ℕ) :
    |deltaMass c f - ∑ x ∈ range (2*(2^r*R)), jettyTerm c r f x| ≤ jettyError c r := by
  rw [← jetty_finite c v]
  exact jetty_compare c a r

end CollatzConjecture.Ceiling.StoppingDateMargin

namespace CollatzConjecture.Ceiling.StoppingDateMargin
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicParity ParitySurvivors PositiveStopLaw
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open CertifiedTargetMargin (branches mass_bounds diagonal_bound diagonal_pos diagonal weight active margin parents_count excess_mono_list)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

/-- A finite positive sum. First stop at r+1, in the usual cycle n dates later. -/
noncomputable def jettyArrival (c : DeltaGate P) (r n : ℕ) :=
  ∑ x ∈ range (2*(2^r*(2^n*2+1))), jettyTerm c r (deltaSeen n) x

variable (c : DeltaGate P)

theorem jetty_arrival (r n : ℕ) :
    |scale - jettyArrival c r n - deltaDelay c n| ≤ jettyError c r := by
  rw [deltaDelay,sub_sub_sub_cancel_left]
  exact jetty_uniform c (f:=deltaSeen n) (R:=2^n*2+1) (delta_flag (Settled n))
    (fun _ m => flag_no (fun p => (settled_small p).not_ge m)) r

lemma jetty_home (p : DensityList f) (r n : ℕ) :
    jettyArrival c r n ≤ scale*f 1 + jettyError c r := by
  linarith only [(abs_le.mp (jetty_arrival c r n)).1,delta_missing c p n]

theorem jetty_diagonal : Summable (fun n => lakeLevel n-jettyArrival c n n) := by
  have v : Summable (fun n => scale-jettyArrival c n n-deltaDelay c n) :=
    Summable.of_norm_bounded (jetty_series c)
      (fun i => by rw [Real.norm_eq_abs];exact jetty_arrival c i i)
  refine (v.sub (delta_comparison c)).congr (fun _ => ?_)
  ring

theorem jetty_limit (p : DensityList f) :
    Tendsto (fun n => jettyArrival c n n) atTop (𝓝 (scale*f 1)) := by
  have t := (lake_limit (p 1)).sub (jetty_diagonal c).tendsto_atTop_zero
  rw [sub_zero] at t
  exact t.congr fun _ => sub_sub_cancel ..

end CollatzConjecture.Ceiling.StoppingDateMargin

namespace CollatzConjecture.Ceiling.StoppingDateMargin
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicParity ParitySurvivors PositiveStopLaw
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open CertifiedTargetMargin (branches mass_bounds diagonal_bound diagonal_pos diagonal weight active margin parents_count excess_mono_list)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

/-- An arithmetic upper bound on the missed mass, given a price J
dominating the first logarithmic moment. -/
noncomputable def jettyGap (c : DeltaGate P) (J : ℝ) (r n : ℕ) :=
  scale - jettyArrival c r n + J/((r+1:ℕ):ℝ)

variable (c : DeltaGate P)

theorem jetty_gap (p : DensityList f) (j : jettyConstant P ≤ C) (r n : ℕ) :
    scale*(1-f 1) ≤ jettyGap c C r n := by
  have a : jettyError c r ≤ C/((r+1:ℕ):ℝ) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact (jetty_rate c r).trans j
  unfold jettyGap
  linarith only [jetty_home c p r n,a]

lemma jetty_miss (p : DensityList f) : 0 ≤ 1 - f 1 := by
  obtain ⟨w,o⟩ := has_cell_law
  obtain ⟨a,b⟩ := mass_bounds p o (by decide : 1 ≤ 1)
  exact sub_nonneg.mpr (a.trans b)

/-- A single pair of dates can certify a prescribed list. -/
theorem jetty_sign (p : DensityList f) (k : 16 ≤ K) (j : jettyConstant P ≤ C)
    (a : 2 * branches K * jettyGap c C r n ^ 2 ≤ scale^2) :
    targetExcess K f ≤ 0 := by
  have b := pow_le_pow_left₀ (mul_nonneg scale_pos.le (jetty_miss p))
    (jetty_gap c p j r n) 2
  have v := (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2*(branches K:ℝ))).trans a
  apply certified_by_density p k
  apply le_of_mul_le_mul_left _ (pow_pos scale_pos 2)
  calc
    _ = 2 * (branches K:ℝ) * (scale * (1-f 1))^2 := by ring
    _ ≤ _ := by rwa [mul_one]

theorem jetty_gap_limit (p : DensityList f) (C : ℝ) :
    Tendsto (fun n => jettyGap c C n n) atTop (𝓝 (scale*(1-f 1))) := by
  have h : Tendsto (fun n : ℕ => C/((n+1:ℕ):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have g := ((jetty_limit c p).const_sub scale).add h
  rw [add_zero,show scale-scale*f 1=scale*(1-f 1) by ring] at g
  exact g

end CollatzConjecture.Ceiling.StoppingDateMargin

namespace CollatzConjecture.Ceiling.StoppingDateMargin
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicParity ParitySurvivors PositiveStopLaw
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open CertifiedTargetMargin (branches mass_bounds diagonal_bound diagonal_pos diagonal weight active margin parents_count excess_mono_list)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

/-- Only one finite pair of dates is asked for at each K. A fixed price
is used throughout. The two dates can even be chosen equal. -/
theorem jetty_test (c : DeltaGate P) (j : jettyConstant P ≤ C) :
    (∀ K : ℕ, 16 ≤ K → ∃ n : ℕ, 2 * branches K * jettyGap c C n n ^ 2 ≤ scale^2) ↔
      ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  obtain ⟨b,p⟩ := density_list
  constructor
  · intro h
    apply (target_test p).mp
    intro K
    have e : 16 ≤ max K 16 := le_max_right ..
    obtain ⟨n,t⟩ := h _ e
    exact sub_nonpos.mp ((excess_mono_list b (le_max_left K 16)).trans (jetty_sign c p e j t))
  intro h K _
  have s : b 1 = 1 := by
    refine tendsto_nhds_unique (p 1) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with n a
    have g : ∀ i : ℕ, reachesTarget 1 (i+1) := fun i => h _ (by omega)
    simp [predecessorFraction,positiveStartsFraction,g,a.ne']
  have v := ((jetty_gap_limit c p C).pow 2).const_mul (2*(branches K:ℝ))
  rw [s,sub_self,mul_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at v
  obtain ⟨n,w⟩ := (v.eventually (gt_mem_nhds (pow_pos scale_pos 2))).exists
  exact ⟨n,le_of_lt w⟩

end CollatzConjecture.Ceiling.StoppingDateMargin

namespace CollatzConjecture.Ceiling.StoppingDateMargin
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicParity ParitySurvivors PositiveStopLaw
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open CertifiedTargetMargin (branches mass_bounds diagonal_bound diagonal_pos diagonal weight active margin parents_count excess_mono_list)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

/-- Costs are grouped in 150 successive ternary shells. -/
noncomputable def jettyBlock (C : ℝ) (j : ℕ) :=
  9*C/((j+1:ℕ):ℝ)^6 + 935*(1/16:ℝ)^j

lemma jetty_supply (c : AdjacentBound C) (l : 1 ≤ L) :
    ∑ y ∈ Ico (3^L) (3^(L+1)), |supply y| ≤
      6*C/((L+1:ℕ):ℝ)^6 + 9/2*(1/3:ℝ)^L := by
  refine (sum_le_sum (fun y _ => delta_abs y)).trans ?_
  rw [sum_add_distrib,sum_add_distrib]
  exact add_le_add ((add_le_add (shell_fall c L) (shell_up c L)).trans_eq (by ring))
    (delta_gain l)

lemma jetty_factor (v : 150*j ≤ L) : (1/3:ℝ)^L ≤ (1/16:ℝ)^j := by
  have a : (1/3:ℝ)^L ≤ (1/3:ℝ)^(3*j) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [pow_mul] at a
  exact a.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)

lemma jetty_charge (x r : ℕ) :
    jettyCost delta_gate r x ≤ |supply x| + deltaCash x :=
  add_le_add (mul_le_of_le_one_left (abs_nonneg _) (flag_bounds _).2)
    (mul_le_of_le_one_left (delta_cash_nn x) (flag_bounds _).2)

lemma jetty_shell (hc : 0 < C) (o : PondOsc C) (l : 1 ≤ L) (r : ℕ) :
    ∑ x ∈ Ico (3^L) (3^(L+1)), jettyCost delta_gate r x ≤ jettyBlock C (L/150) := by
  have w : AdjacentBound C := ⟨hc,fun i a => o i (i+1) a (by omega)⟩
  have m : ∑ x ∈ Ico (3^L) (3^(L+1)), deltaCash x =
      ∑ y ∈ deltaSlice L, TaoDensity.H y := by
    rw [deltaSlice,sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases v : DeltaStop x
    · rw [deltaCash,flag_yes v,one_mul,ite_eq_left v]
    rw [deltaCash,flag_no v,zero_mul,ite_eq_right v]
  refine (sum_le_sum (fun x _ => jetty_charge x r)).trans ?_
  rw [sum_add_distrib,m]
  refine (add_le_add (jetty_supply w l) (delta_outer hc o L)).trans ?_
  have h : 6*C/((L+1:ℕ):ℝ)^6 ≤ 6*C/((L/150+1:ℕ):ℝ)^6 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show L/150+1 ≤ L+1 by omega)) 6)
  have f := jetty_factor (Nat.mul_div_le L 150)
  unfold jettyBlock
  have b : 0 ≤ (1/16:ℝ)^(L/150) := by positivity
  rw [show 9*C/((L/150+1:ℕ):ℝ)^6 =
    6*C/((L/150+1:ℕ):ℝ)^6 + 3*C/((L/150+1:ℕ):ℝ)^6 by ring]
  linarith only [f,h,b]

end CollatzConjecture.Ceiling.StoppingDateMargin

namespace CollatzConjecture.Ceiling.StoppingDateMargin
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicParity ParitySurvivors PositiveStopLaw
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open CertifiedTargetMargin (branches mass_bounds diagonal_bound diagonal_pos diagonal weight active margin parents_count excess_mono_list)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

lemma jetty_group_aux (hc : 0 < C) (o : PondOsc C) (p : 1 ≤ j) (r i : ℕ) (u : i ≤ 150) :
    ∑ x ∈ Ico (3^(150*j)) (3^(150*j+i)), jettyCost delta_gate r x ≤
      (i:ℝ) * jettyBlock C j := by
  induction i with
  | zero => simp
  | succ i e =>
    have h := jetty_shell hc o (by omega : 1 ≤ 150*j+i) r
    rw [show (150*j+i)/150 = j by omega] at h
    rw [← Nat.add_assoc,← sum_Ico_consecutive _
      (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 150*j ≤ 150*j+i))
      (Nat.pow_le_pow_right (by decide) (by omega : 150*j+i ≤ 150*j+i+1))]
    exact (add_le_add (e (by omega)) h).trans_eq (by push_cast;ring)

noncomputable def jettyPrice (C : ℝ) (j : ℕ) :=
  270*C/(j:ℝ)^5 + 149600*(1/16:ℝ)^j

lemma jetty_drop (hc : 0 < C) (p : 1 ≤ j) :
    150 * jettyBlock C j ≤ jettyPrice C j - jettyPrice C (j+1) := by
  have v := mul_le_mul_of_nonneg_left (drop_power (by exact_mod_cast (show 0 < j by omega) : (0:ℝ) < j))
    (show 0 ≤ 1350*C by positivity)
  simp only [div_eq_mul_inv,mul_inv_rev] at v
  unfold jettyBlock jettyPrice
  push_cast
  rw [pow_succ (1/16:ℝ)]
  apply sub_nonneg.mp
  convert sub_nonneg.mpr v using 1
  ring

lemma jetty_group (hc : 0 < C) (o : PondOsc C) (p : 1 ≤ j) (r : ℕ) :
    (∑ x ∈ range (3^(150*(j+1))), jettyCost delta_gate r x) + jettyPrice C (j+1) ≤
      (∑ x ∈ range (3^(150*j)), jettyCost delta_gate r x) + jettyPrice C j := by
  have a := jetty_group_aux hc o p r 150 le_rfl
  rw [← show 150*(j+1)=150*j+150 by omega] at a
  change _ ≤ (150:ℝ)*jettyBlock C j at a
  rw [← sum_range_add_sum_Ico _ (Nat.pow_le_pow_right
    (by decide : 0 < 3) (by omega : 150*j ≤ 150*(j+1)))]
  linarith only [a,jetty_drop hc p]

end CollatzConjecture.Ceiling.StoppingDateMargin

namespace CollatzConjecture.Ceiling.StoppingDateMargin
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicParity ParitySurvivors PositiveStopLaw
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open CertifiedTargetMargin (branches mass_bounds diagonal_bound diagonal_pos diagonal weight active margin parents_count excess_mono_list)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

lemma jetty_length (p : 1 ≤ j) (h : x < 3^(150*j)) : kk x ≤ 150*j := by
  rcases Nat.eq_zero_or_pos x with u|u
  · rw [u,kk,show Nat.log 3 0 = 0 by decide]
    omega
  exact Nat.log_lt_of_lt_pow u.ne' h

lemma jetty_next (h : x < 3^(150*j)) : kk (T x) ≤ 150*j+1 := by
  have b : T x ≤ 2*x := by rw [T];split <;> omega
  rcases Nat.eq_zero_or_pos (T x) with u|u
  · rw [u,kk,show Nat.log 3 0 = 0 by decide]
    omega
  have t : T x < 3^(150*j+1) := by rw [pow_succ];omega
  exact Nat.log_lt_of_lt_pow u.ne' t

lemma jetty_base (p : 1 ≤ j) (v : 45300*j ≤ r) :
    ∑ x ∈ range (3^(150*j)), jettyCost delta_gate r x = 0 := by
  refine sum_eq_zero fun x m => ?_
  have t := jetty_length p (mem_range.mp m)
  have f := jetty_next (mem_range.mp m)
  have e := delta_short delta_gate x
  have d := delta_short delta_gate (T x)
  rw [jettyCost,flag_no (by omega : ¬ r < deltaDate delta_gate x),
    flag_no (by omega : ¬ r < deltaDate delta_gate (T x)),zero_mul,zero_mul,add_zero]

end CollatzConjecture.Ceiling.StoppingDateMargin

namespace CollatzConjecture.Ceiling.StoppingDateMargin
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicParity ParitySurvivors PositiveStopLaw
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open CertifiedTargetMargin (branches mass_bounds diagonal_bound diagonal_pos diagonal weight active margin parents_count excess_mono_list)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

lemma jetty_iterate (hc : 0 < C) (o : PondOsc C) (p : 1 ≤ j) (v : 45300*j ≤ r) (n : ℕ) :
    (∑ x ∈ range (3^(150*(j+n))), jettyCost delta_gate r x) + jettyPrice C (j+n) ≤
      jettyPrice C j := by
  induction n with
  | zero => rw [Nat.add_zero,jetty_base p v,zero_add]
  | succ n ih =>
    rw [← Nat.add_assoc]
    exact (jetty_group hc o (by omega : 1 ≤ j+n) r).trans ih

/-- An explicit fifth-power bound on the error at the first stop. -/
theorem jetty_tail (hc : 0 < C) (o : PondOsc C) (p : 1 ≤ j) (v : 45300*j ≤ r) :
    jettyError delta_gate r ≤ jettyPrice C j := by
  have a : Tendsto (fun n : ℕ => 150*(j+n)) atTop atTop := by
    refine tendsto_atTop.2 fun t => ?_
    filter_upwards [eventually_ge_atTop t] with n l
    omega
  have u : Tendsto (fun n : ℕ => 3^(150*(j+n))) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 3)).comp a
  refine le_of_tendsto' ((jetty_sum delta_gate r).hasSum.tendsto_sum_nat.comp u) fun n => ?_
  exact (le_add_of_nonneg_right (by unfold jettyPrice;positivity)).trans
    (jetty_iterate hc o p v n)

theorem jetty_explicit (p : 1 ≤ j) (v : 45300*j ≤ r) :
    jettyError delta_gate r ≤ jettyPrice ledgerC j :=
  jetty_tail ledger_oscillation.1 ledger_oscillation.2 p v

end CollatzConjecture.Ceiling.StoppingDateMargin

namespace CollatzConjecture.Ceiling.StoppingDateMargin
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicParity ParitySurvivors PositiveStopLaw
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open CertifiedTargetMargin (branches mass_bounds diagonal_bound diagonal_pos diagonal weight active margin parents_count excess_mono_list)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

/-- Only the oscillation constant and two finite dates enter this bound. -/
noncomputable def jettySafe (j n : ℕ) :=
  scale - jettyArrival delta_gate (45300*j) n + jettyPrice ledgerC j

theorem jetty_budget (p : DensityList f) (l : 1 ≤ j) (n : ℕ) :
    scale*(1-f 1) ≤ jettySafe j n := by
  unfold jettySafe
  linarith only [jetty_home delta_gate p (45300*j) n,jetty_explicit l le_rfl]

theorem jetty_certificate (p : DensityList f) (k : 16 ≤ K) (l : 1 ≤ j)
    (a : 2 * branches K * jettySafe j n ^ 2 ≤ scale^2) :
    targetExcess K f ≤ 0 := by
  have b := pow_le_pow_left₀ (mul_nonneg scale_pos.le (jetty_miss p))
    (jetty_budget p l n) 2
  have v := (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2*(branches K:ℝ))).trans a
  apply certified_by_density p k
  apply le_of_mul_le_mul_left _ (pow_pos scale_pos 2)
  calc
    _ = 2 * (branches K:ℝ) * (scale * (1-f 1))^2 := by ring
    _ ≤ _ := by rwa [mul_one]

theorem jetty_free (C : ℝ) :
    Tendsto (jettyPrice C) atTop (𝓝 0) := by
  have d : Tendsto (fun j : ℕ => 270*C/(j:ℝ)^5) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 5 ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  have e := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num)).const_mul 149600
  rw [mul_zero] at e
  have h := d.add e
  rw [add_zero] at h
  exact h

end CollatzConjecture.Ceiling.StoppingDateMargin

namespace CollatzConjecture.Ceiling.StoppingDateMargin
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicParity ParitySurvivors PositiveStopLaw
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open CertifiedTargetMargin (branches mass_bounds diagonal_bound diagonal_pos diagonal weight active margin parents_count excess_mono_list)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

theorem jetty_converges (p : DensityList f) :
    Tendsto (fun j => jettySafe j (45300*j)) atTop (𝓝 (scale*(1-f 1))) := by
  have g := (((jetty_limit delta_gate p).comp
    (tendsto_mul_nat (by decide : 0 < 45300))).const_sub scale).add (jetty_free ledgerC)
  rw [add_zero,show scale-scale*f 1=scale*(1-f 1) by ring] at g
  exact g

/-- At each cutoff it suffices to find one finite sum passing the test.
Conversely if every orbit reaches one, all late indices work for each fixed cutoff. -/
theorem jetty_exact :
    (∀ K : ℕ, 16 ≤ K → ∃ j : ℕ, 1 ≤ j ∧
      2 * branches K * jettySafe j (45300*j) ^ 2 ≤ scale^2) ↔
      ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  obtain ⟨b,p⟩ := density_list
  constructor
  · intro h
    apply (target_test p).mp
    intro K
    have e : 16 ≤ max K 16 := le_max_right ..
    obtain ⟨_,l,t⟩ := h _ e
    exact sub_nonpos.mp ((excess_mono_list b (le_max_left K 16)).trans
      (jetty_certificate p e l t))
  intro h K _
  have s : b 1 = 1 := by
    refine tendsto_nhds_unique (p 1) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with n a
    have g : ∀ i : ℕ, reachesTarget 1 (i+1) := fun i => h _ (by omega)
    simp [predecessorFraction,positiveStartsFraction,g,a.ne']
  have v := ((jetty_converges p).pow 2).const_mul (2*(branches K:ℝ))
  rw [s,sub_self,mul_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at v
  obtain ⟨j,l,w⟩ :=
    ((eventually_ge_atTop 1).and (v.eventually (gt_mem_nhds (pow_pos scale_pos 2)))).exists
  exact ⟨j,l,le_of_lt w⟩

end CollatzConjecture.Ceiling.StoppingDateMargin
