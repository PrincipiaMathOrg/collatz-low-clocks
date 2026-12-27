import Collatz.Community.Ledger.FirstWordCount
import Collatz.Community.Ledger.IntegerTreeResidue
import Collatz.Community.Ledger.RayAccounting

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
# Integer path counts recover the trit values without Abel averaging

Use FirstWordCount and the lap identity behind IntegerTreeResidue.
For Ryan Sandford n-e465ab2118 and Matthew Hart n-d9bdcaa9fd.
Use every shortcut path ending at y, including all repeats.
With J_t(x) odd departures, let S_y(X) count all pairs of positive
starts x and times t>=0 satisfying T^t(x)=y and y 2^t <= X 3^J_t(x).
There is NO other bound on x or on t.

* mast_finite, mast_count. This set is finite for every real
  X>=0 and every y>0. Its cardinality is exactly the sum of
  first-word counts C_y(X a^j), where a is the one-lap product.
* mast_counts. Uniformly in ALL y>0, as X tends to infinity,
  lambda (1-a) S_y(X)/X = hitTrace y + o(1). The absolute error
  after the lap correction requires no uniform lower bound on 1-a.
* mast_residue. For fixed y>0, lambda S_y(X y)/X tends to the
  integer trit table value traceValue y. A bare count of words
  cut off at homogeneous inverse multiplier X.
* mast_total_variation. The charges lambda (1-factor y) S_y(X)/X
  converge in l1 over all positive y, including multiples of three.
* mast_escape, mast_home, mast_sign, mast_criterion. Sum on all
  targets for the first gap, or at targets settled by any dates
  tending to infinity for the second limit lambda b(1).

No exponential time weight is addressed. The lower bound on
the limiting home sum remains open.
-/

namespace CollatzConjecture.Ceiling.IntegerWordCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight MaximalOccupation FirstExitPredecessors FirstWordCount IntegerTreeResidue
open MovingLanding (total total_card total_norm)
open RayAccounting (path_end)
open Frontier (DensityList targetExcess density_list target_test)
open CertifiedTargetMargin (branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
open TritPeakSlope (net_pos net_zero)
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

open NeighbourSlopeWalk

/-- Lap multiplier. At a transient target it is zero. -/
noncomputable def mastLap (y : ℕ) := 1-lapGap y

lemma mast_three (o : 0 < y) (p : 3 ∣ y) : mastLap y = 0 := by
  have v : ¬Arrive y (T y) := by
    rintro ⟨i,u⟩
    have q : T^[i+1] y=y := by rwa [Function.iterate_succ_apply]
    have a := (spur_only p _ _ q).1
    have h : 1 < 2^(i+1) := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega)
    have b := Nat.mul_lt_mul_of_pos_right h o
    rw [one_mul] at b
    exact b.ne a
  rw [mastLap,away_gap v,sub_self]

lemma mast_gap (o : 0 < y) : 0 < lapGap y ∧ lapGap y ≤ 1 := by
  by_cases p : 3 ∣ y
  · have h := mast_three o p
    rw [mastLap] at h
    rw [← sub_eq_zero.mp h]
    exact ⟨zero_lt_one,le_rfl⟩
  exact spur_gap p

lemma mast_lap (o : 0 < y) : 0 ≤ mastLap y ∧ mastLap y < 1 :=
  ⟨sub_nonneg.mpr (mast_gap o).2,sub_lt_self _ (mast_gap o).1⟩

lemma mast_power (o : 0 < y) (j : ℕ) : 0 ≤ mastLap y^j ∧ mastLap y^j ≤ 1 :=
  ⟨pow_nonneg (mast_lap o).1 _,pow_le_one₀ (mast_lap o).1 (mast_lap o).2.le⟩

lemma mast_limit (o : 0 < y) :
    Tendsto (fun j : ℕ => mastLap y^j) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (mast_lap o).1 (mast_lap o).2

lemma mast_trace (o : 0 < y) : 0 ≤ hitTrace y ∧ hitTrace y ≤ scale := by
  have l : Tendsto (fun X : ℝ => scale*keelFirst X y/X) atTop (𝓝 (hitTrace y)) := by
    refine Metric.tendsto_nhds.mpr fun ε e => ?_
    filter_upwards [keel_uniform e] with X p
    rw [Real.dist_eq]
    exact p y o
  have s := scale_pos
  constructor
  · exact mul_nonneg (mast_gap o).1.le (root_nonneg _)
  apply le_of_tendsto l
  filter_upwards [eventually_gt_atTop 0] with X p
  exact (div_le_iff₀ p).mpr (mul_le_mul_of_nonneg_left (keel_first_bound p.le _) s.le)

end CollatzConjecture.Ceiling.IntegerWordCount

namespace CollatzConjecture.Ceiling.IntegerWordCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight MaximalOccupation FirstExitPredecessors FirstWordCount IntegerTreeResidue
open MovingLanding (total total_card total_norm)
open RayAccounting (path_end)
open Frontier (DensityList targetExcess density_list target_test)
open CertifiedTargetMargin (branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
open TritPeakSlope (net_pos net_zero)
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

open NeighbourSlopeWalk

noncomputable def mastTotal (X : ℝ) (y : ℕ) :=
  ∑' j : ℕ, (keelFirst (X*mastLap y^j) y:ℝ)

lemma mast_major (_p : 0 ≤ X) (o : 0 < y)
    (h : ∀ j : ℕ, 0 ≤ f j ∧ f j ≤ X*mastLap y^j) :
    Summable f ∧ lapGap y*(∑' j, f j) ≤ X := by
  have g := hasSum_geometric_of_lt_one (mast_lap o).1 (mast_lap o).2
  have a := g.mul_left X
  have b := Summable.of_nonneg_of_le (fun j => (h j).1) (fun j => (h j).2) a.summable
  refine ⟨b,?_⟩
  have s := b.tsum_le_tsum (fun j => (h j).2) a.summable
  rw [a.tsum_eq,mastLap,sub_sub_cancel,← div_eq_mul_inv] at s
  rw [mul_comm]
  exact (le_div_iff₀ (mast_gap o).1).mp s

lemma mast_total_sum (p : 0 ≤ X) (o : 0 < y) :
    Summable (fun j : ℕ => (keelFirst (X*mastLap y^j) y:ℝ)) ∧ lapGap y*mastTotal X y ≤ X :=
  mast_major p o fun j => ⟨by positivity,keel_first_bound (mul_nonneg p (mast_power o j).1) y⟩

lemma mast_total_nn (X : ℝ) (y : ℕ) : 0 ≤ mastTotal X y :=
  tsum_nonneg fun _ => Nat.cast_nonneg _

lemma mast_recur (p : 0 ≤ X) (o : 0 < y) :
    mastTotal X y = keelFirst X y + mastTotal (X*mastLap y) y := by
  rw [mastTotal,((mast_total_sum p o).1).tsum_eq_zero_add,pow_zero,mul_one,mastTotal]
  simp_rw [pow_succ',← mul_assoc]

end CollatzConjecture.Ceiling.IntegerWordCount

namespace CollatzConjecture.Ceiling.IntegerWordCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight MaximalOccupation FirstExitPredecessors FirstWordCount IntegerTreeResidue
open MovingLanding (total total_card total_norm)
open RayAccounting (path_end)
open Frontier (DensityList targetExcess density_list target_test)
open CertifiedTargetMargin (branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
open TritPeakSlope (net_pos net_zero)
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

open NeighbourSlopeWalk

noncomputable def mastError (X : ℝ) (y : ℕ) :=
  scale * (lapGap y * mastTotal X y) - X*hitTrace y

lemma mast_crude (p : 0 ≤ X) (o : 0 < y) : |mastError X y| ≤ scale*X := by
  have a := (mast_total_sum p o).2
  have b := mul_nonneg (mast_gap o).1.le (mast_total_nn X y)
  have s := scale_pos
  rw [mastError]
  exact abs_le.mpr ⟨by linarith only [mul_nonneg s.le b,
    mul_le_mul_of_nonneg_left (mast_trace o).2 p],
    by linarith only [mul_le_mul_of_nonneg_left a s.le,mul_nonneg p (mast_trace o).1]⟩

lemma mast_step (p : 0 < X) (o : 0 < y)
    (h : |scale*keelFirst X y/X-hitTrace y| < ε) :
    |mastError X y| ≤ ε*(X-X*mastLap y) + |mastError (X*mastLap y) y| := by
  have q : mastError X y = lapGap y*(scale*keelFirst X y-X*hitTrace y) +
      mastError (X*mastLap y) y := by
    rw [mastError,mastError,mast_recur p.le o,mastLap]
    ring
  rw [q]
  apply (abs_add_le ..).trans
  apply add_le_add_left
  rw [abs_mul,abs_of_pos (mast_gap o).1]
  rw [div_sub' p.ne',abs_div,abs_of_pos p,div_lt_iff₀ p] at h
  exact (mul_le_mul_of_nonneg_left h.le (mast_gap o).1.le).trans (le_of_eq (by
    unfold mastLap
    ring))

lemma mast_bound (p : 0 ≤ X) (o : 0 < y) (d : 0 < δ) (e : 0 < ε)
    (h : ∀ Z : ℝ, δ ≤ Z → |scale*keelFirst Z y/Z-hitTrace y| < ε) :
    |mastError X y| ≤ ε*X + scale*δ := by
  have a := (mast_limit o).const_mul X
  rw [mul_zero] at a
  obtain ⟨j,b⟩ := (a.eventually (gt_mem_nhds d)).exists
  change X*mastLap y^j < δ at b
  clear a
  induction j generalizing X with
  | zero =>
    rw [pow_zero,mul_one] at b
    exact (mast_crude p o).trans (le_add_of_nonneg_of_le (mul_nonneg e.le p)
      (mul_le_mul_of_nonneg_left b.le scale_pos.le))
  | succ j ih =>
    rcases lt_or_ge X δ with u|u
    · exact (mast_crude p o).trans (le_add_of_nonneg_of_le (mul_nonneg e.le p)
        (mul_le_mul_of_nonneg_left u.le scale_pos.le))
    rw [pow_succ',← mul_assoc] at b
    refine (mast_step (d.trans_le u) o (h X u)).trans ?_
    have v := ih (mul_nonneg p (mast_lap o).1) b
    linarith only [v]

end CollatzConjecture.Ceiling.IntegerWordCount

namespace CollatzConjecture.Ceiling.IntegerWordCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight MaximalOccupation FirstExitPredecessors FirstWordCount IntegerTreeResidue
open MovingLanding (total total_card total_norm)
open RayAccounting (path_end)
open Frontier (DensityList targetExcess density_list target_test)
open CertifiedTargetMargin (branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
open TritPeakSlope (net_pos net_zero)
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

open NeighbourSlopeWalk

theorem mast_uniform (e : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ y, 0 < y →
      |scale*(lapGap y*mastTotal X y)/X-hitTrace y| < ε := by
  obtain ⟨B,h⟩ := eventually_atTop.mp (keel_uniform (half_pos e))
  let δ := max B 1
  have d : 0 < δ := lt_max_of_lt_right zero_lt_one
  filter_upwards [eventually_gt_atTop 0,eventually_gt_atTop (scale*δ/(ε/2))] with X p k
  intro y o
  have t := mast_bound p.le o d (half_pos e)
    (fun Z v => h Z ((le_max_left ..).trans v) y o)
  rw [div_sub' p.ne',abs_div,abs_of_pos p,div_lt_iff₀ p]
  exact t.trans_lt (by linarith only [(div_lt_iff₀ (half_pos e)).mp k])

theorem mast_fixed (o : 0 < y) :
    Tendsto (fun X => scale*mastTotal X y/X) atTop (𝓝 (rootValue y)) := by
  have h : Tendsto (fun X => scale*(lapGap y*mastTotal X y)/X) atTop (𝓝 (hitTrace y)) := by
    refine Metric.tendsto_nhds.mpr fun ε e => ?_
    filter_upwards [mast_uniform e] with X p
    rw [Real.dist_eq]
    exact p y o
  have t := h.div_const (lapGap y)
  rw [hitTrace,mul_div_cancel_left₀ _ (mast_gap o).1.ne'] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with X p
  have z := (mast_gap o).1
  field_simp

end CollatzConjecture.Ceiling.IntegerWordCount

namespace CollatzConjecture.Ceiling.IntegerWordCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight MaximalOccupation FirstExitPredecessors FirstWordCount IntegerTreeResidue
open MovingLanding (total total_card total_norm)
open RayAccounting (path_end)
open Frontier (DensityList targetExcess density_list target_test)
open CertifiedTargetMargin (branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
open TritPeakSlope (net_pos net_zero)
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

open NeighbourSlopeWalk

noncomputable def mastHand (y x t : ℕ) := pathWeight x t * firstWeight y (T^[t] x)

lemma mast_hand_nn (y x t : ℕ) : 0 ≤ mastHand y x t :=
  mul_nonneg (path_range ..).1.le (first_range ..).1

lemma mast_hand_start (y x : ℕ) : mastHand y x 0 = firstWeight y x := by
  rw [mastHand,pathWeight,one_mul];rfl

lemma mast_hand_step (y x t : ℕ) :
    mastHand y x (t+1) =
      if T^[t] x=y then mastHand y x t * mastLap y else mastHand y x t := by
  rw [mastHand,mastHand,path_end,Function.iterate_succ_apply',mul_assoc]
  split
  · next h =>
      rw [h,at_anchor,mul_one,mastLap,lapGap,sub_sub_cancel]
  · next h => rw [← hit_weight_step h]

lemma mast_hand_limit (o : 0 < y) (x : ℕ) :
    Tendsto (mastHand y x) atTop (𝓝 0) := by
  by_cases u : 3 ∣ y
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop x] with n l
    have q : ¬Arrive y (T^[n] x) := by
      rintro ⟨i,p⟩
      have g : T^[i+n] x=y := by rwa [Function.iterate_add_apply]
      have a := (spur_only u _ _ g).1
      have b := (Nat.lt_two_pow_self (n:=i+n)).trans_le
        (Nat.le_mul_of_pos_right _ o)
      omega
    rw [mastHand,firstWeight,dite_eq_right q,mul_zero]
  have h := (onHand_limit u x).const_mul (lapGap y)
  rw [mul_zero] at h
  exact h.congr (fun i => spur_hand u x i)

end CollatzConjecture.Ceiling.IntegerWordCount

namespace CollatzConjecture.Ceiling.IntegerWordCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight MaximalOccupation FirstExitPredecessors FirstWordCount IntegerTreeResidue
open MovingLanding (total total_card total_norm)
open RayAccounting (path_end)
open Frontier (DensityList targetExcess density_list target_test)
open CertifiedTargetMargin (branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
open TritPeakSlope (net_pos net_zero)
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

open NeighbourSlopeWalk

noncomputable def mastFlags (y x : ℕ) (Z : ℝ) :=
  ∑' j : ℕ, flag ((x:ℝ) ≤ Z*mastLap y^j)

lemma mast_flags_sum (o : 0 < y) (b : 0 < x) (Z : ℝ) :
    Summable (fun j : ℕ => flag ((x:ℝ) ≤ Z*mastLap y^j)) := by
  have t := (mast_limit o).const_mul Z
  rw [mul_zero] at t
  obtain ⟨N,h⟩ := eventually_atTop.mp (t.eventually
    (gt_mem_nhds (show (0:ℝ)<x by positivity)))
  exact summable_of_ne_finset_zero (s:=range N) fun j l =>
    flag_no (h _ (not_lt.mp (mt mem_range.mpr l))).not_ge

lemma mast_flags_zero (o : 0 < y) (l : 0 ≤ Z) (q : Z < x) :
    mastFlags y x Z = 0 := by
  have g (j : ℕ) : ¬(x:ℝ) ≤ Z*mastLap y^j :=
    ((mul_le_of_le_one_right l (mast_power o j).2).trans_lt q).not_ge
  simp [mastFlags,flag,g]

lemma mast_flags_drop (o : 0 < y) (b : 0 < x) (Z : ℝ) :
    mastFlags y x Z = flag ((x:ℝ) ≤ Z) + mastFlags y x (Z*mastLap y) := by
  rw [mastFlags,(mast_flags_sum o b Z).tsum_eq_zero_add,pow_zero,mul_one,mastFlags]
  simp_rw [pow_succ',← mul_assoc]

end CollatzConjecture.Ceiling.IntegerWordCount

namespace CollatzConjecture.Ceiling.IntegerWordCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight MaximalOccupation FirstExitPredecessors FirstWordCount IntegerTreeResidue
open MovingLanding (total total_card total_norm)
open RayAccounting (path_end)
open Frontier (DensityList targetExcess density_list target_test)
open CertifiedTargetMargin (branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
open TritPeakSlope (net_pos net_zero)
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

open NeighbourSlopeWalk

/-- Count a word including its full length. -/
def MastPair (X : ℝ) (y x t : ℕ) := T^[t] x=y ∧ KeelSlope X y x t

lemma mast_split (o : 0 < y) (b : 0 < x) (t : ℕ) :
    flag (MastPair X y x t) =
      mastFlags y x (X*mastHand y x t)-mastFlags y x (X*mastHand y x (t+1)) := by
  rw [mast_hand_step]
  by_cases q : T^[t] x=y
  · have j := mast_flags_drop o b (X*mastHand y x t)
    rw [ite_eq_left q,← mul_assoc,eq_sub_iff_add_eq] 
    have e : MastPair X y x t ↔ (x:ℝ) ≤ X*mastHand y x t := by
      rw [MastPair,and_iff_right q,keel_slope q,mastHand,q,at_anchor,mul_one]
    rw [e]
    exact j.symm
  have v : ¬MastPair X y x t := fun h => q h.1
  rw [ite_eq_right q,flag_no v,sub_self]

theorem mast_word_sum (p : 0 ≤ X) (o : 0 < y) (b : 0 < x) :
    HasSum (fun t => flag (MastPair X y x t)) (mastFlags y x (X*firstWeight y x)) := by
  have g := (mast_hand_limit o x).const_mul X
  rw [mul_zero] at g
  have a : ∀ᶠ t : ℕ in atTop, mastFlags y x (X*mastHand y x t) = 0 := by
    filter_upwards [g.eventually (gt_mem_nhds (show (0:ℝ)<x by positivity))] with i l
    exact mast_flags_zero o (mul_nonneg p (mast_hand_nn ..)) l
  obtain ⟨N,h⟩ := eventually_atTop.mp a
  have j : Summable (fun t => flag (MastPair X y x t)) := by
    refine summable_of_ne_finset_zero (s:=range N) fun i v => ?_
    have l := not_lt.mp (mt mem_range.mpr v)
    rw [mast_split o b,h i l,h (i+1) (by omega),sub_self]
  suffices q : ∑' t, flag (MastPair X y x t) = mastFlags y x (X*firstWeight y x) by
    rw [← q]
    exact j.hasSum
  refine tendsto_nhds_unique j.hasSum.tendsto_sum_nat (tendsto_const_nhds.congr' ?_)
  filter_upwards [a] with n v
  simp_rw [mast_split o b]
  rw [sum_range_sub' (fun t => mastFlags y x (X*mastHand y x t)),mast_hand_start,v,sub_zero]

end CollatzConjecture.Ceiling.IntegerWordCount

namespace CollatzConjecture.Ceiling.IntegerWordCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight MaximalOccupation FirstExitPredecessors FirstWordCount IntegerTreeResidue
open MovingLanding (total total_card total_norm)
open RayAccounting (path_end)
open Frontier (DensityList targetExcess density_list target_test)
open CertifiedTargetMargin (branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
open TritPeakSlope (net_pos net_zero)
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

open NeighbourSlopeWalk

lemma mast_extended (p : 0 ≤ X) (o : 0 < y) (j : ℕ) :
    (keelFirst (X*mastLap y^j) y:ℝ) =
      ∑ x ∈ Icc 1 ⌊X⌋₊, flag ((x:ℝ) ≤ (X*firstWeight y x)*mastLap y^j) := by
  let Z := X*mastLap y^j
  have g : 0 ≤ Z := mul_nonneg p (mast_power o j).1
  have l : Z ≤ X := mul_le_of_le_one_right p (mast_power o j).2
  rw [keel_first,keelArea]
  have r : Icc 1 ⌊Z⌋₊ ⊆ Icc 1 ⌊X⌋₊ :=
    Icc_subset_Icc le_rfl (Nat.floor_mono l)
  have f : ∀ x : ℕ, (X*firstWeight y x)*mastLap y^j = Z*firstWeight y x := by
    intro x;unfold Z;ring
  simp_rw [f]
  refine sum_subset r fun x k w => ?_
  have h : ¬(x:ℝ) ≤ Z*firstWeight y x := by
    intro a
    have q := (Nat.le_floor_iff g).mpr (a.trans
      (mul_le_of_le_one_right g (first_range y x).2))
    exact w (mem_Icc.mpr ⟨(mem_Icc.mp k).1,q⟩)
  exact flag_no h

theorem mast_unfold (p : 0 ≤ X) (o : 0 < y) :
    mastTotal X y = ∑ x ∈ Icc 1 ⌊X⌋₊, mastFlags y x (X*firstWeight y x) := by
  rw [mastTotal]
  simp_rw [mast_extended p o,mastFlags]
  exact Summable.tsum_finsetSum (fun x u =>
    mast_flags_sum o (mem_Icc.mp u).1 (X*firstWeight y x))

end CollatzConjecture.Ceiling.IntegerWordCount

namespace CollatzConjecture.Ceiling.IntegerWordCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight MaximalOccupation FirstExitPredecessors FirstWordCount IntegerTreeResidue
open MovingLanding (total total_card total_norm)
open RayAccounting (path_end)
open Frontier (DensityList targetExcess density_list target_test)
open CertifiedTargetMargin (branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
open TritPeakSlope (net_pos net_zero)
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

open NeighbourSlopeWalk

/-- All integer inverse paths, including repeats. There is no
imposed bound on the length or on the positive start. -/
def mastWords (X : ℝ) (y : ℕ) : Set (ℕ×ℕ) :=
  {z | 0 < z.1 ∧ MastPair X y z.1 z.2}

lemma mast_support (p : 0 ≤ X) {z : ℕ×ℕ} (u : z ∈ mastWords X y) :
    z.1 ∈ Icc 1 ⌊X⌋₊ := by
  have a := (keel_slope u.2.1).mp u.2.2
  exact mem_Icc.mpr ⟨u.1,(Nat.le_floor_iff p).mpr (a.trans
    (mul_le_of_le_one_right p (path_range ..).2))⟩

lemma mast_pair_sum (p : 0 ≤ X) (o : 0 < y) :
    HasSum (fun z : ℕ × ℕ => flag (z ∈ mastWords X y)) (mastTotal X y) := by
  have f (x : ℕ) (u : x ∈ Icc 1 ⌊X⌋₊) :
      HasSum (fun t => flag ((x,t) ∈ mastWords X y))
        (mastFlags y x (X*firstWeight y x)) := by
    have d : 0 < x := (mem_Icc.mp u).1
    simpa only [mastWords,Set.mem_ofPred_eq,d,true_and] using mast_word_sum p o d
  have j (x : ℕ) (a : x ∉ Icc 1 ⌊X⌋₊) (t : ℕ) :
      flag ((x,t) ∈ mastWords X y) = 0 := flag_no fun g => a (mast_support p g)
  have k (x : ℕ) (a : x ∉ Icc 1 ⌊X⌋₊) :
      ∑' t, flag ((x,t) ∈ mastWords X y) = 0 := by simp_rw [j x a];simp
  have h : Summable (fun z : ℕ × ℕ => flag (z ∈ mastWords X y)) := by
    rw [summable_prod_of_nonneg (fun _ => (flag_bounds _).1)]
    refine ⟨fun x => ?_,summable_of_ne_finset_zero k⟩
    by_cases v : x ∈ Icc 1 ⌊X⌋₊
    · exact (f x v).summable
    exact summable_zero.congr fun t => (j x v t).symm
  have a := h.hasSum
  rw [h.tsum_prod,tsum_eq_sum k] at a
  rw [mast_unfold p o,← sum_congr rfl fun x u => (f x u).tsum_eq]
  exact a

end CollatzConjecture.Ceiling.IntegerWordCount

namespace CollatzConjecture.Ceiling.IntegerWordCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight MaximalOccupation FirstExitPredecessors FirstWordCount IntegerTreeResidue
open MovingLanding (total total_card total_norm)
open RayAccounting (path_end)
open Frontier (DensityList targetExcess density_list target_test)
open CertifiedTargetMargin (branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
open TritPeakSlope (net_pos net_zero)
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

open NeighbourSlopeWalk

theorem mast_finite (p : 0 ≤ X) (o : 0 < y) : (mastWords X y).Finite := by
  have v := (mast_pair_sum p o).summable.tendsto_cofinite_zero
  have h : ∀ᶠ z : ℕ×ℕ in cofinite, z ∉ mastWords X y := by
    filter_upwards [v.eventually (gt_mem_nhds zero_lt_one)] with z u
    intro g
    exact u.ne (flag_yes g)
  exact (mem_cofinite.mp h).subset (fun _ a b => b a)

theorem mast_count (p : 0 ≤ X) (o : 0 < y) :
    ((mastWords X y).ncard:ℝ) = mastTotal X y := by
  let h := mast_finite p o
  have a : ∀ z ∉ h.toFinset, flag (z ∈ mastWords X y) = 0 :=
    fun _ e => flag_no (mt h.mem_toFinset.mpr e)
  rw [← (mast_pair_sum p o).tsum_eq,tsum_eq_sum a,Set.ncard_eq_toFinset_card _ h]
  rw [sum_congr rfl fun z u => flag_yes (h.mem_toFinset.mp u),sum_const,nsmul_eq_mul,mul_one]

theorem mast_counts (e : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ y, 0 < y →
      |scale*(lapGap y*(mastWords X y).ncard)/X-hitTrace y| < ε := by
  filter_upwards [eventually_ge_atTop 0,mast_uniform e] with X p a
  intro y o
  rw [mast_count p o]
  exact a y o

theorem mast_residue (o : 0 < y) :
    Tendsto (fun X : ℝ => scale*(mastWords (X*y) y).ncard/X)
      atTop (𝓝 (traceValue y)) := by
  have u : Tendsto (fun X : ℝ => X*y) atTop atTop :=
    Tendsto.atTop_mul_const (by positivity) tendsto_id
  have h := ((mast_fixed o).comp u).const_mul (y:ℝ)
  rw [traceValue,mul_comm (rootValue y)]
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with X p
  rw [Function.comp_apply,mast_count (by positivity) o]
  field_simp

end CollatzConjecture.Ceiling.IntegerWordCount

namespace CollatzConjecture.Ceiling.IntegerWordCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight MaximalOccupation FirstExitPredecessors FirstWordCount IntegerTreeResidue
open MovingLanding (total total_card total_norm)
open RayAccounting (path_end)
open Frontier (DensityList targetExcess density_list target_test)
open CertifiedTargetMargin (branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
open TritPeakSlope (net_pos net_zero)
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

open NeighbourSlopeWalk

lemma mast_start (b : 0 < x) (q : (x:ℝ) ≤ X*firstWeight y x) : Arrive y x := by
  obtain ⟨t,h,_⟩ := (keel_first_iff b).mp q
  exact ⟨t,h⟩

lemma mast_three_total (p : 0 ≤ X) (o : 0 < y) (a : 3 ∣ y) :
    mastTotal X y ≤ X/y := by
  have g : mastTotal 0 y = 0 := by
    refine le_antisymm ?_ (mast_total_nn ..)
    apply le_of_mul_le_mul_left _ (mast_gap o).1
    rw [mul_zero]
    exact (mast_total_sum le_rfl o).2
  rw [mast_recur p o,mast_three o a,mul_zero,g,add_zero]
  let S := (Icc 1 ⌊X⌋₊).filter (fun x : ℕ => (x:ℝ) ≤ X*firstWeight y x)
  let U := Icc 1 ⌊X/y⌋₊
  have v : S ⊆ U.image (fun z => z*y) := by
    intro x h
    obtain ⟨l,q⟩ := mem_filter.mp h
    obtain ⟨b,w⟩ := mem_Icc.mp l
    obtain ⟨i,z⟩ := mast_start b q
    have r := (spur_only a i x z).1
    refine mem_image.mpr ⟨2^i,mem_Icc.mpr ⟨show 0 < 2^i by positivity,?_⟩,r.symm⟩
    rw [Nat.le_floor_iff (by positivity),le_div_iff₀ (by positivity),← Nat.cast_mul,← r]
    exact (Nat.le_floor_iff p).mp w
  have t := (card_le_card v).trans card_image_le
  have b : U.card = ⌊X/y⌋₊ := by simp [U]
  rw [b] at t
  exact (Nat.cast_le.mpr t).trans (Nat.floor_le (by positivity))

end CollatzConjecture.Ceiling.IntegerWordCount

namespace CollatzConjecture.Ceiling.IntegerWordCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight MaximalOccupation FirstExitPredecessors FirstWordCount IntegerTreeResidue
open MovingLanding (total total_card total_norm)
open RayAccounting (path_end)
open Frontier (DensityList targetExcess density_list target_test)
open CertifiedTargetMargin (branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
open TritPeakSlope (net_pos net_zero)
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

open NeighbourSlopeWalk

lemma mast_first_upper :
    ∃ B : ℝ, 0 < B ∧ ∀ y, ¬3 ∣ y → ∀ X : ℝ, 0 ≤ X →
      scale*keelFirst X y ≤ (B*hitTrace y)*X := by
  obtain ⟨B,h,v⟩ := maximal_visit
  refine ⟨B,h,fun y u X p => ?_⟩
  let m := ⌊X⌋₊
  have o : 0 < y := by omega
  have a : (keelFirst X y:ℝ) ≤ total m (Arrive y) := by
    rw [keelFirst,total_card]
    refine Nat.cast_le.mpr (card_le_card fun x w => ?_)
    obtain ⟨b,q⟩ := mem_filter.mp w
    exact mem_filter.mpr ⟨b,mast_start (mem_Icc.mp b).1 q⟩
  have b : positiveStartsFraction (Arrive y) m * m = total m (Arrive y) := by
    rw [← total_norm]
    rcases Nat.eq_zero_or_pos m with e|e
    · simp [e,total]
    rw [div_mul_cancel₀ _ (by positivity)]
  have l := mul_le_mul_of_nonneg_right (v y u m) (Nat.cast_nonneg m)
  rw [mul_assoc,b] at l
  exact (mul_le_mul_of_nonneg_left a scale_pos.le).trans (l.trans
    (mul_le_mul_of_nonneg_left (Nat.floor_le p) (mul_nonneg h.le (mast_trace o).1)))

lemma mast_upper :
    ∃ B : ℝ, 0 < B ∧ ∀ y, ¬3 ∣ y → ∀ X : ℝ, 0 ≤ X →
      scale*mastTotal X y ≤ B*rootValue y*X := by
  obtain ⟨B,h,v⟩ := mast_first_upper
  refine ⟨B,h,fun y u X p => ?_⟩
  have o : 0 < y := by omega
  have q (j : ℕ) :
      0 ≤ scale*(keelFirst (X*mastLap y^j) y:ℝ) ∧
        scale*(keelFirst (X*mastLap y^j) y:ℝ) ≤ (B*hitTrace y*X)*mastLap y^j :=
    ⟨mul_nonneg scale_pos.le (Nat.cast_nonneg _),
      by rw [mul_assoc (B*hitTrace y)];exact v y u _ (mul_nonneg p (mast_power o j).1)⟩
  have a := (mast_major (mul_nonneg (mul_nonneg h.le (mast_trace o).1) p) o q).2
  rw [tsum_mul_left,hitTrace,← mul_assoc B,mul_comm B (lapGap y),
    mul_assoc (lapGap y) B,mul_assoc (lapGap y)] at a
  exact le_of_mul_le_mul_left a (mast_gap o).1

end CollatzConjecture.Ceiling.IntegerWordCount

namespace CollatzConjecture.Ceiling.IntegerWordCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight MaximalOccupation FirstExitPredecessors FirstWordCount IntegerTreeResidue
open MovingLanding (total total_card total_norm)
open RayAccounting (path_end)
open Frontier (DensityList targetExcess density_list target_test)
open CertifiedTargetMargin (branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
open TritPeakSlope (net_pos net_zero)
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

open NeighbourSlopeWalk

/-- Raw integer count multiplied by the local loss. -/
noncomputable def mastLoss (X : ℝ) (y : ℕ) :=
  (1-factor y)*(scale*(mastWords X y).ncard/X)

lemma mast_loss_limit (y : ℕ) : Tendsto (fun X => mastLoss X y) atTop (𝓝 (traceCost y)) := by
  rw [cost_eq,paid]
  rcases Nat.eq_zero_or_pos y with rfl|o
  · simp [mastLoss,factor]
  refine ((mast_fixed o).const_mul (1-factor y)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with X p
  rw [mastLoss,mast_count p o]

lemma mast_loss_nn (p : 0 ≤ X) (y : ℕ) : 0 ≤ mastLoss X y := by
  exact mul_nonneg (sub_nonneg.mpr (factor_le _)) (div_nonneg
    (mul_nonneg scale_pos.le (Nat.cast_nonneg _)) p)

lemma mast_enough :
    ∃ r : ℕ → ℝ, Summable r ∧ ∀ X : ℝ, 0 < X → ∀ y, ‖mastLoss X y‖ ≤ r y := by
  obtain ⟨B,h,v⟩ := mast_upper
  refine ⟨_,(trace_cost_sum.mul_left B).add
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left scale),fun X p y => ?_⟩
  have s := scale_pos
  rw [Real.norm_of_nonneg (mast_loss_nn p.le _)]
  change mastLoss X y ≤ B*traceCost y+scale*(1/(y:ℝ)^2)
  rcases Nat.eq_zero_or_pos y with rfl|o
  · simp [mastLoss,factor,cost_eq,paid]
  rw [mastLoss,mast_count p.le o]
  by_cases a : 3 ∣ y
  · rw [spur_cost_zero a,mul_zero,zero_add]
    have w : scale*mastTotal X y/X ≤ scale/y := by
      rw [div_le_iff₀ p]
      exact (mul_le_mul_of_nonneg_left (mast_three_total p.le o a) s.le).trans_eq (by ring)
    exact (mul_le_mul (spur_fee o) w
      (div_nonneg (mul_nonneg s.le (mast_total_nn ..)) p.le) (by positivity)).trans_eq (by ring)
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  rw [cost_eq,paid,mul_left_comm B]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ p).mpr (v y a X p.le))
    (sub_nonneg.mpr (factor_le _))

end CollatzConjecture.Ceiling.IntegerWordCount

namespace CollatzConjecture.Ceiling.IntegerWordCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight MaximalOccupation FirstExitPredecessors FirstWordCount IntegerTreeResidue
open MovingLanding (total total_card total_norm)
open RayAccounting (path_end)
open Frontier (DensityList targetExcess density_list target_test)
open CertifiedTargetMargin (branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
open TritPeakSlope (net_pos net_zero)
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


/-- All tree losses jointly, including the multiples of three. -/
theorem mast_total_variation :
    Tendsto (fun X => ∑' y, ‖mastLoss X y - traceCost y‖)
      atTop (𝓝 0) := by
  obtain ⟨r,a,h⟩ := mast_enough
  have t : Tendsto (fun X => ∑' y, ‖mastLoss X y - traceCost y‖)
      atTop (𝓝 (∑' _ : ℕ, (0:ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (a.add trace_cost_sum.norm) ?_ ?_
    · intro y
      simpa only [sub_self,norm_zero] using ((mast_loss_limit y).sub_const (traceCost y)).norm
    filter_upwards [eventually_gt_atTop 0] with X e y
    rw [norm_norm]
    exact (norm_sub_le ..).trans (add_le_add_left (h X e y) _)
  simpa only [tsum_zero] using t

theorem mast_total :
    Tendsto (fun X => ∑' y, mastLoss X y) atTop (𝓝 (scale-netLimit)) := by
  obtain ⟨r,a,h⟩ := mast_enough
  rw [← trace_total,add_sub_cancel_right]
  exact tendsto_tsum_of_dominated_convergence a mast_loss_limit (by
    filter_upwards [eventually_gt_atTop 0] with X e
    exact h X e)

theorem mast_portion (P : ℕ → Prop) :
    Tendsto (fun X => portion P (mastLoss X)) atTop (𝓝 (portion P traceCost)) := by
  obtain ⟨r,a,h⟩ := mast_enough
  refine tendsto_tsum_of_dominated_convergence a
    (fun y => (mast_loss_limit y).const_mul _) ?_
  filter_upwards [eventually_gt_atTop 0] with X e y
  rw [norm_mul,Real.norm_of_nonneg (flag_bounds _).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (flag_bounds _).2).trans (h X e y)

end CollatzConjecture.Ceiling.IntegerWordCount

namespace CollatzConjecture.Ceiling.IntegerWordCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight MaximalOccupation FirstExitPredecessors FirstWordCount IntegerTreeResidue
open MovingLanding (total total_card total_norm)
open RayAccounting (path_end)
open Frontier (DensityList targetExcess density_list target_test)
open CertifiedTargetMargin (branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
open TritPeakSlope (net_pos net_zero)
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


noncomputable def mastHome (X : ℝ) (n : ℕ) :=
  ∑' y, flag (Settled n y)*mastLoss X y

theorem mast_home (p : DensityList f) (n : ℝ → ℕ)
    (q : Tendsto n atTop atTop) :
    Tendsto (fun X => mastHome X (n X)) atTop (𝓝 (scale*f 1)) := by
  obtain ⟨r,a,h⟩ := mast_enough
  rw [← spur_home_mass p]
  unfold mastHome portion
  refine tendsto_tsum_of_dominated_convergence a ?_ ?_
  · intro y
    refine ((mast_loss_limit y).const_mul (flag (ReachesOne y))).congr' ?_
    filter_upwards [q.eventually (settled_eventually y)] with X e
    change Settled (n X) y ↔ ReachesOne y at e
    rw [e]
  filter_upwards [eventually_gt_atTop 0] with X e y
  rw [norm_mul,Real.norm_of_nonneg (flag_bounds _).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (flag_bounds _).2).trans (h X e y)

theorem mast_balance (p : DensityList f) (n : ℝ → ℕ)
    (q : Tendsto n atTop atTop) :
    Tendsto (fun X => (∑' y, mastLoss X y) - mastHome X (n X)) atTop
      (𝓝 (scale*(1-f 1)-netLimit)) := by
  rw [show scale*(1-f 1)-netLimit = (scale-netLimit)-scale*f 1 by ring]
  exact mast_total.sub (mast_home p n q)

end CollatzConjecture.Ceiling.IntegerWordCount

namespace CollatzConjecture.Ceiling.IntegerWordCount
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight MaximalOccupation FirstExitPredecessors FirstWordCount IntegerTreeResidue
open MovingLanding (total total_card total_norm)
open RayAccounting (path_end)
open Frontier (DensityList targetExcess density_list target_test)
open CertifiedTargetMargin (branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
open TritPeakSlope (net_pos net_zero)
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


theorem mast_escape :
    Tendsto (fun X => ∑' y, mastLoss X y) atTop (𝓝 scale) ↔ NoDivergentOrbit := by
  constructor
  · intro h x _
    have c := tendsto_nhds_unique mast_total h
    by_contra v
    linarith only [c,net_pos v]
  intro u
  simpa only [net_zero u,sub_zero] using mast_total

theorem mast_sign (p : DensityList f) (n : ℝ → ℕ)
    (q : Tendsto n atTop atTop) (k : 16 ≤ K)
    (h : ∃ᶠ X in (atTop : Filter ℝ), 2*branches K*(scale-mastHome X (n X))^2 ≤ scale^2) :
    targetExcess K f ≤ 0 := by
  apply certified_by_density p k
  have t := (((mast_home p n q).const_sub scale).pow 2).const_mul (2*(branches K:ℝ))
  have a : 2*branches K*(scale-scale*f 1)^2 ≤ scale^2 := by
    by_contra! e
    obtain ⟨_,u,v⟩ := (h.and_eventually (t.eventually (lt_mem_nhds e))).exists
    exact u.not_gt v
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos scale_pos)
  rw [one_mul]
  exact le_trans (le_of_eq (by ring)) a

theorem mast_criterion (n : ℝ → ℕ) (q : Tendsto n atTop atTop) :
    Tendsto (fun X => mastHome X (n X)) atTop (𝓝 scale) ↔
      ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1 := by
  obtain ⟨f,p⟩ := density_list
  constructor
  · intro h
    have a : f 1 = 1 := by
      have g := tendsto_nhds_unique (mast_home p n q) h
      exact mul_left_cancel₀ scale_pos.ne' (g.trans (mul_one scale).symm)
    apply (target_test p).mp
    intro K
    have g : 16 ≤ max K 16 := le_max_right ..
    exact sub_nonpos.mp ((excess_mono_list f (le_max_left K 16)).trans
      (certified_by_density p g (by rw [a];norm_num)))
  intro u
  have a : f 1 = 1 := by
    refine tendsto_nhds_unique (p 1) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with m b
    have g : ∀ i : ℕ, reachesTarget 1 (i+1) := fun i => u _ (by omega)
    simp [predecessorFraction,positiveStartsFraction,g,b.ne']
  simpa only [a,mul_one] using mast_home p n q

end CollatzConjecture.Ceiling.IntegerWordCount
