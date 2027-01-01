import Collatz.Community.Ledger.SimultaneousPassageClock
import Collatz.Community.Ledger.BroadClockCriterion
import Collatz.Community.Ledger.UniformFirstWeight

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
# Ryan Sandford's two-arm clock and the signed score through Hart

For n-180aded0aa, n-5d936fa00b and n-0f15084d1a. Apply
SimultaneousPassageClock and the existing BroadClockCriterion,
which uses Pandoro343's formalization of Matthew Hart's route.
Use the actual restart and block counts from WholeOctaveBlocks.
No universal quantification over alternative row data.

* wake_clock. At the fourth-root launch, for EVERY fixed a the
  number of starts missing either clock window is O_a(2^k/k^a).
  The center is any integer within one of (k-U) log(2)/lambda.
  The radius is (floor(sqrt(k))+1)*(floor(log2(k))+1).
* wake_rows. Keep exactly the pairs with both clock tests and
  distinct first landing values, in either order. The broad cap
  has no effect on these rows.
* wake_comparison. The difference between the two signed totals
  is O_a(M 2^k/k^a), uniformly for every horizon M.
* wake_transfer. With M the ceiling cube root, the one-sided
  k^(3/4) score hypothesis is equivalent for the broad and narrow
  clocks. Even the choice of a valid center can depend on k.
* wake_open_steps, wake_log_steps, wake_sign. Either the indicated
  power bound or the stronger logarithmic bound would give both
  open steps and every fixed target inequality.

The signed upper bound is open. No Collatz conclusion is asserted
without an explicit extra hypothesis.
-/

namespace CollatzConjecture.Ceiling.NarrowClockCriterion
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SimultaneousPassageClock BroadClockOrientation BroadClockCriterion WholeOctaveBlocks SelectedBlockTime FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower RareOctaveFlux SelectedScoreAtFour
open Frontier (DensityList targetExcess target_test)
open UniformFirstWeight (two_square_cut)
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

/-- The integer radius in Ryan Sandford's two-arm interface. -/
def wakeRadius (k : ℕ) := (Nat.sqrt k+1)*(Nat.log 2 k+1)

lemma wake_upper (p : 3 ≤ k) (v : k ≤ L) (u : L ≤ k+3) :
    driftUnit L ≤ 2*driftUnit k := by
  have g : (3:ℝ) ≤ k := by exact_mod_cast p
  have b : (L:ℝ) ≤ (k:ℝ)+3 := by exact_mod_cast u
  have s : 0 < (L:ℝ) := by exact_mod_cast show 0 < L by omega
  have q : Real.log L ≤ 2*Real.log k := by
    have d := Real.log_le_log s (by nlinarith only [b,g] : (L:ℝ) ≤ (k:ℝ)^2)
    rwa [Real.log_pow,Nat.cast_ofNat] at d
  have h : Real.log (L:ℝ) ≥ 0 := Real.log_nonneg (by exact_mod_cast show 1 ≤ L by omega)
  have f : (driftUnit L)^2 ≤ (2*driftUnit k)^2 := by
    rw [drift_sq (by omega),mul_pow,drift_sq (by omega)]
    have t := mul_le_mul (by linarith only [g,b] : (L:ℝ) ≤ 2*k) q h (by positivity)
    linarith only [t]
  nlinarith only [drift_unit_nn k,drift_unit_nn L,f]

lemma wake_lower (p : 1 ≤ k) :
    Real.sqrt k * Real.log k ≤ wakeRadius k := by
  have g := Nat.lt_succ_sqrt k
  have h : Real.sqrt k ≤ (↑(Nat.sqrt k+1:ℕ):ℝ) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by rw [pow_two];exact_mod_cast g.le⟩
  have q : (k:ℝ) ≤ 2^(Nat.log 2 k+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le
  have v := Real.log_le_log (by positivity) q
  rw [Real.log_pow] at v
  have b := v.trans (mul_le_of_le_one_right (Nat.cast_nonneg _)
    (by linarith only [Real.log_two_lt_d9]))
  rw [wakeRadius,Nat.cast_mul]
  exact mul_le_mul h b (Real.log_nonneg (by exact_mod_cast p)) (Nat.cast_nonneg _)

lemma wake_radius (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, C * driftUnit k ≤ wakeRadius k := by
  filter_upwards [eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (C^2))] with k p v
  change C^2 ≤ Real.log k at v
  have h := Real.log_nonneg (by exact_mod_cast p : (1:ℝ) ≤ k)
  have a : (C*driftUnit k)^2 ≤ (Real.sqrt k * Real.log k)^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),drift_sq p]
    linarith only [mul_le_mul_of_nonneg_right v (mul_nonneg (Nat.cast_nonneg k) h)]
  exact (le_of_sq_le_sq a (by positivity)).trans (wake_lower p)

end CollatzConjecture.Ceiling.NarrowClockCriterion

namespace CollatzConjecture.Ceiling.NarrowClockCriterion
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SimultaneousPassageClock BroadClockOrientation BroadClockCriterion WholeOctaveBlocks SelectedBlockTime FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower RareOctaveFlux SelectedScoreAtFour
open Frontier (DensityList targetExcess target_test)
open UniformFirstWeight (two_square_cut)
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

def WakeCenter (k U c : ℕ) :=
  |(c:ℝ)-((k:ℝ)-U)*Real.log 2/scale| ≤ 1

def WakeGood (k U c x : ℕ) :=
  ∃ t y : ℕ, DropsBelow (2^U) t x y ∧ |(t:ℝ)-c| ≤ wakeRadius k

def WakeOK (k U c x : ℕ) := WakeGood k U c x ∧ WakeGood k U c (3*x+2)

lemma wake_center (e : WakeCenter k U a) :
    |scale*a-((k:ℝ)-U)*Real.log 2| ≤ 1 := by
  have g : scale ≤ 1 := by
    rw [drift_scale]
    linarith only [Real.log_two_lt_d9,Real.log_three_gt_d9]
  have s := scale_pos
  have t := mul_le_mul_of_nonneg_left e s.le
  rw [← abs_of_pos s,← abs_mul,abs_of_pos s,mul_sub,mul_div_cancel₀ _ s.ne',mul_one] at t
  exact t.trans g

lemma wake_window (p : 3 ≤ k) (v : k ≤ j) (u : j ≤ k+2) (e : WakeCenter k U b)
    (w : DriftWindow a U j x) :
    ∃ t y, DropsBelow (2^U) t x y ∧
      |(t:ℝ)-b| ≤ 4000*((a:ℝ)+1)*driftUnit k := by
  obtain ⟨t,y,h,g⟩ := w
  refine ⟨t,y,h,?_⟩
  have d := wake_upper p (show k ≤ j+1 by omega) (by omega)
  have f : driftBudget a (j+1) ≤ 480*((a:ℝ)+1)*driftUnit k := by
    rw [driftBudget]
    linarith only [mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ (a:ℝ)+1)]
  have l : 0 ≤ (j:ℝ)+1-k := by linarith only [Nat.cast_le (α:=ℝ) |>.mpr v]
  have r : (j:ℝ)+1-k ≤ 3 := by
    have q : (j:ℝ) ≤ k+2 := by exact_mod_cast u
    linarith only [q]
  have z : ((j:ℝ)+1-k)*Real.log 2 ≤ 3 :=
    (mul_le_of_le_one_right l (by linarith only [Real.log_two_lt_d9])).trans r
  have Z := mul_nonneg l (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  have A := drift_unit_large p
  have B := mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) (drift_unit_nn k)
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 14/100)
  refine (mul_le_mul_of_nonneg_right drift_lower (abs_nonneg _)).trans ?_
  rw [← abs_of_pos scale_pos,← abs_mul,mul_sub]
  have q := abs_le.mp (wake_center e)
  exact abs_le.mpr ⟨by linarith only [q.2,(abs_le.mp g).1,Z,A,B,f],
    by linarith only [q.1,(abs_le.mp g).2,z,A,B,f]⟩

end CollatzConjecture.Ceiling.NarrowClockCriterion

namespace CollatzConjecture.Ceiling.NarrowClockCriterion
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SimultaneousPassageClock BroadClockOrientation BroadClockCriterion WholeOctaveBlocks SelectedBlockTime FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower RareOctaveFlux SelectedScoreAtFour
open Frontier (DensityList targetExcess target_test)
open UniformFirstWeight (two_square_cut)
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

lemma wake_arm (p : 3 ≤ k) (v : U ≤ k) (e : WakeCenter k U b)
    (u : 2^k ≤ x) (q : x < 2^(k+3)) (w : ¬DriftOutside a U x)
    (l : 4000*((a:ℝ)+1)*driftUnit k ≤ wakeRadius k) : WakeGood k U b x := by
  let j := Nat.log 2 x
  have g : k ≤ j := Nat.le_log_of_pow_le (by decide) u
  have f : 0 < x := lt_of_lt_of_le (by positivity) u
  have h : j < k+3 := Nat.log_lt_of_lt_pow f.ne' q
  have r : DriftWindow a U j x := by
    by_contra t
    exact w ⟨U,le_rfl,j,v.trans g,Nat.pow_log_le_self _ f.ne',
      Nat.lt_pow_succ_log_self (by decide) x,t⟩
  obtain ⟨i,y,d,s⟩ := wake_window p g (by omega) e r
  exact ⟨i,y,d,s.trans l⟩

lemma wake_pair (p : 3 ≤ k) (v : U ≤ k) (e : WakeCenter k U b)
    (w : x ∈ Ico (2^k) (2^(k+1))) (u : ¬DriftOutside a U x)
    (g : ¬DriftOutside a U (3*x+2))
    (l : 4000*((a:ℝ)+1)*driftUnit k ≤ wakeRadius k) : WakeOK k U b x := by
  obtain ⟨q,t⟩ := mem_Ico.mp w
  have f : 2^(k+3) = 4*2^(k+1) := by
    rw [show k+3=k+1+2 by omega,pow_add,mul_comm];rfl
  exact ⟨wake_arm p v e q (by omega) u l,wake_arm p v e (by omega) (by omega) g l⟩

noncomputable def wakeMiss (k U b : ℕ) :=
  (Ico (2^k) (2^(k+1))).filter fun x => ¬WakeOK k U b x

lemma wake_subset (p : 3 ≤ k) (v : U ≤ k) (e : WakeCenter k U b)
    (l : 4000*((a:ℝ)+1)*driftUnit k ≤ wakeRadius k) :
    wakeMiss k U b ⊆ population (DriftOutside a U) (2^(k+3)) ∪
      (population (DriftOutside a U) (2^(k+3))).image (fun z => z/3) := by
  intro x r
  obtain ⟨w,h⟩ := mem_filter.mp r
  obtain ⟨q,t⟩ := mem_Ico.mp w
  have f : 2^(k+3) = 4*2^(k+1) := by
    rw [show k+3=k+1+2 by omega,pow_add,mul_comm];rfl
  have z : 0 < 2^k := by positivity
  by_cases u : DriftOutside a U x
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,u⟩)
  have g : DriftOutside a U (3*x+2) := by
    by_contra y
    exact h (wake_pair p v e w u y l)
  exact mem_union_right _ (mem_image.mpr ⟨3*x+2,mem_filter.mpr
    ⟨mem_Icc.mpr ⟨by omega,by omega⟩,g⟩,by omega⟩)

end CollatzConjecture.Ceiling.NarrowClockCriterion

namespace CollatzConjecture.Ceiling.NarrowClockCriterion
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SimultaneousPassageClock BroadClockOrientation BroadClockCriterion WholeOctaveBlocks SelectedBlockTime FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower RareOctaveFlux SelectedScoreAtFour
open Frontier (DensityList targetExcess target_test)
open UniformFirstWeight (two_square_cut)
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

/-- Two-arm clock on the original starts, with explicit polynomials
in the lower height exponent and the integer radius of n-5d936fa00b. -/
theorem wake_height (a : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∃ K : ℕ, ∀ k U b : ℕ, K ≤ U → U ≤ k →
      WakeCenter k U b →
      ((wakeMiss k U b).card:ℝ)*(U:ℝ)^a ≤ B*2^k := by
  obtain ⟨A,t,v⟩ := drift_simultaneous a
  obtain ⟨J,g⟩ := eventually_atTop.mp v
  obtain ⟨L,h⟩ := eventually_atTop.mp (wake_radius (4000*(a+1:ℝ)))
  refine ⟨16*A,by positivity,J+L+3,fun k U b e u p => ?_⟩
  let S := population (DriftOutside a U) (2^(k+3))
  have c := (card_le_card (wake_subset (by omega : 3 ≤ k) u p (h k (by omega)))).trans
    (card_union_le ..)
  have f : (wakeMiss k U b).card ≤ S.card+S.card := c.trans (Nat.add_le_add_left card_image_le _)
  have q := g U (by omega) (2^(k+3))
  rw [Nat.cast_pow,Nat.cast_ofNat,pow_add (2:ℝ)] at q
  have r := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr f)
    (by positivity : 0 ≤ (U:ℝ)^a)
  rw [Nat.cast_add] at r
  change (S.card:ℝ)*U^a ≤ _ at q
  linarith only [q,r]

theorem wake_clock (a : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∃ K : ℕ, ∀ k U b : ℕ, K ≤ k →
      U ≤ k → k < (U+1)^4 → WakeCenter k U b →
      ((wakeMiss k U b).card:ℝ)*(k:ℝ)^a ≤ B*2^k := by
  obtain ⟨A,t,J,g⟩ := wake_height (4*a)
  refine ⟨A*(16:ℝ)^a,by positivity,(J+1)^4,fun k U b e u p q => ?_⟩
  have f : J < U := by
    by_contra! h
    exact p.not_ge ((Nat.pow_le_pow_left (by omega : U+1 ≤ J+1) _).trans e)
  have v : (k:ℝ)^a ≤ (16:ℝ)^a * (U:ℝ)^(4*a) := by
    have d : k ≤ 16*U^4 := by
      exact p.le.trans ((Nat.pow_le_pow_left (by omega : U+1 ≤ 2*U) 4).trans_eq
        (by rw [mul_pow];rfl))
    rw [pow_mul,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast d) _
  exact (mul_le_mul_of_nonneg_left v (Nat.cast_nonneg _)).trans (by
    linarith only [mul_le_mul_of_nonneg_right (g k U b f.le u q)
      (by positivity : 0 ≤ (16:ℝ)^a)])

end CollatzConjecture.Ceiling.NarrowClockCriterion

namespace CollatzConjecture.Ceiling.NarrowClockCriterion
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SimultaneousPassageClock BroadClockOrientation BroadClockCriterion WholeOctaveBlocks SelectedBlockTime FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower RareOctaveFlux SelectedScoreAtFour
open Frontier (DensityList targetExcess target_test)
open UniformFirstWeight (two_square_cut)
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

/-- A canonical integer center. -/
noncomputable def wakeDate (k U : ℕ) :=
  ⌊((k:ℝ)-U)*Real.log 2/scale⌋₊

lemma wake_canonical (p : U ≤ k) : WakeCenter k U (wakeDate k U) := by
  let X := ((k:ℝ)-U)*Real.log 2/scale
  have b : 0 ≤ X := div_nonneg
    (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr p)) (Real.log_pos (by norm_num)).le) scale_pos.le
  change |(⌊X⌋₊:ℝ)-X| ≤ 1
  exact abs_le.mpr ⟨by linarith only [Nat.lt_floor_add_one X],by linarith only [Nat.floor_le b]⟩

lemma wake_cap (k : ℕ) : wakeRadius k ≤ 8*(k+1) := by
  have h : Nat.log 2 k + 1 ≤ 4*(Nat.sqrt k+1) := by
    rcases lt_or_ge (Nat.log 2 k) 4 with g|g
    · omega
    have d : 0 < k := lt_of_lt_of_le (show 0 < Nat.log 2 k by omega) (Nat.log_le_self 2 k)
    have f := (two_square_cut g).trans (Nat.pow_log_le_self _ d.ne')
    have t := Nat.lt_succ_sqrt' k
    have a : Nat.log 2 k < Nat.sqrt k+1 := lt_of_not_ge fun u =>
      (f.trans_lt t).not_ge (Nat.pow_le_pow_left u _)
    omega
  have a : (Nat.sqrt k+1)^2 ≤ 2*((Nat.sqrt k)^2+1) := by
    have d := sq_nonneg ((Nat.sqrt k:ℤ)-1)
    zify
    nlinarith
  exact (Nat.mul_le_mul_left _ h).trans (by nlinarith [Nat.sqrt_le k,a])

lemma wake_date_cap (e : WakeCenter k U b) (h : |(t:ℝ)-b| ≤ wakeRadius k) :
    t ≤ 150*(k+3) := by
  have v := (abs_le.mp (wake_center e)).2
  have u := (abs_le.mp h).2
  have f : (wakeRadius k:ℝ) ≤ 8*((k:ℝ)+1) := by exact_mod_cast wake_cap k
  have q : (t:ℝ) ≤ 150*((k:ℝ)+3) := by
    linarith only [v,u,f,mul_le_mul_of_nonneg_right drift_lower (Nat.cast_nonneg b),
      mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg k),
      mul_nonneg (Nat.cast_nonneg U) (Real.log_pos (by norm_num : (1:ℝ)<2)).le,
      Nat.cast_nonneg (α:=ℝ) k]
  exact_mod_cast q

end CollatzConjecture.Ceiling.NarrowClockCriterion

namespace CollatzConjecture.Ceiling.NarrowClockCriterion
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SimultaneousPassageClock BroadClockOrientation BroadClockCriterion WholeOctaveBlocks SelectedBlockTime FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower RareOctaveFlux SelectedScoreAtFour
open Frontier (DensityList targetExcess target_test)
open UniformFirstWeight (two_square_cut)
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

lemma wake_launch (e : WakeCenter k U b) (w : WakeGood k U b x) :
    launch k U x < 2^U := by
  obtain ⟨t,y,p,c⟩ := w
  have v : T^[t] x < 2^U := p.1.symm ▸ p.2.1
  by_contra! h
  exact v.not_ge (lag_none h _ (wake_date_cap e c))

/-- Keep the two first entries in either order. The B-arm score
already gives zero for a missed restart. -/
noncomputable def wakeRows (k U b : ℕ) :=
  (broadRows k U).filter (WakeOK k U b)

lemma wake_rows (e : WakeCenter k U b) :
    wakeRows k U b = (inputRow k).filter (fun x =>
      WakeOK k U b x ∧ launch k U x ≠ launch k U (3*x+2)) := by
  ext x
  simp only [wakeRows,broadRows,mem_filter]
  exact ⟨fun ⟨⟨r,_,_,v⟩,w⟩ => ⟨r,w,v⟩,fun ⟨r,w,v⟩ =>
    ⟨⟨r,wake_launch e w.1,wake_launch e w.2,v⟩,w⟩⟩

lemma wake_remove (k U b : ℕ) :
    (broadRows k U) \ (wakeRows k U b) ⊆ wakeMiss k U b := by
  intro x v
  obtain ⟨l,r⟩ := mem_sdiff.mp v
  exact mem_filter.mpr ⟨(mem_filter.mp l).1,fun p => r (mem_filter.mpr ⟨l,p⟩)⟩

lemma wake_arm_score (k U M x : ℕ) (u : 0 < x) :
    |armScore k U M x| ≤ 62*M := by
  let z := restartAt k M (launch k U x)
  let m := blockNumber k U M x
  have f : 64*(m:ℝ) ≤ M := by exact_mod_cast number_le k U M x
  have l : (-128:ℝ)*m ≤ armScore k U M x := by
    change _ ≤ ∑ j ∈ range m, blockCost (T^[64*j] z)
    refine le_trans (b:=∑ _j ∈ range m, (-128:ℝ)) ?_ ?_
    · rw [sum_const,nsmul_eq_mul,card_range,mul_comm]
    exact sum_le_sum fun j _ => by
      rw [blockCost]
      linarith only [sq_nonneg (clockBias (T^[64*j] z) 64)]
  have g : armScore k U M x ≤ 3968*m := (arm_price k U M u).2
  exact abs_le.mpr ⟨by linarith only [l,f,Nat.cast_nonneg (α:=ℝ) M],
    by linarith only [g,f]⟩

end CollatzConjecture.Ceiling.NarrowClockCriterion

namespace CollatzConjecture.Ceiling.NarrowClockCriterion
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SimultaneousPassageClock BroadClockOrientation BroadClockCriterion WholeOctaveBlocks SelectedBlockTime FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower RareOctaveFlux SelectedScoreAtFour
open Frontier (DensityList targetExcess target_test)
open UniformFirstWeight (two_square_cut)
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

noncomputable def wakeScore (k U b M : ℕ) :=
  tideScore k U M (wakeRows k U b)

lemma wake_remove_score (k U b M : ℕ) :
    |broadScore k U M-wakeScore k U b M| ≤ 62*M*(wakeMiss k U b).card := by
  let S := (broadRows k U) \ (wakeRows k U b)
  have f : wakeRows k U b ⊆ broadRows k U := filter_subset ..
  rw [broadScore,wakeScore,tideScore,tideScore,← sum_sdiff_eq_sub f]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_sum (s:=S) (g:=fun _ => 62*(M:ℝ))
    fun x _ => wake_arm_score k U M _ (by omega : 0 < 3*x+2)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (wake_remove k U b))) (by positivity)

/-- Every fixed inverse power, on the full octave and the
original horizon. No independence with the score is needed. -/
theorem wake_comparison (a : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∃ K : ℕ, ∀ k U b M : ℕ, K ≤ k →
      U ≤ k → k < (U+1)^4 → WakeCenter k U b →
      (k:ℝ)^a * |broadScore k U M-wakeScore k U b M| ≤ B*2^k*M := by
  obtain ⟨A,h,J,v⟩ := wake_clock a
  refine ⟨62*A,by positivity,J,fun k U b M g u q c => ?_⟩
  have t := mul_le_mul_of_nonneg_left (wake_remove_score k U b M)
    (by positivity : 0 ≤ (k:ℝ)^a)
  linarith only [t,mul_le_mul_of_nonneg_left (v k U b g u q c) (Nat.cast_nonneg (α:=ℝ) M)]

noncomputable def wakeBrief (k b : ℕ) := wakeScore k (broadU k) b (broadM k)

theorem wake_brief :
    ∃ B : ℝ, 0 < B ∧ ∃ K : ℕ, ∀ k b : ℕ, K ≤ k → WakeCenter k (broadU k) b →
      (k:ℝ)^(1/2+1/4:ℝ) * |broadBrief k-wakeBrief k b| ≤ B*2^k*broadM k := by
  obtain ⟨A,h,J,v⟩ := wake_comparison 1
  obtain ⟨L,u⟩ := broad_calendar
  refine ⟨A,h,J+L+1,fun k b g c => ?_⟩
  have t := v k _ b (broadM k) (by omega)
    ((u k (by omega)).2.2.1.trans (Nat.div_le_self ..)) (broad_fourth k).2 c
  have q : (k:ℝ)^(1/2+1/4:ℝ) ≤ k := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast show 1 ≤ k by omega : (1:ℝ) ≤ k)
      (by norm_num : (1/2+1/4:ℝ) ≤ 1)
  rw [pow_one] at t
  exact (mul_le_mul_of_nonneg_right q (abs_nonneg _)).trans t

end CollatzConjecture.Ceiling.NarrowClockCriterion

namespace CollatzConjecture.Ceiling.NarrowClockCriterion
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SimultaneousPassageClock BroadClockOrientation BroadClockCriterion WholeOctaveBlocks SelectedBlockTime FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower RareOctaveFlux SelectedScoreAtFour
open Frontier (DensityList targetExcess target_test)
open UniformFirstWeight (two_square_cut)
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

/-- An eligible center exists at every k. -/
lemma wake_exists (k : ℕ) : WakeCenter k (broadU k) (wakeDate k (broadU k)) := by
  apply wake_canonical
  exact (Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) _).trans (broad_fourth k).1

def WakeInput :=
  ∃ (C : ℝ) (J : ℕ), ∀ k ≥ J, ∃ b, WakeCenter k (broadU k) b ∧
    (k:ℝ)^(1/2+1/4:ℝ)*wakeBrief k b ≤ C*2^k*broadM k

theorem wake_transfer :
    WakeInput ↔ ∃ (C : ℝ) (J : ℕ), ∀ k ≥ J,
      (k:ℝ)^(1/2+1/4:ℝ)*broadBrief k ≤ C*2^k*broadM k := by
  obtain ⟨B,_,K,d⟩ := wake_brief
  constructor
  · rintro ⟨C,J,u⟩
    refine ⟨B+C,K+J,fun k p => ?_⟩
    obtain ⟨b,v,w⟩ := u k (by omega)
    have g := mul_le_mul_of_nonneg_left (le_abs_self (broadBrief k-wakeBrief k b))
      (by positivity : 0 ≤ (k:ℝ)^(1/2+1/4:ℝ))
    linarith only [g.trans (d k b (by omega) v),w]
  rintro ⟨C,J,u⟩
  refine ⟨B+C,K+J,fun k p => ⟨_,wake_exists k,?_⟩⟩
  have g := mul_le_mul_of_nonneg_left
    (neg_le_abs (broadBrief k-wakeBrief k (wakeDate k (broadU k))))
    (by positivity : 0 ≤ (k:ℝ)^(1/2+1/4:ℝ))
  linarith only [g.trans (d k _ (by omega) (wake_exists k)),u k (by omega)]

theorem wake_log (C : ℝ) (u : 0 < C) (J : ℕ)
    (p : ∀ k ≥ J, ∃ b, WakeCenter k (broadU k) b ∧
        Real.sqrt k*wakeBrief k b ≤ C*2^k*kk k) : WakeInput := by
  obtain ⟨B,_,h⟩ := broad_budget
  refine ⟨C*B,J+1,fun k q => ?_⟩
  obtain ⟨b,v,w⟩ := p k (by omega)
  refine ⟨b,v,?_⟩
  have g : 0 < k := by omega
  rw [← broad_quarter g,mul_assoc]
  have z := h k (broadM k) g (by have := (broad_cube g).2;omega)
  have f := mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ C*2^k)
  exact (mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ (k:ℝ)^(1/4:ℝ))).trans
    (by linarith only [f])

end CollatzConjecture.Ceiling.NarrowClockCriterion

namespace CollatzConjecture.Ceiling.NarrowClockCriterion
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SimultaneousPassageClock BroadClockOrientation BroadClockCriterion WholeOctaveBlocks SelectedBlockTime FirstExitPredecessors ComponentContrast PassageCount HighComponentPower UniformPassagePower RareOctaveFlux SelectedScoreAtFour
open Frontier (DensityList targetExcess target_test)
open UniformFirstWeight (two_square_cut)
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

/-- Only the signed bound on the actual finite sample is an input. -/
theorem wake_open_steps (p : WakeInput) : NoNontrivialCycle ∧ NoDivergentOrbit := by
  obtain ⟨C,J,u⟩ := wake_transfer.mp p
  exact broad_open_steps C J u

theorem wake_log_steps (C : ℝ) (u : 0 < C) (J : ℕ)
    (p : ∀ k ≥ J, ∃ b, WakeCenter k (broadU k) b ∧
        Real.sqrt k*wakeBrief k b ≤ C*2^k*kk k) :
    NoNontrivialCycle ∧ NoDivergentOrbit :=
  wake_open_steps (wake_log C u J p)

theorem wake_sign (p : WakeInput) (q : DensityList f) (K : ℕ) :
    targetExcess K f ≤ 0 := by
  obtain ⟨u,v⟩ := wake_open_steps p
  exact sub_nonpos.mpr ((target_test q).mpr (collatz_of_open_steps u v) K)

end CollatzConjecture.Ceiling.NarrowClockCriterion
