import Collatz.Community.Ledger.InwardBalance
import Collatz.Community.Ledger.ShortcutSparsity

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
# Restoring the component weight and the ordinary entrance squares

Parts (2) and the gate term of (4) of n-7862752986. We reuse the
integer-trace shift and the common-set door law from InwardBalance.

* cambrai_shift and cambrai_density. On an invariant label, the
  signed high-half mass plus the shifted odd losses is the full
  component weight. Pass to the limit to recover scale * density.
* cambrai_arrival, cambrai_ordinary. For each nonperiodic ordinary
  target, correct for the odd parent skipped by a shortcut. Starting
  the upstream test after one ordinary step multiplies that parent's
  initial trace by its discount. Both expressions are nonnegative.
* cambrai_read_limit and cambrai_cap. Compute the local weight and
  all the upstream charges from one finite table. A single constant
  times the scaled visit density dominates at every positive depth.
* cambrai_energy. Exclude 8. Sum squares over the finite list of
  verified entrances. For any diverging depth n and any diverging
  cutoff M < 3^n the result tends to scale^2 times the probability
  of the event OtherFork. In particular M can grow very slowly.

The other term in (4), for escaping orbits, is separate. This does
not assert the vanishing of either limiting probability.
-/

namespace CollatzConjecture.Ceiling.RestoredEntranceSquares
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting HighComponentPower TritBandScreen InwardBalance MaximalOccupation ShortcutSparsity
open CommonOrbitPower hiding flag_yes flag_no flag_bounds excess_mono_list event_nonneg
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


/-- For an invariant label the moving shift has no boundary payment.
This is the finite identity before either limit in the restoration. -/
theorem cambrai_shift (v : ∀ x, P (T x) ↔ P x) (n : ℕ) :
    portion P (newTrit n) + portion P (paid (shiftedH n)) = portion P supply := by
  have a := congrArg (portion P) (funext (shift_balance n))
  have g : (fun x => P (T x)) = P := funext fun x => propext (v x)
  rw [portion_add P (trit_summable n) (pushed_series T (shift_paid_sum n)),
    portion_preimage P (shift_paid_sum n),
    portion_add P supply_summable ((pushed_series T (shift_absolute n)).sub (shift_absolute n)),
    portion_sub P (pushed_series T (shift_absolute n)) (shift_absolute n),
    portion_preimage P (shift_absolute n),g,sub_self,add_zero] at a
  exact a

lemma cambrai_return (v : ∀ x, P (T x) ↔ P x) (n x : ℕ) :
    P (turn^[n] x) ↔ P x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',turn]
    split <;> simp only [v,ih]

lemma cambrai_preimage (v : ∀ x, P (T x) ↔ P x) (n : ℕ) :
    portion P (newTrit n) = portion P (fun x => discount x n * newTrit 0 x) := by
  have m := trit_transport 0 n
  rw [zero_add] at m
  rw [m,portion_preimage P (trit_discount_sum 0 n),
    show (fun x => P (turn^[n] x)) = P from funext fun x => propext (cambrai_return v n x)]

end CollatzConjecture.Ceiling.RestoredEntranceSquares

namespace CollatzConjecture.Ceiling.RestoredEntranceSquares
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting HighComponentPower TritBandScreen InwardBalance MaximalOccupation ShortcutSparsity
open CommonOrbitPower hiding flag_yes flag_no flag_bounds excess_mono_list event_nonneg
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


lemma cambrai_label_limit (v : ∀ x, P (T x) ↔ P x) :
    Tendsto (fun n => portion P (newTrit n)) atTop (𝓝 (portion P keptTrit)) := by
  simp_rw [cambrai_preimage v]
  unfold portion
  apply tendsto_tsum_of_dominated_convergence newTrit_first.norm
  · intro y
    exact ((to_kept y).mul_const (newTrit 0 y)).const_mul _
  refine Eventually.of_forall fun n y => ?_
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (flag_bounds _).1]
  apply (mul_le_of_le_one_left (norm_nonneg _) (flag_bounds _).2).trans
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (discount_pos ..)]
  exact mul_le_of_le_one_left (norm_nonneg _) (discount_le ..)

/-- Equation (2) in n-7862752986. One identity for both types of
component and for any invariant union, including the home basin. -/
theorem cambrai_restore (v : ∀ x, P (T x) ↔ P x) :
    portion P keptTrit + portion P traceCost = portion P supply :=
  tendsto_nhds_unique
    (((cambrai_label_limit v).add (shift_paid_limit P)).congr (cambrai_shift v))
    tendsto_const_nhds

theorem cambrai_density (v : ∀ x, P (T x) ↔ P x)
    (u : Tendsto (positiveStartsFraction P) atTop (𝓝 ρ)) :
    portion P keptTrit + portion P traceCost = scale * ρ :=
  (cambrai_restore v).trans (invariant_formula v u)

end CollatzConjecture.Ceiling.RestoredEntranceSquares

namespace CollatzConjecture.Ceiling.RestoredEntranceSquares
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting HighComponentPower TritBandScreen InwardBalance MaximalOccupation ShortcutSparsity
open CommonOrbitPower hiding flag_yes flag_no flag_bounds excess_mono_list event_nonneg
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


/-- A shortcut path whose ordinary trajectory sees a has to reach
[0,a], even if it skips a itself. -/
lemma cambrai_needs (a : ℕ) : NeedsVisit a (reachesTarget a) := by
  rintro x ⟨i,u⟩
  induction i using Nat.strong_induction_on generalizing x with
  | ind i ih =>
    by_cases h : x ≤ a
    · exact ⟨0,h⟩
    cases i with
    | zero => exact (h (le_of_eq u)).elim
    | succ i =>
      rw [Function.iterate_succ_apply] at u
      suffices v : ∃ t, T^[t] (T x) ≤ a by
        obtain ⟨t,z⟩ := v
        exact ⟨t+1,by rw [Function.iterate_succ_apply];exact z⟩
      rcases Nat.even_or_odd x with e|o
      · rw [show T x = collatzStep x by simp [T,collatzStep,e]]
        exact ih i (by omega) _ u
      have g : collatzStep x = 2*T x := by
        rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr o),T_odd o]
      cases i with
      | zero =>
        rw [Function.iterate_zero_apply,g,T_odd o] at u
        omega
      | succ i =>
        rw [Function.iterate_succ_apply,g,show collatzStep (2*T x) = T x by simp [collatzStep]] at u
        exact ih i (by omega) _ u

lemma cambrai_late (h : a < x) : reachesTarget a (T x) ↔ reachesTarget a x := by
  refine ⟨fun q => follows (T_collatz x) q, fun q => ordinary_skippable q ?_⟩
  rintro (e|⟨o,e⟩)
  · omega
  rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr o)] at e
  omega

end CollatzConjecture.Ceiling.RestoredEntranceSquares

namespace CollatzConjecture.Ceiling.RestoredEntranceSquares
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting HighComponentPower TritBandScreen InwardBalance MaximalOccupation ShortcutSparsity
open CommonOrbitPower hiding flag_yes flag_no flag_bounds excess_mono_list event_nonneg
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


noncomputable def cambraiEntry (w : ℕ → ℝ) (a : ℕ) :=
  ∑ x ∈ range (2*(a+1)), flag (Passes x a) * w x

lemma cambrai_toll (v : ¬Cyclic a) :
    edgeToll a (reachesTarget a) rootValue = -cambraiEntry rootValue a := by
  rw [edgeToll,cambraiEntry,← sum_neg_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases q : Passes x a
  · rw [flag_yes q,flag_yes (passes_here q),flag_no (passes_next q v)]
    ring
  have t : reachesTarget a (T x) ↔ reachesTarget a x :=
    ⟨fun h => follows (T_collatz x) h,fun h => ordinary_skippable h q⟩
  rw [flag_no q,t,sub_self,zero_mul,neg_zero]

/-- Ordinary arrival from a shortcut trace. If an odd parent skips
the target, include that parent at full weight and begin testing for
upstream losses only after one shortcut. -/
theorem cambrai_arrival (p : DensityList f) (v : ¬Cyclic a) :
    cambraiEntry rootValue a +
      portion (fun x => reachesTarget a (T x)) traceCost = scale*f a := by
  have g := finite_visit_trace (R:=a) (cambrai_needs a)
    (fun _ q => cambrai_late q) (p a)
  rwa [cambrai_toll v,sub_neg_eq_add,add_comm] at g

end CollatzConjecture.Ceiling.RestoredEntranceSquares

namespace CollatzConjecture.Ceiling.RestoredEntranceSquares
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting HighComponentPower TritBandScreen InwardBalance MaximalOccupation ShortcutSparsity
open CommonOrbitPower hiding flag_yes flag_no flag_bounds excess_mono_list event_nonneg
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


def CambraiSkip (x a : ℕ) := Odd x ∧ collatzStep x = a

lemma cambrai_short (q : CambraiSkip x a) : x < 2*(a+1) := by
  obtain ⟨o,rfl⟩ := q
  rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr o)]
  omega

lemma cambrai_flags (v : ¬Cyclic a) (x : ℕ) :
    flag (reachesTarget a (collatzStep x)) =
      flag (reachesTarget a (T x)) + flag (CambraiSkip x a) := by
  by_cases q : CambraiSkip x a
  · rw [flag_yes q,flag_yes (show reachesTarget a (collatzStep x) from ⟨0,q.2⟩),
      flag_no (passes_next (Or.inr q) v),zero_add]
  rw [flag_no q,add_zero]
  rcases Nat.even_or_odd x with e|o
  · rw [show T x = collatzStep x by simp [T,collatzStep,e]]
  have g : collatzStep x = 2*T x := by
    rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr o),T_odd o]
  have r : collatzStep (collatzStep x) = T x := by rw [g];simp [collatzStep]
  apply congrArg flag
  apply propext
  constructor
  · rintro ⟨_|i,u⟩
    · exact (q ⟨o,u⟩).elim
    rw [Function.iterate_succ_apply,r] at u
    exact ⟨i,u⟩
  rintro ⟨i,u⟩
  exact ⟨i+1,by rw [Function.iterate_succ_apply,r,u]⟩

lemma cambrai_split (v : ¬Cyclic a) :
    portion (fun x => reachesTarget a (collatzStep x)) traceCost =
      portion (fun x => reachesTarget a (T x)) traceCost +
      ∑ x ∈ range (2*(a+1)), flag (CambraiSkip x a)*traceCost x := by
  have t := (masked_sum trace_cost_sum (fun x => reachesTarget a (T x))).tsum_add
    (masked_sum trace_cost_sum (fun x => CambraiSkip x a))
  have g : (∑' x, flag (CambraiSkip x a)*traceCost x) =
      ∑ x ∈ range (2*(a+1)), flag (CambraiSkip x a)*traceCost x := by
    apply tsum_eq_sum
    intro x h
    rw [flag_no (fun p => h (mem_range.mpr (cambrai_short p))),zero_mul]
  simp only [portion,cambrai_flags v,add_mul]
  rw [← g]
  exact t

end CollatzConjecture.Ceiling.RestoredEntranceSquares

namespace CollatzConjecture.Ceiling.RestoredEntranceSquares
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting HighComponentPower TritBandScreen InwardBalance MaximalOccupation ShortcutSparsity
open CommonOrbitPower hiding flag_yes flag_no flag_bounds excess_mono_list event_nonneg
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


noncomputable def cambraiFactor (x a : ℕ) :=
  if CambraiSkip x a then factor x else flag (x = a)

noncomputable def cambraiOrdinary (w : ℕ → ℝ) (a : ℕ) :=
  ∑ x ∈ range (2*(a+1)), cambraiFactor x a * w x

lemma cambrai_factor_nn (x a : ℕ) : 0 ≤ cambraiFactor x a := by
  rw [cambraiFactor]
  split
  · exact (factor_pos x).le
  exact (flag_bounds _).1

lemma cambrai_local (x a : ℕ) :
    cambraiFactor x a * rootValue x + flag (CambraiSkip x a)*traceCost x =
      flag (Passes x a) * rootValue x := by
  by_cases q : CambraiSkip x a
  · have m : Passes x a := Or.inr q
    rw [cambraiFactor,ite_eq_left q,flag_yes q,flag_yes m,
      cost_eq,paid]
    ring
  have t : Passes x a ↔ x = a := or_iff_left q
  rw [cambraiFactor,ite_eq_right q,flag_no q,zero_mul,add_zero,t]

/-- At every nonperiodic ordinary site, the two local terms are
u(a) and β(p) u(p) for its possible odd parent p. The loss is now
tested from the first ordinary successor. -/
theorem cambrai_ordinary (p : DensityList f) (v : ¬Cyclic a) :
    cambraiOrdinary rootValue a +
      portion (fun x => reachesTarget a (collatzStep x)) traceCost = scale*f a := by
  rw [cambrai_split v,← cambrai_arrival p v]
  have z := sum_congr (s₁:=range (2*(a+1))) rfl (fun x _ => cambrai_local x a)
  rw [sum_add_distrib] at z
  unfold cambraiEntry cambraiOrdinary
  linarith only [z]

end CollatzConjecture.Ceiling.RestoredEntranceSquares

namespace CollatzConjecture.Ceiling.RestoredEntranceSquares
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting HighComponentPower TritBandScreen InwardBalance MaximalOccupation ShortcutSparsity
open CommonOrbitPower hiding flag_yes flag_no flag_bounds excess_mono_list event_nonneg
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


noncomputable def cambraiW (n x : ℕ) := h n x / (x:ℝ)

def CambraiSeen (M a x : ℕ) :=
  ∃ i < M, collatzStep^[i] (collatzStep x) = a

noncomputable def cambraiRead (n M a : ℕ) :=
  cambraiOrdinary (cambraiW n) a + tableRead n (M+1) (CambraiSeen M a)

lemma cambrai_w_limit (x : ℕ) :
    Tendsto (fun n => cambraiW n x) atTop (𝓝 (rootValue x)) := by
  rcases Nat.eq_zero_or_pos x with rfl|u
  · have t := root_limit 0
    simpa [shiftedH,cambraiW] using t
  have v : (x:ℝ) ≠ 0 := by positivity
  simpa only [cambraiW,mul_div_cancel_right₀ _ v] using
    (positive_integer_trace x u).div_const (x:ℝ)

lemma cambrai_w_nonneg (n y : ℕ) : 0 ≤ cambraiW n y :=
  div_nonneg (h_nonneg ..) (by positivity)

lemma cambrai_seen_limit (a x : ℕ) :
    ∀ᶠ M in atTop, CambraiSeen M a x ↔ reachesTarget a (collatzStep x) := by
  by_cases q : reachesTarget a (collatzStep x)
  · obtain ⟨i,u⟩ := q
    filter_upwards [eventually_gt_atTop i] with M h
    exact iff_of_true ⟨i,h,u⟩ ⟨i,u⟩
  exact Eventually.of_forall fun _ => iff_of_false (fun ⟨i,_,v⟩ => q ⟨i,v⟩) q

variable {N₀ M₀ : ℕ → ℕ}

theorem cambrai_read_limit (p : DensityList f) (v : ¬Cyclic a)
    (s : Tendsto N₀ atTop atTop) (r : Tendsto M₀ atTop atTop)
    (u : ∀ᶠ n in atTop, M₀ n < 3^(N₀ n)) :
    Tendsto (fun n => cambraiRead (N₀ n) (M₀ n) a) atTop (𝓝 (scale*f a)) := by
  rw [← cambrai_ordinary p v]
  refine Tendsto.add ?_ (one_table_limit s ((tendsto_add_atTop_nat 1).comp r)
    u (fun y => r.eventually (cambrai_seen_limit a y)))
  exact tendsto_finsetSum _ fun x _ => ((cambrai_w_limit x).comp s).const_mul _

end CollatzConjecture.Ceiling.RestoredEntranceSquares

namespace CollatzConjecture.Ceiling.RestoredEntranceSquares
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting HighComponentPower TritBandScreen InwardBalance MaximalOccupation ShortcutSparsity
open CommonOrbitPower hiding flag_yes flag_no flag_bounds excess_mono_list event_nonneg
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


lemma cambrai_w_bound (h₀ : TraceFloor C) (l : 0 < n) (y : ℕ) :
    cambraiW n y ≤ 2/C * rootValue y := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  have hv := every_depth h₀ k y
  have u := h₀.1
  rcases Nat.eq_zero_or_pos y with rfl|a
  · simp only [cambraiW,Nat.cast_zero,div_zero]
    exact mul_nonneg (by positivity) (root_nonneg _)
  rw [cambraiW,div_le_iff₀ (by positivity : 0 < (y:ℝ)),mul_assoc,← traceValue,
    div_mul_eq_mul_div,le_div_iff₀ u,mul_comm (h _ _)]
  exact hv

lemma cambrai_cost_bound (h₀ : TraceFloor C) (l : 0 < n) (y : ℕ) :
    tableCost n y ≤ 2/C * traceCost y := by
  rw [table_pay,cost_eq,paid,mul_left_comm (2/C)]
  exact mul_le_mul_of_nonneg_left (cambrai_w_bound h₀ l y) (sub_nonneg.mpr (factor_le _))

lemma cambrai_read_nonneg (n M a : ℕ) : 0 ≤ cambraiRead n M a := by
  refine add_nonneg (sum_nonneg fun x _ => ?_) (sum_nonneg fun x _ => ?_)
  · exact mul_nonneg (cambrai_factor_nn ..) (cambrai_w_nonneg ..)
  exact mul_nonneg (flag_bounds _).1 (table_nonneg ..)

lemma cambrai_forward (M a x : ℕ) :
    flag (CambraiSeen M a x) ≤ flag (reachesTarget a (collatzStep x)) := by
  by_cases q : CambraiSeen M a x
  · obtain ⟨i,u,v⟩ := q
    have r : reachesTarget a (collatzStep x) := ⟨i,v⟩
    rw [flag_yes r]
    exact (flag_bounds _).2
  rw [flag_no q]
  exact (flag_bounds _).1

end CollatzConjecture.Ceiling.RestoredEntranceSquares

namespace CollatzConjecture.Ceiling.RestoredEntranceSquares
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting HighComponentPower TritBandScreen InwardBalance MaximalOccupation ShortcutSparsity
open CommonOrbitPower hiding flag_yes flag_no flag_bounds excess_mono_list event_nonneg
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


/-- The domination for the *whole* ordinary estimate is uniform
in both cutoffs. The right side adds over incomparable gates. -/
theorem cambrai_cap (p : DensityList f) (h₀ : TraceFloor C)
    (l : 0 < n) (v : ¬Cyclic a) (M : ℕ) :
    cambraiRead n M a ≤ 2/C * (scale * f a) := by
  rw [← cambrai_ordinary p v,mul_add]
  refine add_le_add ?_ ?_
  · rw [cambraiOrdinary,cambraiOrdinary,mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_left_comm (2/C)]
    exact mul_le_mul_of_nonneg_left (cambrai_w_bound h₀ l x) (cambrai_factor_nn ..)
  have hc := h₀.1
  let Q := fun x => reachesTarget a (collatzStep x)
  have v₀ := (masked_sum trace_cost_sum Q).sum_le_tsum (range (M+1))
    (fun x _ => mul_nonneg (flag_bounds _).1 (cost_nonneg _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left v₀ (by positivity : 0 ≤ 2/C))
  rw [tableRead,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_left_comm (2/C)]
  exact mul_le_mul (cambrai_forward M a x) (cambrai_cost_bound h₀ l x)
    (table_nonneg ..) (flag_bounds _).1

def CambraiDoor (a : ℕ) := Door a ∧ a ≠ 8

noncomputable def cambraiDoors (M : ℕ) :=
  (range (M+1)).filter fun a => a ≠ 8 ∧ KnownDoor M a

lemma cambrai_in (h : a ∈ cambraiDoors M) : CambraiDoor a :=
  ⟨known_door (mem_filter.mp h).2.2,(mem_filter.mp h).2.1⟩

lemma cambrai_eventually (a : ℕ) :
    ∀ᶠ M in atTop, a ∈ cambraiDoors M ↔ CambraiDoor a := by
  by_cases q : CambraiDoor a
  · filter_upwards [eventually_shown q.1 q.2] with M h
    obtain ⟨r,s⟩ := mem_filter.mp h
    exact iff_of_true (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp r)),s⟩) q
  exact Eventually.of_forall fun _ => iff_of_false (fun h => q (cambrai_in h)) q

end CollatzConjecture.Ceiling.RestoredEntranceSquares

namespace CollatzConjecture.Ceiling.RestoredEntranceSquares
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting HighComponentPower TritBandScreen InwardBalance MaximalOccupation ShortcutSparsity
open CommonOrbitPower hiding flag_yes flag_no flag_bounds excess_mono_list event_nonneg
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


variable {μ : (Set ℕ → Prop) → ℝ}

noncomputable def cambraiSquare (f : ℕ → ℝ) (a : ℕ) :=
  if CambraiDoor a then f a^2 else 0

lemma cambrai_nn (f : ℕ → ℝ) (a : ℕ) : 0 ≤ cambraiSquare f a := by
  rw [cambraiSquare]
  split <;> positivity

lemma cambrai_summable (p : DensityList f) (w : CommonLaw μ) :
    Summable (cambraiSquare f) := by
  refine summable_of_sum_le (c:=μ OtherFork) (cambrai_nn f) (fun s => ?_)
  have e : ∀ᶠ t in atTop, ∀ a ∈ s.filter CambraiDoor, a ∈ shown t := by
    refine (Finset.eventually_all _).mpr (fun a z => ?_)
    have d := (mem_filter.mp z).2
    exact eventually_shown d.1 d.2
  simp only [cambraiSquare,← sum_filter]
  exact ge_of_tendsto (door_squares p w) (e.mono fun t q =>
    sum_le_sum_of_subset_of_nonneg (fun _ z => q _ z) (fun _ _ _ => sq_nonneg _))

lemma cambrai_list (s : Finset ℕ) (g : ℕ → ℝ) :
    (∑ a ∈ s, g a) = ∑' a, if a ∈ s then g a else 0 := by
  rw [tsum_eq_sum (s:=s)]
  · exact sum_congr rfl fun _ h => (ite_eq_left h).symm
  exact fun _ h => ite_eq_right h

theorem cambrai_other (p : DensityList f) (w : CommonLaw μ) :
    (∑' a, cambraiSquare f a) = μ OtherFork := by
  have t := door_squares p w
  simp_rw [cambrai_list] at t
  refine tendsto_nhds_unique ?_ t
  refine tendsto_tsum_of_dominated_convergence (cambrai_summable p w) (fun a => ?_) ?_
  · refine tendsto_const_nhds.congr' ?_
    by_cases q : CambraiDoor a
    · filter_upwards [eventually_shown q.1 q.2] with n h
      rw [cambraiSquare,ite_eq_left q,ite_eq_left h]
    filter_upwards with n
    rw [cambraiSquare,ite_eq_right q,ite_eq_right (fun h => q (shown_spec h))]
  refine Eventually.of_forall fun n a => ?_
  split
  next h =>
    rw [Real.norm_of_nonneg (sq_nonneg _),cambraiSquare,ite_eq_left (show CambraiDoor a from shown_spec h)]
  rw [norm_zero]
  exact cambrai_nn f a

end CollatzConjecture.Ceiling.RestoredEntranceSquares

namespace CollatzConjecture.Ceiling.RestoredEntranceSquares
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting HighComponentPower TritBandScreen InwardBalance MaximalOccupation ShortcutSparsity
open CommonOrbitPower hiding flag_yes flag_no flag_bounds excess_mono_list event_nonneg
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


variable {μ : (Set ℕ → Prop) → ℝ} {N₀ M₀ : ℕ → ℕ}

noncomputable def cambraiEnergy (n M : ℕ) :=
  ∑ a ∈ cambraiDoors M, cambraiRead n M a ^ 2

lemma cambrai_dom (p : DensityList f) (h₀ : TraceFloor C)
    (l : 0 < n) (M a : ℕ) :
    ‖if a ∈ cambraiDoors M then cambraiRead n M a^2 else (0:ℝ)‖ ≤
      (2/C * scale)^2 * cambraiSquare f a := by
  split
  next q =>
    have u := cambrai_in q
    rw [Real.norm_of_nonneg (sq_nonneg _),cambraiSquare,ite_eq_left u,← mul_pow,mul_assoc]
    exact pow_le_pow_left₀ (cambrai_read_nonneg ..) (cambrai_cap p h₀ l u.1.1 M) _
  rw [norm_zero]
  exact mul_nonneg (sq_nonneg _) (cambrai_nn ..)

/-- The foreign-fork term in n-7862752986 (4) from just the
lower of the two tables. The same M is used for testing a gate,
the largest paid odd start and the ordinary visit clock. -/
theorem cambrai_energy (p : DensityList f) (w : CommonLaw μ)
    (s : Tendsto N₀ atTop atTop) (r : Tendsto M₀ atTop atTop)
    (u : ∀ᶠ n in atTop, M₀ n < 3^(N₀ n)) :
    Tendsto (fun n => cambraiEnergy (N₀ n) (M₀ n)) atTop (𝓝 (scale^2 * μ OtherFork)) := by
  obtain ⟨C,h₀⟩ := floor_exists
  simp only [cambraiEnergy,cambrai_list,← cambrai_other p w,← tsum_mul_left]
  refine tendsto_tsum_of_dominated_convergence
    ((cambrai_summable p w).mul_left ((2/C * scale)^2)) (fun a => ?_) ?_
  · by_cases q : CambraiDoor a
    · rw [cambraiSquare,ite_eq_left q,← mul_pow]
      refine ((cambrai_read_limit p q.1.1 s r u).pow 2).congr' ?_
      filter_upwards [r.eventually (cambrai_eventually a)] with n h
      rw [ite_eq_left (h.mpr q)]
    rw [cambraiSquare,ite_eq_right q,mul_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [r.eventually (cambrai_eventually a)] with n h
    rw [ite_eq_right (mt h.mp q)]
  filter_upwards [s.eventually (eventually_gt_atTop 0)] with n h
  exact cambrai_dom p h₀ h _

end CollatzConjecture.Ceiling.RestoredEntranceSquares
