import Collatz.Community.Ledger.TritBandScreen
import Collatz.Community.Ledger.CommonOrbitPower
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
# One positive ternary table recovers the full two-parent obstruction

Uses the project's common law and the first-exit list in TritBandScreen.
The limiting sign remains open, as do both Collatz steps.

Set R=floor(3^(j+1)/2). Use ONLY v with R/2 < v <= R and
give v the nonnegative weight h (j+1) (2*v) / (2*v).

* For each y in bandRecords j, add weights of all v whose first
  shortcut exit from [0,R] is y (positiveColumn). The length
  restriction selects the column. It does not restrict its members.
  Add the squares of these columns to form positiveSquare.
* For paths confined to the box, group weights by the ordinary
  last vertex a before a cycle. Keep the extra doors in shown (j/3).
  Add the squares to form doorInwardSquare. The corresponding
  usual-cycle total is mainInlet. See finite_into and main_inlet_eight.
* open_density, closed_density. The sums for the selected exits
  and all other closed basins tend separately to scale times the
  densities of unbounded paths and bounded misses. scale=log(4/3)/2.
* positive_square_limit, cycle_inlet_limit. The limits are exactly
  scale^2 times the two common-event probabilities Infinite and
  OtherFork. Thus inwardExcess = positiveSquare + 2*doorInwardSquare
  recovers the full ordinary obstruction of CommonOrbitPower.
* inlet_sign. At any fixed K>=4, if reduced(K) * inwardExcess
  is at most mainInlet^2 at arbitrarily large j, then the
  LocalVisitTests sign holds at K. inlet_complete gives the
  equivalence for all K. No claim follows from one finite j.

Proof. Each column's signed supply telescopes to inward minus
outward weights. For the exits the total outward term tends to
zero by the list size and the project's two-depth trit estimate.
On the cycle side the correction is ordinaryH at each door, to
account also for a possible skipped odd peak. Use the common law
for the exact limits and the landing graph for the margin.
-/

namespace CollatzConjecture.Ceiling.InwardBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting HighComponentPower TritBandScreen
open SquareRootClock (DepthBound window_weight)
open CertifiedTargetMargin (Miss same_density at_eight reduced)
open CommonOrbitPower hiding flag_yes flag_no flag_bounds excess_mono_list event_nonneg
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

noncomputable def squareSupply (p : ℕ × ℕ) := supply p.1 * supply p.2

noncomputable def pairBill (Q : Set ℕ → Prop) :=
  ∑' p : ℕ × ℕ, flag (Q (Common p.1 p.2))*squareSupply p

lemma square_supply_sum : Summable squareSupply :=
  summable_mul_of_summable_norm supply_summable.norm supply_summable.norm

variable {Q : Set ℕ → Prop} {μ : (Set ℕ → Prop) → ℝ}

lemma pair_bill_sum (Q : Set ℕ → Prop) :
    Summable (fun p : ℕ × ℕ => flag (Q (Common p.1 p.2))*squareSupply p) := by
  apply Summable.of_norm_bounded square_supply_sum.norm
  intro p
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (flag_bounds _).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (flag_bounds _).2

theorem pair_flux (g : CommonLaw μ) (e : ClassEvent Q) :
    pairBill Q = scale^2*μ Q := by
  rw [pairBill,(pair_bill_sum Q).tsum_prod,pow_two,mul_assoc,← rows_flux g e,
    ← tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [rowValue,signedBill,← mul_assoc,mul_div_cancel₀ _ scale_pos.ne',← tsum_mul_right]
  refine tsum_congr fun y => ?_
  simp only [squareSupply]
  ring

end CollatzConjecture.Ceiling.InwardBalance

namespace CollatzConjecture.Ceiling.InwardBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting HighComponentPower TritBandScreen
open SquareRootClock (DepthBound window_weight)
open CertifiedTargetMargin (Miss same_density at_eight reduced)
open CommonOrbitPower hiding flag_yes flag_no flag_bounds excess_mono_list event_nonneg
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

noncomputable def escapeRate := (∑' x, freeSupply x) / scale

lemma escape_law : Tendsto (positiveStartsFraction (fun x => ¬Bounded x))
    atTop (𝓝 escapeRate) := by
  have g : ∀ x, ¬Bounded (T x) ↔ ¬Bounded x :=
    fun x => not_congr (ancestor_bounded (T_collatz x)).symm
  obtain ⟨d,v,_⟩ := odd_limit (P:=fun x => ¬Bounded x)
    (fun x => by simpa only [T_even] using (g (2*x)).symm) 0 (fun x _ => g x)
  unfold escapeRate freeSupply
  rw [invariant_formula g v,mul_div_cancel_left₀ _ scale_pos.ne']
  exact v

lemma escapeRate_nonneg : 0 ≤ escapeRate :=
  ge_of_tendsto' escape_law fun _ => by unfold positiveStartsFraction;positivity

end CollatzConjecture.Ceiling.InwardBalance

namespace CollatzConjecture.Ceiling.InwardBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting HighComponentPower TritBandScreen
open SquareRootClock (DepthBound window_weight)
open CertifiedTargetMargin (Miss same_density at_eight reduced)
open CommonOrbitPower hiding flag_yes flag_no flag_bounds excess_mono_list event_nonneg
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

lemma free_total : (∑' x, freeSupply x) = scale*escapeRate := by
  rw [escapeRate,mul_div_cancel₀ _ scale_pos.ne']

end CollatzConjecture.Ceiling.InwardBalance

namespace CollatzConjecture.Ceiling.InwardBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting HighComponentPower TritBandScreen
open SquareRootClock (DepthBound window_weight)
open CertifiedTargetMargin (Miss same_density at_eight reduced)
open CommonOrbitPower hiding flag_yes flag_no flag_bounds excess_mono_list event_nonneg
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

noncomputable def otherRate := signedBill Other / scale

lemma other_stays (x : ℕ) : Other (T x) ↔ Other x :=
  and_congr (ancestor_bounded (T_collatz x)).symm (not_congr (shortcut_one x 1).symm)

theorem other_fraction : Tendsto (positiveStartsFraction Other) atTop (𝓝 otherRate) := by
  obtain ⟨d,v,_⟩ := odd_limit (P:=Other)
    (fun x => by simpa only [T_even] using (other_stays (2*x)).symm) 0 (fun x _ => other_stays x)
  unfold otherRate signedBill
  rw [invariant_formula other_stays v,mul_div_cancel_left₀ _ scale_pos.ne']
  exact v

end CollatzConjecture.Ceiling.InwardBalance

namespace CollatzConjecture.Ceiling.InwardBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting HighComponentPower TritBandScreen
open SquareRootClock (DepthBound window_weight)
open CertifiedTargetMargin (Miss same_density at_eight reduced)
open CommonOrbitPower hiding flag_yes flag_no flag_bounds excess_mono_list event_nonneg
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

lemma home_bounded (a : One x) : Bounded x :=
  (ancestor_bounded a).mpr (show Cyclic 1 from ⟨3,by decide,by decide⟩).bounded

end CollatzConjecture.Ceiling.InwardBalance

namespace CollatzConjecture.Ceiling.InwardBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting HighComponentPower TritBandScreen
open SquareRootClock (DepthBound window_weight)
open CertifiedTargetMargin (Miss same_density at_eight reduced)
open CommonOrbitPower hiding flag_yes flag_no flag_bounds excess_mono_list event_nonneg
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

def Leaves (N x : ℕ) := ∃ i ≤ N, N ≤ T^[i] x

lemma exit_short (l : ∃ t, N ≤ T^[t] x) : Leaves N x := by
  let k := Nat.find l
  have v : N ≤ T^[k] x := Nat.find_spec l
  have p (i : ℕ) (u : i < k) : T^[i] x < N := lt_of_not_ge (Nat.find_min l u)
  have z (i j : ℕ) (t : i < j) (q : j < k) (s : T^[i] x = T^[j] x) : False := by
    have e : T^[k-j+i] x = T^[k] x := by
      rw [Function.iterate_add_apply,s,← Function.iterate_add_apply,Nat.sub_add_cancel q.le]
    exact (p _ (show k-j+i < k by omega)).not_ge (e.symm ▸ v)
  have r : (range k).card ≤ (range N).card := by
    refine card_le_card_of_injOn (fun i => T^[i] x)
      (fun i u => mem_range.mpr (p i (mem_range.mp u))) ?_
    intro i a j b s
    rcases lt_trichotomy i j with f|f|f
    · exact (z _ _ f (mem_range.mp b) s).elim
    · exact f
    exact (z _ _ f (mem_range.mp a) s.symm).elim
  exact ⟨k,by simpa only [card_range] using r,v⟩

end CollatzConjecture.Ceiling.InwardBalance

namespace CollatzConjecture.Ceiling.InwardBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting HighComponentPower TritBandScreen
open SquareRootClock (DepthBound window_weight)
open CertifiedTargetMargin (Miss same_density at_eight reduced)
open CommonOrbitPower hiding flag_yes flag_no flag_bounds excess_mono_list event_nonneg
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

variable {S A : Finset ℕ} {P Q : ℕ → Prop} {C : ℝ}

/-!
## First exit from [0,R] under the shortcut

The exit label is the first value above the cutoff. Look up
the whole preimage of a retained label, regardless of exit time.
-/

def CrossAt (R y x : ℕ) :=
  R < y ∧ ∃ n : ℕ, T^[n] x = y ∧ ∀ i < n, T^[i] x ≤ R

def Routes (R : ℕ) (S : Finset ℕ) (x : ℕ) :=
  ∃ y ∈ S, CrossAt R y x

lemma CrossAt.unique (p : CrossAt R y x) (q : CrossAt R z x) : y = z := by
  obtain ⟨l,i,rfl,u⟩ := p
  obtain ⟨m,j,rfl,v⟩ := q
  rcases lt_trichotomy i j with a|a|a
  · exact (l.not_ge (v i a)).elim
  · rw [a]
  exact (m.not_ge (u j a)).elim

lemma cross_above (r : R < x) : CrossAt R y x ↔ x = y := by
  constructor
  · rintro ⟨_,i,d,u⟩
    cases i
    · exact d
    exact (r.not_ge (u 0 (Nat.zero_lt_succ _))).elim
  rintro rfl
  exact ⟨r,0,rfl,by simp⟩

lemma cross_step (r : x ≤ R) : CrossAt R y (T x) ↔ CrossAt R y x := by
  constructor
  · rintro ⟨l,i,d,u⟩
    refine ⟨l,i+1,by rwa [Function.iterate_succ_apply],?_⟩
    rintro (_|a) k
    · exact r
    rw [Function.iterate_succ_apply]
    exact u a (by omega)
  rintro ⟨l,i,d,u⟩
  cases i with
  | zero =>
    rw [Function.iterate_zero_apply] at d
    omega
  | succ i =>
    rw [Function.iterate_succ_apply] at d
    refine ⟨l,i,d,fun a k => ?_⟩
    rw [← Function.iterate_succ_apply]
    exact u (a+1) (by omega)

lemma cross_finite : CrossAt R y x ↔
    R < y ∧ ∃ n ≤ R+1, T^[n] x = y ∧ ∀ i < n, T^[i] x ≤ R := by
  refine ⟨?_,fun ⟨l,n,_,e,u⟩ => ⟨l,n,e,u⟩⟩
  rintro ⟨l,n,e,u⟩
  refine ⟨l,n,?_,e,u⟩
  obtain ⟨i,m,v⟩ := exit_short (N:=R+1) (x:=x) ⟨n,by omega⟩
  by_contra! h
  have := u i (by omega)
  omega

lemma route_step (S : Finset ℕ) (r : x ≤ R) :
    Routes R S (T x) ↔ Routes R S x :=
  exists_congr fun _ => and_congr Iff.rfl (cross_step r)

lemma route_above (S : Finset ℕ) (r : R < x) :
    Routes R S x ↔ x ∈ S := by
  simp only [Routes,cross_above r,exists_eq_right']

lemma route_empty : ¬ Routes R ∅ x :=
  fun ⟨_,m,_⟩ => notMem_empty _ m

lemma short_ceiling (v : Bounded x) :
    ∃ B, ∀ n : ℕ, T^[n] x ≤ B := by
  obtain ⟨B,h⟩ := v
  refine ⟨B,fun n => ?_⟩
  obtain ⟨i,e⟩ := clock_reach shortcut_clock x n
  exact e ▸ h i

lemma band_floor_top : Tendsto bandFloor atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop (2*k)] with j h
  have u := Nat.lt_pow_self (n:=j+1) (by decide : 1 < 3)
  unfold bandFloor
  omega

end CollatzConjecture.Ceiling.InwardBalance

namespace CollatzConjecture.Ceiling.InwardBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting HighComponentPower TritBandScreen
open SquareRootClock (DepthBound window_weight)
open CertifiedTargetMargin (Miss same_density at_eight reduced)
open CommonOrbitPower hiding flag_yes flag_no flag_bounds excess_mono_list event_nonneg
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

variable {S A : Finset ℕ} {P Q : ℕ → Prop} {C : ℝ}

/-!
## A label in the graph

openGroup retains complete first-exit components. The complement
of home in the closed graph describes the other bounded fate.
All positive paths confined to the box eventually repeat.
-/

def openGroup (j : ℕ) := Routes (bandFloor j) (bandRecords j)

def closedOther (R x : ℕ) := (∀ i : ℕ, T^[i] x ≤ R) ∧ Miss x

lemma closed_step (u : x ≤ R) : closedOther R (T x) ↔ closedOther R x := by
  refine and_congr ?_ (not_congr (shortcut_one x 1).symm)
  constructor
  · intro v i
    cases i with
    | zero => exact u
    | succ i => rw [Function.iterate_succ_apply];exact v i
  exact fun v i => by rw [← Function.iterate_succ_apply];exact v _

lemma closed_low (p : closedOther R x) : x ≤ R := p.1 0

lemma closed_eventually (x : ℕ) :
    ∀ᶠ j in atTop, closedOther (bandFloor j) x ↔ Other x := by
  have d (R : ℕ) (u : closedOther R x) : Other x :=
    ⟨(hasBoundedOrbit_iff_shortcutBound x).mpr ⟨R,u.1⟩,u.2⟩
  by_cases a : Other x
  · obtain ⟨L,h⟩ := short_ceiling a.1
    filter_upwards [band_floor_top.eventually (eventually_ge_atTop L)] with j l
    exact ⟨d _,fun _ => ⟨fun i => (h i).trans l,a.2⟩⟩
  exact Eventually.of_forall fun _ => ⟨d _,fun t => (a t).elim⟩

lemma record_first (v : ¬Bounded x) :
    ∀ᶠ j in atTop, ∃ y ∈ bandRecords j, CrossAt (bandFloor j) y x := by
  filter_upwards [suffix_start x,band_location v,band_listed v,record_suffix v] with j a b u g
  refine ⟨_,mem_filter.mpr ⟨band_member.mpr ⟨u,b.2⟩,g⟩,?_,duration x (bandDate x j),
    steps_at_return x _,fun _ => band_predecessors v a.1⟩
  have h := band_reached v j
  have e : Odd (3^(j+1)) := Odd.pow (by decide : Odd (3:ℕ))
  rw [Nat.odd_iff] at e
  unfold bandFloor
  omega

lemma open_eventually (x : ℕ) :
    ∀ᶠ j in atTop, openGroup j x ↔ ¬Bounded x := by
  by_cases v : Bounded x
  · obtain ⟨L,h⟩ := short_ceiling v
    filter_upwards [band_floor_top.eventually (eventually_ge_atTop L)] with j l
    refine ⟨?_,fun a => (a v).elim⟩
    rintro ⟨_,_,u,i,rfl,_⟩
    exact (u.not_ge ((h i).trans l)).elim
  filter_upwards [record_first v] with j a
  exact ⟨fun _ => v,fun _ => a⟩

end CollatzConjecture.Ceiling.InwardBalance

namespace CollatzConjecture.Ceiling.InwardBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting HighComponentPower TritBandScreen
open SquareRootClock (DepthBound window_weight)
open CertifiedTargetMargin (Miss same_density at_eight reduced)
open CommonOrbitPower hiding flag_yes flag_no flag_bounds excess_mono_list event_nonneg
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

variable {S A : Finset ℕ} {P Q : ℕ → Prop} {C : ℝ}

/-!
## A single positive table on the literal inward edges

Use the row h (j+1) for every edge 2v -> v from above R to
at most R. The label is taken at v, on the inside.
-/

noncomputable def bandInward (j : ℕ) (P : ℕ → Prop) : ℝ :=
  ∑ v ∈ Ico (bandFloor j/2+1) (bandFloor j+1),
     flag (P v) * (h (j+1) (2*v) / (↑(2*v : ℕ) : ℝ))

lemma bandInward_table (j : ℕ) (P : ℕ → Prop) : bandInward j P = lowerIn (bandFloor j) P := by
  rw [lowerIn,← sum_filter,bandInward]
  refine sum_bij (fun v _ => 2*v) ?_ ?_ ?_ ?_
  · intro v m
    obtain ⟨l,u⟩ := mem_Ico.mp m
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,by rw [T_even];omega⟩
  · intro _ _ _ _ e
    omega
  · intro x a
    obtain ⟨u,b⟩ := mem_filter.mp a
    obtain ⟨l,f⟩ := mem_Ico.mp u
    have := (in_window l (Nat.lt_succ_of_le b)).1
    exact ⟨T x,mem_Ico.mpr ⟨by omega,by omega⟩,this.symm⟩
  intro v m
  obtain ⟨l,u⟩ := mem_Ico.mp m
  have g : Odd (3^(j+1)) := Odd.pow (by decide : Odd (3:ℕ))
  rw [Nat.odd_iff] at g
  unfold bandFloor at l u
  have f : 2*v < 3^(j+1) := by omega
  have b : 3^j ≤ 2*v := by rw [pow_succ'] at l;omega
  rw [T_even,TaoDensity.H,kk,shell_kk b f]

lemma bandInward_positive (j : ℕ) (P : ℕ → Prop) : 0 ≤ bandInward j P := by
  rw [bandInward_table]
  exact lowerIn_nonneg .. 

noncomputable def columnBill (R : ℕ) (P : ℕ → Prop) :=
  ∑ x ∈ range (R+1), flag (P x) * supply x

theorem bandInward_balance (p : ∀ x ≤ bandFloor j, P (T x) ↔ P x) :
    bandInward j P = columnBill (bandFloor j) P + lowerOut (bandFloor j) P := by
  have f : ∑ x ∈ range (bandFloor j+1), fluxToll P x = 0 := by
    refine sum_eq_zero fun x m => ?_
    rw [fluxToll,p x (Nat.le_of_lt_succ (mem_range.mp m)),sub_self,zero_mul]
  have e := boundary_local (bandFloor j) P
  rw [f,sub_zero] at e
  rw [bandInward_table,columnBill,e,sub_add_cancel]

lemma closed_out (R : ℕ) : lowerOut R (closedOther R) = 0 := by
  refine sum_eq_zero fun x _ => ?_
  split
  · rename_i h
    rw [flag_no (fun p => h.not_ge (closed_low p)),zero_mul]
  rfl

end CollatzConjecture.Ceiling.InwardBalance

namespace CollatzConjecture.Ceiling.InwardBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting HighComponentPower TritBandScreen
open SquareRootClock (DepthBound window_weight)
open CertifiedTargetMargin (Miss same_density at_eight reduced)
open CommonOrbitPower hiding flag_yes flag_no flag_bounds excess_mono_list event_nonneg
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

variable {S A : Finset ℕ} {P Q : ℕ → Prop} {C : ℝ}

/-!
## Cost of the selected outward edges

There is at most one shortcut edge out of the box at each
retained label. Its source is in the same ternary interval
as every inward edge. Apply the community oscillation theorem
at an intermediate depth before taking a peak bound.
-/

def bandOut (j : ℕ) (S : Finset ℕ) :=
  (range (bandFloor j+1)).filter (fun x => bandFloor j < T x ∧ T x ∈ S)

lemma out_position (a : x ∈ bandOut j S) :
    Odd x ∧ 3^j ≤ x ∧ x < 3^(j+1) := by
  obtain ⟨v,p,_⟩ := mem_filter.mp a
  have b := mem_range.mp v
  have o : Odd x := by
    by_contra e
    obtain ⟨r,z⟩ := Nat.not_odd_iff_even.mp e
    rw [z,← two_mul,T_even] at p
    omega
  have := T_odd o
  have f : Odd (3^j) := Odd.pow (by decide : Odd (3:ℕ))
  rw [Nat.odd_iff] at f
  have g : 0 < 3^j := by positivity
  unfold bandFloor at b p
  rw [pow_succ'] at b p ⊢
  exact ⟨o,by omega,by omega⟩

lemma out_labels (j : ℕ) (S : Finset ℕ) : (bandOut j S).card ≤ S.card := by
  refine card_le_card_of_injOn T (fun x a => (mem_filter.mp a).2.2) ?_
  intro x a y b e
  have := T_odd (out_position a).1
  have := T_odd (out_position b).1
  omega

lemma out_equal (j : ℕ) (S : Finset ℕ) :
    lowerOut (bandFloor j) (Routes (bandFloor j) S) =
      ∑ x ∈ bandOut j S, TaoDensity.H x := by
  rw [lowerOut,bandOut,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases a : bandFloor j < T x
  · rw [ite_eq_left a,route_above S a]
    by_cases b : T x ∈ S <;> simp [flag,a,b]
  simp [a]

lemma scale_before (p : 0 < j) : bandScale j ≤ j := by
  have v : 3^(j+1)/2 < 2^(2*(j+1)) :=
    (Nat.div_lt_self (by positivity) (by decide)).trans_le
      (by rw [pow_mul];exact Nat.pow_le_pow_left (by decide) _)
  have f := Nat.log_lt_of_lt_pow (show 3^(j+1)/2 ≠ 0 by have := band_floor j;unfold bandFloor at this;omega) v
  unfold bandScale
  omega

lemma max_before (j : ℕ) :
    (2:ℝ)^(20*bandScale j) ≤ 2^21 * 3^j := by
  have f : 2^(20*bandScale j) ≤ 2^21*3^j := by
    have d := Nat.mul_le_mul_right (2^20) (band_from j)
    rw [← pow_add,show 20*(bandScale j-1)+20=20*bandScale j by unfold bandScale;omega] at d
    unfold bandFloor at d
    rw [pow_succ'] at d
    omega
  exact_mod_cast f

noncomputable def tollLimit (C : ℝ) (m : ℕ) :=
  (1700*2^21:ℝ)*(524272/524288:ℝ)^m + 39*C/(m:ℝ)^6

theorem out_estimate (c : DepthBound C) (l : 0 < j) (a : S ⊆ bandRecords j) :
    lowerOut (bandFloor j) (Routes (bandFloor j) S) ≤ tollLimit C (bandScale j) := by
  rw [out_equal]
  refine (window_weight c (by unfold bandScale;omega) (scale_before l)
    (S:=bandOut j S) (fun x f => ⟨(out_position f).2.1,(out_position f).2.2.trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))⟩)).trans (add_le_add_left ?_ _)
  have d : ((bandOut j S).card:ℝ) ≤ 1700*524272^(bandScale j) := by
    exact_mod_cast (out_labels j S).trans ((card_le_card a).trans (record_size j))
  refine (div_le_iff₀ (by positivity)).mpr ?_
  refine (mul_le_mul_of_nonneg_left d (by positivity)).trans ?_
  let m := bandScale j
  calc
    _ = 1700*(524272/524288:ℝ)^m * 2^(20*m) := by
        rw [pow_mul,← mul_assoc,mul_assoc (1700:ℝ),← mul_pow]
        norm_num [m]
        rw [show (1048544:ℝ)=2*524272 by norm_num,mul_pow]
        ring
    _ ≤ 1700*(524272/524288:ℝ)^m * (2^21*3^j) :=
        mul_le_mul_of_nonneg_left (max_before j) (by positivity)
    _ = _ := by unfold m; ring

lemma toll_top (C : ℝ) : Tendsto (tollLimit C) atTop (𝓝 0) := by
  have g : Tendsto (fun m : ℕ => 39*C/(m:ℝ)^6) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 6 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  unfold tollLimit
  simpa only [mul_zero,add_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 524272/524288) (by norm_num)).const_mul (1700*2^21:ℝ)).add g

end CollatzConjecture.Ceiling.InwardBalance

namespace CollatzConjecture.Ceiling.InwardBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting HighComponentPower TritBandScreen
open SquareRootClock (DepthBound window_weight)
open CertifiedTargetMargin (Miss same_density at_eight reduced)
open CommonOrbitPower hiding flag_yes flag_no flag_bounds excess_mono_list event_nonneg
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

variable {S A : Finset ℕ} {P Q : ℕ → Prop} {C : ℝ}

/-!
## A positive, finite table for both obstruction densities

Mark a whole first-exit component if and only if a single clean
suffix witnesses its exit. Every member contributes on the inward
window, even if its own first exit comes sooner.
-/

lemma bill_converges {p : ℕ → ℕ → Prop} (v : ∀ x, ∀ᶠ j in atTop, p j x ↔ P x) :
    Tendsto (fun j => columnBill (bandFloor j) (p j))
      atTop (𝓝 (∑' x, flag (P x) * supply x)) := by
  have t (j) : columnBill (bandFloor j) (p j) =
      ∑' x, if x ≤ bandFloor j then flag (p j x)*supply x else 0 := by
    rw [tsum_eq_sum (s:=range (bandFloor j+1))
      (fun x e => ite_eq_right (fun g => e (mem_range.mpr (Nat.lt_succ_of_le g))))]
    exact sum_congr rfl fun _ m => (ite_eq_left (Nat.le_of_lt_succ (mem_range.mp m))).symm
  simp_rw [t]
  apply tendsto_tsum_of_dominated_convergence supply_summable.norm
  · intro x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [v x,band_floor_top.eventually (eventually_ge_atTop x)] with j f a
    rw [ite_eq_left a,f]
  refine Eventually.of_forall fun j x => ?_
  split
  · rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (flag_bounds _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (flag_bounds _).2
  rw [norm_zero]
  exact norm_nonneg _

lemma selected_fades {A : ℕ → Finset ℕ} (a : ∀ j, A j ⊆ bandRecords j) :
    Tendsto (fun j => lowerOut (bandFloor j) (Routes (bandFloor j) (A j)))
      atTop (𝓝 0) := by
  obtain ⟨ledgerC,ledger_oscillation⟩ : ∃ C, DepthBound C := h_osc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((toll_top ledgerC).comp band_scale_grows)
    (Eventually.of_forall fun _ => lowerOut_nonneg ..) ?_
  filter_upwards [eventually_gt_atTop 0] with j h
  exact out_estimate ledger_oscillation h (a j)

noncomputable def openInlet (j : ℕ) := bandInward j (openGroup j)
noncomputable def otherInlet (j : ℕ) := bandInward j (closedOther (bandFloor j))

theorem open_density : Tendsto openInlet atTop (𝓝 (scale*escapeRate)) := by
  have f := (bill_converges open_eventually).add
    (selected_fades (A:=bandRecords) (fun _ => Subset.rfl))
  rw [add_zero] at f
  rw [← free_total]
  refine f.congr fun j => ?_
  exact (bandInward_balance (P:=openGroup j) (fun _ => route_step _)).symm

theorem closed_density : Tendsto otherInlet atTop (𝓝 (scale*otherRate)) := by
  have f := bill_converges closed_eventually
  rw [invariant_formula other_stays other_fraction] at f
  refine f.congr fun j => ?_
  rw [otherInlet,bandInward_balance (fun _ => closed_step),closed_out,add_zero]

end CollatzConjecture.Ceiling.InwardBalance

namespace CollatzConjecture.Ceiling.InwardBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting HighComponentPower TritBandScreen
open SquareRootClock (DepthBound window_weight)
open CertifiedTargetMargin (Miss same_density at_eight reduced)
open CommonOrbitPower hiding flag_yes flag_no flag_bounds excess_mono_list event_nonneg
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

variable {S A : Finset ℕ} {P Q : ℕ → Prop} {C : ℝ}

/-!
## A pair has the same retained exit eventually exactly when
the ordinary paths share an infinite tail.
-/

def togetherOut (j x y : ℕ) :=
  ∃ z ∈ bandRecords j, CrossAt (bandFloor j) z x ∧ CrossAt (bandFloor j) z y

lemma cross_prefix (x i : ℕ) :
    ∀ᶠ j in atTop, ∀ z, CrossAt (bandFloor j) z (T^[i] x) ↔ CrossAt (bandFloor j) z x := by
  induction i with
  | zero => exact Eventually.of_forall fun _ _ => Iff.rfl
  | succ i ih =>
    filter_upwards [ih,band_floor_top.eventually (eventually_ge_atTop (T^[i] x))] with j f a
    intro z
    rw [Function.iterate_succ_apply',cross_step a,f]

lemma togetherOut.meet (p : togetherOut j x y) : (Common x y).Nonempty := by
  obtain ⟨z,_,⟨_,i,h,_⟩,_,k,r,_⟩ := p
  refine ⟨z,?_,?_⟩
  · exact h ▸ clock_reach shortcut_clock x i
  exact r ▸ clock_reach shortcut_clock y k

theorem exit_pair_stable (x y : ℕ) :
    ∀ᶠ j in atTop, togetherOut j x y ↔ (Common x y).Infinite := by
  by_cases a : (Common x y).Infinite
  · obtain ⟨i,k,e⟩ := shortcut_clock.meets a
    filter_upwards [record_first (both_escape a).1,cross_prefix x i,cross_prefix y k] with j f b c
    obtain ⟨z,d,p⟩ := f
    have u := (b z).mpr p
    rw [e] at u
    exact ⟨fun _ => a,fun _ => ⟨z,d,p,(c z).mp u⟩⟩
  filter_upwards [open_eventually x] with j b
  refine ⟨fun p => ?_,fun v => (a v).elim⟩
  have g := common_nonempty.mp p.meet
  obtain ⟨z,m,r,_⟩ := p
  exact common_infinite.mpr ⟨g,b.mp ⟨z,m,r⟩⟩

lemma exit_sum (j x y : ℕ) :
    ∑ z ∈ bandRecords j,
      flag (CrossAt (bandFloor j) z x)*flag (CrossAt (bandFloor j) z y) =
      flag (togetherOut j x y) := by
  by_cases p : togetherOut j x y
  · rw [flag_yes p]
    obtain ⟨z,m,b,c⟩ := p
    rw [sum_eq_single_of_mem z m,flag_yes b,flag_yes c,one_mul]
    exact fun _ _ r => by rw [flag_no (fun a => r (CrossAt.unique a b)),zero_mul]
  rw [flag_no p]
  refine sum_eq_zero fun z m => ?_
  by_cases h : CrossAt (bandFloor j) z x
  · rw [flag_no (fun a => p ⟨z,m,h,a⟩),mul_zero]
  rw [flag_no h,zero_mul]

end CollatzConjecture.Ceiling.InwardBalance

namespace CollatzConjecture.Ceiling.InwardBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting HighComponentPower TritBandScreen
open SquareRootClock (DepthBound window_weight)
open CertifiedTargetMargin (Miss same_density at_eight reduced)
open CommonOrbitPower hiding flag_yes flag_no flag_bounds excess_mono_list event_nonneg
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

variable {S A : Finset ℕ} {P Q : ℕ → Prop} {C : ℝ}

/-!
## A Gram sum on the short list of first exits

First prove the limit for the signed columns. The passage to
positive columns uses one uniform bound for all outward edges.
-/

noncomputable def netColumn (j y : ℕ) :=
  columnBill (bandFloor j) (CrossAt (bandFloor j) y)

noncomputable def netColumns (j : ℕ) :=
  ∑ y ∈ bandRecords j, netColumn j y ^ 2

def inletBox (j : ℕ) := range (bandFloor j+1)

noncomputable def inletTerm (j : ℕ) (p : ℕ × ℕ) :=
  if p ∈ inletBox j ×ˢ inletBox j then flag (togetherOut j p.1 p.2) * squareSupply p else 0

lemma column_square (j z : ℕ) :
    netColumn j z ^ 2 = ∑ p ∈ inletBox j ×ˢ inletBox j,
      (flag (CrossAt (bandFloor j) z p.1)*flag (CrossAt (bandFloor j) z p.2))*squareSupply p := by
  rw [netColumn,columnBill,pow_two,sum_mul_sum,sum_product,inletBox]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp only [squareSupply]; ring

theorem inlet_gram (j : ℕ) : netColumns j = ∑' p, inletTerm j p := by
  unfold inletTerm netColumns
  rw [tsum_eq_sum (s:=inletBox j ×ˢ inletBox j) (fun p m => ite_eq_right m)]
  simp_rw [column_square]
  rw [sum_comm]
  exact sum_congr rfl fun _ m => by rw [← sum_mul,exit_sum,ite_eq_left m]

theorem net_column_limit {μ : (Set ℕ → Prop) → ℝ} (g : CommonLaw μ) :
    Tendsto netColumns atTop (𝓝 (scale^2 * μ Set.Infinite)) := by
  rw [← pair_flux g infinite_class,funext inlet_gram]
  unfold pairBill
  apply tendsto_tsum_of_dominated_convergence square_supply_sum.norm
  · intro p
    have d (x : ℕ) : ∀ᶠ j in atTop, x ∈ inletBox j :=
      (band_floor_top.eventually (eventually_ge_atTop x)).mono
        fun j t => mem_range.mpr (Nat.lt_succ_of_le t)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [exit_pair_stable p.1 p.2,d p.1,d p.2] with j v a b
    rw [inletTerm,ite_eq_left (mem_product.mpr ⟨a,b⟩),v]
  refine Eventually.of_forall fun j p => ?_
  rw [inletTerm]
  split
  · rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (flag_bounds _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (flag_bounds _).2
  rw [norm_zero]
  exact norm_nonneg _

end CollatzConjecture.Ceiling.InwardBalance

namespace CollatzConjecture.Ceiling.InwardBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting HighComponentPower TritBandScreen
open SquareRootClock (DepthBound window_weight)
open CertifiedTargetMargin (Miss same_density at_eight reduced)
open CommonOrbitPower hiding flag_yes flag_no flag_bounds excess_mono_list event_nonneg
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

variable {S A : Finset ℕ} {P Q : ℕ → Prop} {C : ℝ}

/-!
## Each outward payment appears exactly once over the whole list
-/

noncomputable def positiveColumn (j y : ℕ) :=
  bandInward j (CrossAt (bandFloor j) y)

noncomputable def edgeColumn (j y : ℕ) :=
  lowerOut (bandFloor j) (CrossAt (bandFloor j) y)

noncomputable def edgeTotal (j : ℕ) :=
  lowerOut (bandFloor j) (openGroup j)

noncomputable def positiveSquare (j : ℕ) :=
  ∑ y ∈ bandRecords j, positiveColumn j y ^ 2

lemma route_sum (R : ℕ) (S : Finset ℕ) (x : ℕ) :
    flag (Routes R S x) = ∑ y ∈ S, flag (CrossAt R y x) := by
  by_cases a : Routes R S x
  · rw [flag_yes a]
    obtain ⟨y,m,b⟩ := a
    rw [sum_eq_single_of_mem y m,flag_yes b]
    exact fun _ _ f => flag_no fun c => f (c.unique b)
  rw [flag_no a]
  exact (sum_eq_zero fun _ m => flag_no fun p => a ⟨_,m,p⟩).symm

lemma edge_total (j : ℕ) : ∑ y ∈ bandRecords j, edgeColumn j y = edgeTotal j := by
  unfold edgeTotal openGroup edgeColumn lowerOut
  simp_rw [← sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by rw [route_sum,sum_mul]

lemma positive_total (j : ℕ) :
    ∑ y ∈ bandRecords j, positiveColumn j y = openInlet j := by
  unfold positiveColumn openInlet bandInward openGroup
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by rw [route_sum,sum_mul]

theorem column_balance (j y : ℕ) :
    positiveColumn j y = netColumn j y + edgeColumn j y :=
  bandInward_balance fun _ => cross_step

lemma positive_bound (m : y ∈ bandRecords j) :
    0 ≤ positiveColumn j y ∧ positiveColumn j y ≤ openInlet j := by
  rw [← positive_total]
  exact ⟨bandInward_positive ..,single_le_sum (f:=positiveColumn j)
    (fun _ _ => bandInward_positive ..) m⟩

lemma edge_bound (m : y ∈ bandRecords j) :
    0 ≤ edgeColumn j y ∧ edgeColumn j y ≤ edgeTotal j := by
  rw [← edge_total]
  exact ⟨lowerOut_nonneg ..,single_le_sum (f:=edgeColumn j)
    (fun _ _ => lowerOut_nonneg ..) m⟩

lemma squared_change (m : y ∈ bandRecords j) :
    |positiveColumn j y ^ 2 - netColumn j y ^ 2| ≤
      (2*openInlet j + edgeTotal j)*edgeColumn j y := by
  obtain ⟨l,u⟩ := positive_bound m
  obtain ⟨v,f⟩ := edge_bound m
  have g : netColumn j y = positiveColumn j y - edgeColumn j y :=
    eq_sub_of_add_eq (column_balance j y).symm
  rw [g,show positiveColumn j y ^ 2 - (positiveColumn j y - edgeColumn j y) ^ 2 =
    (2*positiveColumn j y-edgeColumn j y)*edgeColumn j y by ring,abs_mul,abs_of_nonneg v]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) v

lemma squared_error (j : ℕ) :
    |positiveSquare j - netColumns j| ≤ (2*openInlet j + edgeTotal j)*edgeTotal j := by
  rw [positiveSquare,netColumns,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun _ m => squared_change m)).trans_eq
    (by rw [← mul_sum,edge_total]))

end CollatzConjecture.Ceiling.InwardBalance

namespace CollatzConjecture.Ceiling.InwardBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting HighComponentPower TritBandScreen
open SquareRootClock (DepthBound window_weight)
open CertifiedTargetMargin (Miss same_density at_eight reduced)
open CommonOrbitPower hiding flag_yes flag_no flag_bounds excess_mono_list event_nonneg
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

variable {S A : Finset ℕ} {P Q : ℕ → Prop} {C : ℝ}


lemma edge_zero : Tendsto edgeTotal atTop (𝓝 0) := selected_fades (fun _ => Subset.rfl)

theorem positive_square_limit {μ : (Set ℕ → Prop) → ℝ} (g : CommonLaw μ) :
    Tendsto positiveSquare atTop (𝓝 (scale^2 * μ Set.Infinite)) := by
  have t := ((open_density.const_mul 2).add edge_zero).mul edge_zero
  rw [mul_zero] at t
  have f : Tendsto (fun j => positiveSquare j - netColumns j) atTop (𝓝 0) :=
    squeeze_zero_norm (fun j => by rw [Real.norm_eq_abs]; exact squared_error j) t
  simpa only [sub_add_cancel,zero_add] using f.add (net_column_limit g)

theorem positive_square_test :
    Tendsto positiveSquare atTop (𝓝 0) ↔ NoDivergentOrbit := by
  obtain ⟨μ,g⟩ := common_law
  have t := positive_square_limit g
  rw [← g.infinite_zero]
  constructor
  · intro l
    exact (mul_eq_zero.mp (tendsto_nhds_unique t l)).resolve_left (pow_ne_zero 2 scale_pos.ne')
  intro u
  rwa [u,mul_zero] at t

/-- It suffices to control the largest incoming column along
a cofinal subsequence. This criterion does not require the
exclusion of additional cycles. -/
def NoLargeColumn := ∀ ε : ℝ, 0 < ε → ∃ᶠ j in atTop,
  ∀ y ∈ bandRecords j, positiveColumn j y ≤ ε

theorem single_column_test : NoLargeColumn ↔ NoDivergentOrbit := by
  constructor
  · intro test
    obtain ⟨μ,g⟩ := common_law
    rw [← g.infinite_zero]
    have w := positive_square_limit g
    have d : 0 ≤ scale^2 * μ Set.Infinite :=
      ge_of_tendsto' w fun _ => sum_nonneg fun _ _ => sq_nonneg _
    by_contra v
    have u := lt_of_le_of_ne d (Ne.symm (mul_ne_zero (pow_ne_zero 2 scale_pos.ne') v))
    let A := scale * escapeRate + 1
    have h : 0 < A := add_pos_of_nonneg_of_pos (mul_nonneg scale_pos.le escapeRate_nonneg) zero_lt_one
    have e := test (scale^2 * μ Set.Infinite / 2 / A) (div_pos (half_pos u) h)
    obtain ⟨j,b,l,r⟩ := (e.and_eventually ((w.eventually (lt_mem_nhds (half_lt_self u))).and
      (open_density.eventually (gt_mem_nhds (by unfold A;linarith : scale * escapeRate < A))))).exists
    have a : positiveSquare j ≤ scale^2 * μ Set.Infinite / 2 / A * openInlet j := by
      rw [positiveSquare,← positive_total,mul_sum]
      refine sum_le_sum fun y m => ?_
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (b y m) (positive_bound m).1
    exact l.not_ge ((a.trans (mul_le_mul_of_nonneg_left r.le
      (div_pos (half_pos u) h).le)).trans_eq (div_mul_cancel₀ _ h.ne'))
  intro q ε e
  have h := positive_square_test.mpr q
  exact Eventually.frequently ((h.eventually (gt_mem_nhds (sq_pos_of_pos e))).mono fun j l y m =>
    le_of_not_gt fun v => l.not_ge
      ((pow_le_pow_left₀ e.le v.le 2).trans (single_le_sum
        (f:=fun a => positiveColumn j a ^ 2) (fun _ _ => sq_nonneg _) m)))

end CollatzConjecture.Ceiling.InwardBalance

namespace CollatzConjecture.Ceiling.InwardBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting HighComponentPower TritBandScreen
open SquareRootClock (DepthBound window_weight)
open CertifiedTargetMargin (Miss same_density at_eight reduced)
open CommonOrbitPower hiding flag_yes flag_no flag_bounds excess_mono_list event_nonneg
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

def Exhausts (S : ℕ → Finset ℕ) := ∀ x, ∀ᶠ n in atTop, x ∈ S n

end CollatzConjecture.Ceiling.InwardBalance

namespace CollatzConjecture.Ceiling.InwardBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting HighComponentPower TritBandScreen
open SquareRootClock (DepthBound window_weight)
open CertifiedTargetMargin (Miss same_density at_eight reduced)
open CommonOrbitPower hiding flag_yes flag_no flag_bounds excess_mono_list event_nonneg
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

noncomputable def traceColumn (U : ℕ → ℕ) (t : ℕ) (S : Finset ℕ) (z : ℕ) :=
  ∑ x ∈ S, flag (z ∈ shortList U t x) * supply x

end CollatzConjecture.Ceiling.InwardBalance

namespace CollatzConjecture.Ceiling.InwardBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting HighComponentPower TritBandScreen
open SquareRootClock (DepthBound window_weight)
open CertifiedTargetMargin (Miss same_density at_eight reduced)
open CommonOrbitPower hiding flag_yes flag_no flag_bounds excess_mono_list event_nonneg
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A finite observation of every off-cycle entrance

The ordinary predecessor of a first cyclic vertex is called a
Door in the community proof. We separate vertex 8 and recognize
the others by one repeat at the successor and a nonrepeat at
the source, at the same positive lag.
-/

def KnownDoor (t a : ℕ) :=
  ∃ k < t, collatzStep^[k+1] (collatzStep a) = collatzStep a ∧ collatzStep^[k+1] a ≠ a

noncomputable def shown (t : ℕ) :=
  (range t).filter fun a => a ≠ 8 ∧ KnownDoor t a

theorem known_door (q : KnownDoor t a) : Door a := by
  obtain ⟨k,_,v,w⟩ := q
  refine ⟨fun p => w ?_,k+1,by omega,v⟩
  apply Cyclic.injective (p.forward (show reachesTarget (collatzStep^[k+1] a) a
    from ⟨k+1,rfl⟩)) p
  rw [← Function.iterate_succ_apply' collatzStep,Function.iterate_succ_apply,v]

theorem shown_spec (q : a ∈ shown t) : Door a ∧ a ≠ 8 :=
  ⟨known_door (mem_filter.mp q).2.2,(mem_filter.mp q).2.1⟩

theorem eventually_shown (q : Door a) (l : a ≠ 8) :
    ∀ᶠ t in atTop, a ∈ shown t := by
  obtain ⟨u,_|i,v,g⟩ := q
  · omega
  filter_upwards [eventually_gt_atTop (max i a)] with t h
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),l,i,by omega,g,fun e => u ⟨i+1,by omega,e⟩⟩

lemma door_unique (p : Door a) (q : Door z)
    (u : reachesTarget a x) (v : reachesTarget z x) : a = z := by
  by_contra e
  exact p.1 (p.common q e u v a ⟨u,u⟩)

lemma main_door : Door 8 :=
  Cyclic.door (u:=1) ⟨3,by decide,by decide⟩ (by decide)

lemma nonfork_off (p : NoFork (Common x y)) (q : Door a) (u : a ∈ Common x y) : False := by
  obtain ⟨_|i,v,g⟩ := q.2
  · omega
  have t := common_forward (common_step u)
    (show reachesTarget (collatzStep^[i] (collatzStep a)) (collatzStep a) from ⟨i,rfl⟩)
  have f : collatzStep^[i+1] a = a := by
    rw [Function.iterate_succ_apply]
    apply p t u
    rwa [← Function.iterate_succ_apply' collatzStep]
  exact q.1 ⟨i+1,v,f⟩

lemma common_door (p : ¬ NoFork (Common x y)) :
    ∃ a ∈ Common x y, Door a := by
  unfold NoFork Set.InjOn at p
  push Not at p
  obtain ⟨u,r,v,s,f,d⟩ := p
  have c := common_fork_period r s d rfl f.symm
  by_cases q : Cyclic u
  · exact ⟨v,s,fun t => d (q.injective t f),by rw [← f];exact c⟩
  exact ⟨u,r,q,c⟩

lemma other_door : OtherFork (Common x y) ↔ ∃ a ∈ Common x y, Door a ∧ a ≠ 8 := by
  constructor
  · intro p
    obtain ⟨a,r,q⟩ := common_door p.1
    exact ⟨a,r,q,fun h => p.2 (h ▸ r)⟩
  rintro ⟨a,r,q,h⟩
  exact ⟨fun p => nonfork_off p q r,fun v => h (door_unique q main_door r.1 v.1)⟩

end CollatzConjecture.Ceiling.InwardBalance

namespace CollatzConjecture.Ceiling.InwardBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting HighComponentPower TritBandScreen
open SquareRootClock (DepthBound window_weight)
open CertifiedTargetMargin (Miss same_density at_eight reduced)
open CommonOrbitPower hiding flag_yes flag_no flag_bounds excess_mono_list event_nonneg
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## Recover an ordinary visit density without testing the infinite future

H is a shortcut weight. To use it at the ordinary arrow out of
a, add the weight of an odd predecessor whose shortcut skips a.
-/

def Passes (x a : ℕ) := x = a ∨ Odd x ∧ collatzStep x = a

noncomputable def ordinaryH (a : ℕ) :=
  ∑ x ∈ range (2*(a+1)), flag (Passes x a) * TaoDensity.H x

lemma ordinary_nonneg (a : ℕ) : 0 ≤ ordinaryH a :=
  sum_nonneg fun _ _ => mul_nonneg (flag_bounds _).1 (H_nonneg _)

lemma nonreturn (p : ¬Cyclic a) (l : 0 < i) (q : collatzStep^[i] a = y) :
    ¬reachesTarget a y := by
  rintro ⟨j,r⟩
  exact p ⟨j+i,by omega,by rw [Function.iterate_add_apply,q,r]⟩

lemma passes_here (q : Passes x a) : reachesTarget a x :=
  q.elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h.2⟩)

lemma passes_next (q : Passes x a) (p : ¬Cyclic a) : ¬reachesTarget a (T x) := by
  rcases q with rfl|⟨o,e⟩
  · obtain ⟨i,u,v⟩ := shortcut_clock.moves _
    exact nonreturn p u v
  have t : collatzStep x = 2*T x := by
    rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr o),T_odd o]
  exact nonreturn (i:=1) p (by decide)
    (by rw [← e,t,Function.iterate_one];simp [collatzStep])

lemma ordinary_skippable (r : reachesTarget a x) (q : ¬ Passes x a) :
    reachesTarget a (T x) := by
  obtain ⟨_|i,u⟩ := r
  · exact (q (Or.inl u)).elim
  rw [Function.iterate_succ_apply] at u
  rcases Nat.even_or_odd x with ⟨k,rfl⟩|o
  · rw [← two_mul,T_even]
    exact ⟨i,by simpa [← two_mul,collatzStep] using u⟩
  have t : collatzStep x = 2*T x := by
    rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr o),T_odd o]
  cases i with
  | zero => exact (q (Or.inr ⟨o,u⟩)).elim
  | succ i =>
    rw [Function.iterate_succ_apply,t,show collatzStep (2*T x) = T x by simp [collatzStep]] at u
    exact ⟨i,u⟩

lemma visit_toll (p : ¬Cyclic a) (x : ℕ) :
    fluxToll (reachesTarget a) x = -(flag (Passes x a)*TaoDensity.H x) := by
  unfold fluxToll
  by_cases q : Passes x a
  · rw [flag_yes q,flag_yes (passes_here q),flag_no (passes_next q p)]
    ring
  have t : reachesTarget a (T x) ↔ reachesTarget a x :=
    ⟨fun h => follows (T_collatz x) h,fun h => ordinary_skippable h q⟩
  rw [flag_no q,t,sub_self,zero_mul,neg_zero]

theorem ordinary_charge {b : ℕ → ℝ} (g : DensityList b) (p : ¬Cyclic a) :
    ordinaryH a + signedBill (reachesTarget a) = scale*b a := by
  have r : ∀ x > a, reachesTarget a (T x) ↔ reachesTarget a x := by
    intro x h
    have q : ¬Passes x a := by
      rintro (e|⟨o,e⟩)
      · omega
      rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr o)] at e
      omega
    exact ⟨fun t => follows (T_collatz x) t,fun t => ordinary_skippable t q⟩
  have t := eventual_flux r (g a)
  simp_rw [visit_toll p] at t
  rwa [sum_neg_distrib,sub_neg_eq_add,add_comm,← ordinaryH] at t

end CollatzConjecture.Ceiling.InwardBalance

namespace CollatzConjecture.Ceiling.InwardBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting HighComponentPower TritBandScreen
open SquareRootClock (DepthBound window_weight)
open CertifiedTargetMargin (Miss same_density at_eight reduced)
open CommonOrbitPower hiding flag_yes flag_no flag_bounds excess_mono_list event_nonneg
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A summable majorant independent of the number of cycles

Each start can supply at most one ordinary off-cycle entrance.
This also controls the moving finite sum with cutoffs on time,
targets and initial supplies all growing independently.
-/

noncomputable def doorBudget (a : ℕ) :=
  ∑' x : ℕ, flag (Door a ∧ reachesTarget a x) * |supply x|

noncomputable def volume := ∑' x, |supply x|

lemma volume_nonneg : 0 ≤ volume := tsum_nonneg fun _ => abs_nonneg _

lemma door_budget_nonneg (a : ℕ) : 0 ≤ doorBudget a :=
  tsum_nonneg fun _ => mul_nonneg (flag_bounds _).1 (abs_nonneg _)

lemma door_budget_bound (a : ℕ) : doorBudget a ≤ volume :=
  Summable.tsum_le_tsum (fun _ => mul_le_of_le_one_left (abs_nonneg _)
    (flag_bounds _).2) (masked_sum supply_summable.abs _) supply_summable.abs

lemma charges_once (x : ℕ) (S : Finset ℕ) :
    (∑ a ∈ S, flag (Door a ∧ reachesTarget a x) * |supply x|) ≤ |supply x| := by
  by_cases q : ∃ a ∈ S, Door a ∧ reachesTarget a x
  · obtain ⟨a,m,u,v⟩ := q
    rw [sum_eq_single_of_mem a m,flag_yes (And.intro u v),one_mul]
    intro b _ h
    rw [flag_no (fun p => h (door_unique p.1 u p.2 v) : ¬(Door b ∧ reachesTarget b x)),zero_mul]
  rw [sum_eq_zero fun a m => by rw [flag_no (fun p => q ⟨a,m,p⟩ :
    ¬(Door a ∧ reachesTarget a x)),zero_mul]]
  exact abs_nonneg _

theorem door_budget_summable : Summable doorBudget := by
  apply summable_of_sum_range_le (c:=volume) door_budget_nonneg
  intro t
  let f := fun a x => flag (Door a ∧ reachesTarget a x)*|supply x|
  have h : ∀ a ∈ range t, Summable (f a) :=
    fun a _ => masked_sum supply_summable.abs (fun x => Door a ∧ reachesTarget a x)
  rw [show (∑ a ∈ range t, doorBudget a) = ∑' x, ∑ a ∈ range t, f a x from
    (Summable.tsum_finsetSum h).symm]
  exact Summable.tsum_le_tsum (fun x => charges_once x (range t))
    (summable_sum h) supply_summable.abs

noncomputable def receipt (S : Finset ℕ) (t a : ℕ) :=
  ordinaryH a + traceColumn collatzStep t S a

lemma column_series (S : Finset ℕ) (t a : ℕ) :
    traceColumn collatzStep t S a =
    ∑' x : ℕ, flag (x ∈ S ∧ a ∈ shortList collatzStep t x)*supply x := by
  rw [tsum_eq_sum (s:=S) (fun x m => by rw [flag_no
    (fun p => m p.1 : ¬(x ∈ S ∧ a ∈ shortList collatzStep t x)),zero_mul])]
  exact sum_congr rfl fun x m => by rw [and_iff_right m]

end CollatzConjecture.Ceiling.InwardBalance

namespace CollatzConjecture.Ceiling.InwardBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting HighComponentPower TritBandScreen
open SquareRootClock (DepthBound window_weight)
open CertifiedTargetMargin (Miss same_density at_eight reduced)
open CommonOrbitPower hiding flag_yes flag_no flag_bounds excess_mono_list event_nonneg
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : ℕ → Finset ℕ} {τ : ℕ → ℕ} {b : ℕ → ℝ}

lemma seen_reaches (q : a ∈ shortList collatzStep t x) : reachesTarget a x :=
  let ⟨i,_,u⟩ := trace_mem.mp q
  ⟨i,u⟩

lemma trace_seen (r : Exhausts S) (l : Tendsto τ atTop atTop) (x a : ℕ) :
    ∀ᶠ n in atTop, (x ∈ S n ∧ a ∈ shortList collatzStep (τ n) x) ↔ reachesTarget a x := by
  by_cases q : reachesTarget a x
  · obtain ⟨i,h⟩ := q
    filter_upwards [r x,l.eventually (eventually_gt_atTop i)] with n z k
    exact ⟨fun _ => ⟨i,h⟩,fun _ => ⟨z,trace_mem.mpr ⟨i,k,h⟩⟩⟩
  exact Eventually.of_forall fun _ =>
    ⟨fun p => seen_reaches p.2,fun p => (q p).elim⟩

theorem receipt_limit (p : DensityList b) (v : ¬Cyclic a)
    (r : Exhausts S) (l : Tendsto τ atTop atTop) :
    Tendsto (fun n => receipt (S n) (τ n) a) atTop (𝓝 (scale*b a)) := by
  rw [← ordinary_charge p v]
  unfold receipt
  apply Tendsto.const_add
  simp_rw [column_series]
  unfold signedBill
  apply tendsto_tsum_of_dominated_convergence supply_summable.norm
  · intro x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [trace_seen r l x a] with n q
    rw [q]
  refine Eventually.of_forall fun _ _ => ?_
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (flag_bounds _).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (flag_bounds _).2

lemma receipt_error (p : DensityList b) (v : Door a) (A : Finset ℕ) (t : ℕ) :
    |receipt A t a - scale*b a| ≤ doorBudget a := by
  let P := fun x => x ∈ A ∧ a ∈ shortList collatzStep t x
  let Q := reachesTarget a
  let f := fun x => flag (P x)*supply x - flag (Q x)*supply x
  have g : Summable f := (masked_sum supply_summable P).sub (masked_sum supply_summable Q)
  have e : receipt A t a - scale*b a = ∑' x, f x := by
    rw [receipt,← ordinary_charge p v.1,add_sub_add_left_eq_sub,column_series,signedBill]
    exact ((masked_sum supply_summable P).tsum_sub (masked_sum supply_summable Q)).symm
  rw [e,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm g.norm).trans ?_
  refine Summable.tsum_le_tsum (fun x => ?_) g.norm
    (masked_sum supply_summable.abs (fun x => Door a ∧ reachesTarget a x))
  rw [and_iff_right v]
  by_cases q : P x
  · have m : Q x := seen_reaches q.2
    rw [show f x = 0 by unfold f;rw [flag_yes q,flag_yes m,sub_self],norm_zero]
    exact mul_nonneg (flag_bounds _).1 (abs_nonneg _)
  unfold f
  rw [flag_no q,zero_mul,zero_sub,norm_neg,norm_mul,Real.norm_eq_abs,abs_of_nonneg
    (flag_bounds _).1,Real.norm_eq_abs]

lemma receipt_squares_error (p : DensityList b) (v : Door a) (A : Finset ℕ) (t : ℕ) :
    |receipt A t a ^ 2 - (scale*b a)^2| ≤ doorBudget a * (volume+2*scale) := by
  have u := receipt_error p v A t
  have s : 0 ≤ scale*b a := mul_nonneg scale_pos.le (visit_nonneg p a)
  have d : scale*b a ≤ scale := mul_le_of_le_one_right scale_pos.le (density_ceiling p a)
  have g := abs_le.mp (u.trans (door_budget_bound _))
  rw [sq_sub_sq,abs_mul,mul_comm]
  exact mul_le_mul u (abs_le.mpr ⟨by linarith,by linarith⟩)
    (abs_nonneg _) (door_budget_nonneg _)

end CollatzConjecture.Ceiling.InwardBalance

namespace CollatzConjecture.Ceiling.InwardBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting HighComponentPower TritBandScreen
open SquareRootClock (DepthBound window_weight)
open CertifiedTargetMargin (Miss same_density at_eight reduced)
open CommonOrbitPower hiding flag_yes flag_no flag_bounds excess_mono_list event_nonneg
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## Sum the exact off-cycle entrance probabilities

Each ordinary orbit can enter a cycle at most once.
Consequently the finite sums of squared visit densities
over the observed entrances increase to the common-event mass.
-/

def KnownFork (K : ℕ) (s : Set ℕ) := ∃ a ∈ shown K, a ∈ s

lemma known_implies_fork (q : KnownFork K (Common x y)) : OtherFork (Common x y) := by
  obtain ⟨a,p,u⟩ := q
  exact other_door.mpr ⟨a,u,shown_spec p⟩

lemma known_eventually (x y : ℕ) :
    ∀ᶠ K : ℕ in atTop, OtherFork (Common x y) ↔ KnownFork K (Common x y) := by
  by_cases q : OtherFork (Common x y)
  · obtain ⟨a,p,t,u⟩ := other_door.mp q
    filter_upwards [eventually_shown t u] with K h
    exact ⟨fun _ => ⟨a,h,p⟩,known_implies_fork⟩
  exact Eventually.of_forall fun _ => ⟨fun p => (q p).elim,known_implies_fork⟩

lemma known_sum (x y K : ℕ) :
    Frontier.flag (KnownFork K (Common x y)) =
    ∑ a ∈ shown K, Frontier.flag (a ∈ Common x y) := by
  by_cases q : KnownFork K (Common x y)
  · rw [CommonOrbitPower.flag_yes q]
    obtain ⟨a,p,t⟩ := q
    rw [sum_eq_single_of_mem a p,CommonOrbitPower.flag_yes t]
    exact fun z m e => CommonOrbitPower.flag_no (fun r => e (door_unique (shown_spec m).1
      (shown_spec p).1 r.1 t.1))
  rw [CommonOrbitPower.flag_no q]
  exact (sum_eq_zero fun a m => CommonOrbitPower.flag_no fun r => q ⟨a,m,r⟩).symm

variable {μ : (Set ℕ → Prop) → ℝ} {b : ℕ → ℝ}

lemma known_square_sample (N K : ℕ) :
    observation N (KnownFork K) = ∑ a ∈ shown K, densitiesAt N a ^ 2 := by
  simp_rw [← mean_visit]
  rw [← mean_sum,← mean_event]
  unfold mean
  exact congrArg (fun r : ℝ => r / (N:ℝ)^2) (sum_congr rfl fun p _ => known_sum p.1 p.2 K)

lemma known_square (p : DensityList b) (g : CommonLaw μ) (K : ℕ) :
    μ (KnownFork K) = ∑ a ∈ shown K, b a ^ 2 := by
  have t := tendsto_finsetSum (f:=fun a n => densitiesAt n a ^ 2)
    (a:=fun a => b a ^ 2) (shown K) (fun a _ => (p a).pow 2)
  exact tendsto_nhds_unique ((g.at_event _).congr (fun _ => known_square_sample _ K)) t

lemma known_limit (g : CommonLaw μ) :
    Tendsto (fun K => μ (KnownFork K)) atTop (𝓝 (μ OtherFork)) := by
  rw [Metric.tendsto_nhds]
  intro ε s
  obtain ⟨N,l⟩ := g (ε/3) (by positivity)
  have f : ∀ᶠ K : ℕ in atTop, ∀ a ∈ square N,
      OtherFork (Common a.1 a.2) ↔ KnownFork K (Common a.1 a.2) :=
    (eventually_all_finset _).mpr (fun a _ => known_eventually a.1 a.2)
  filter_upwards [f] with K r
  have d : observation N OtherFork = observation N (KnownFork K) := by
    rw [← mean_event,← mean_event]
    unfold mean
    exact congrArg (fun r : ℝ => r / (N:ℝ)^2) (sum_congr rfl fun a m => congrArg Frontier.flag (propext (r a m)))
  rw [Real.dist_eq]
  have u := l N le_rfl OtherFork
  rw [d] at u
  exact (abs_sub_le _ (observation N (KnownFork K)) _).trans_lt (by
    rw [abs_sub_comm (μ _)]
    linarith only [s,u,l N le_rfl (KnownFork K)])

theorem door_squares (p : DensityList b) (g : CommonLaw μ) :
    Tendsto (fun t => ∑ a ∈ shown t, b a ^ 2) atTop (𝓝 (μ OtherFork)) :=
  (known_limit g).congr (fun t => known_square p g t)

end CollatzConjecture.Ceiling.InwardBalance

namespace CollatzConjecture.Ceiling.InwardBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting HighComponentPower TritBandScreen
open SquareRootClock (DepthBound window_weight)
open CertifiedTargetMargin (Miss same_density at_eight reduced)
open CommonOrbitPower hiding flag_yes flag_no flag_bounds excess_mono_list event_nonneg
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## Sum the moving squares without any finite-cycle hypothesis
-/

noncomputable def doorEnergy (S : Finset ℕ) (t K : ℕ) :=
  ∑ a ∈ shown K, receipt S t a ^ 2

noncomputable def doorDifference (b : ℕ → ℝ) (S : Finset ℕ) (t K a : ℕ) :=
  if a ∈ shown K then receipt S t a ^ 2 - (scale*b a)^2 else 0

variable {S : ℕ → Finset ℕ} {τ k : ℕ → ℕ} {b : ℕ → ℝ}
    {μ : (Set ℕ → Prop) → ℝ}

lemma door_difference_series (b : ℕ → ℝ) (A : Finset ℕ) (t K : ℕ) :
    doorEnergy A t K - scale^2 * (∑ a ∈ shown K, b a ^ 2) =
      ∑' a, doorDifference b A t K a := by
  unfold doorDifference
  rw [tsum_eq_sum (s:=shown K) (fun _ m => ite_eq_right m),doorEnergy,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun a m => by rw [ite_eq_left m,mul_pow]

lemma door_difference_limit (p : DensityList b) (r : Exhausts S) (l : Tendsto τ atTop atTop)
    (u : Tendsto k atTop atTop) (a : ℕ) :
    Tendsto (fun n => doorDifference b (S n) (τ n) (k n) a) atTop (𝓝 0) := by
  by_cases q : Door a ∧ a ≠ 8
  · have t := ((receipt_limit p q.1.1 r l).pow 2).sub_const ((scale*b a)^2)
    rw [sub_self] at t
    refine t.congr' ?_
    filter_upwards [u.eventually (eventually_shown q.1 q.2)] with n h
    exact (ite_eq_left h).symm
  exact tendsto_const_nhds.congr fun n => (ite_eq_right (mt (shown_spec (t:=k n)) q)).symm

lemma door_difference_total (p : DensityList b) (r : Exhausts S) (l : Tendsto τ atTop atTop)
    (u : Tendsto k atTop atTop) :
    Tendsto (fun n => doorEnergy (S n) (τ n) (k n) - scale^2 *
      (∑ a ∈ shown (k n), b a ^ 2)) atTop (𝓝 0) := by
  simp_rw [door_difference_series]
  have z : (∑' _a : ℕ, (0:ℝ)) = 0 := by simp
  rw [← z]
  apply tendsto_tsum_of_dominated_convergence
    (door_budget_summable.mul_right (volume+2*scale)) (door_difference_limit p r l u)
  refine Eventually.of_forall fun n a => ?_
  rw [Real.norm_eq_abs,doorDifference]
  split
  · next h => exact receipt_squares_error p (shown_spec h).1 _ _
  rw [abs_zero]
  have v := volume_nonneg
  have t := scale_pos
  exact mul_nonneg (door_budget_nonneg _) (by positivity)

theorem door_energy_limit (g : CommonLaw μ) (r : Exhausts S) (l : Tendsto τ atTop atTop)
    (u : Tendsto k atTop atTop) :
    Tendsto (fun n => doorEnergy (S n) (τ n) (k n)) atTop (𝓝 (scale^2*μ OtherFork)) := by
  obtain ⟨b,p⟩ := density_list
  have t := (door_difference_total p r l u).add (((door_squares p g).comp u).const_mul (scale^2))
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using t

end CollatzConjecture.Ceiling.InwardBalance

namespace CollatzConjecture.Ceiling.InwardBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting HighComponentPower TritBandScreen
open SquareRootClock (DepthBound window_weight)
open CertifiedTargetMargin (Miss same_density at_eight reduced)
open CommonOrbitPower hiding flag_yes flag_no flag_bounds excess_mono_list event_nonneg
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

lemma forward_magnitude (x i : ℕ) : collatzStep^[i] x ≤ 4^i * x := by
  induction i with
  | zero => simp
  | succ i ih =>
    have g (y : ℕ) : collatzStep y ≤ 4*y := by
      unfold collatzStep
      split
      · omega
      rename_i e
      rw [Nat.even_iff] at e
      omega
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact (g _).trans (Nat.mul_le_mul_left 4 ih)

end CollatzConjecture.Ceiling.InwardBalance

namespace CollatzConjecture.Ceiling.InwardBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting HighComponentPower TritBandScreen
open SquareRootClock (DepthBound window_weight)
open CertifiedTargetMargin (Miss same_density at_eight reduced)
open CommonOrbitPower hiding flag_yes flag_no flag_bounds excess_mono_list event_nonneg
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

variable {S A : Finset ℕ} {P Q : ℕ → Prop} {C : ℝ}

/-!
## Inward weights on ordinary off-cycle entrances

Keep ordinary entrances below j/3 certified by a return of
the successor in at most j/3 ordinary steps. Every such cycle,
and all sources paying the crossing of its door, fit in the
shortcut box of radius floor(3^(j+1)/2).
-/

def Confined (R x : ℕ) := ∀ n : ℕ, T^[n] x ≤ R

def IntoDoor (R a x : ℕ) := Confined R x ∧ reachesTarget a x

lemma confine_step (v : x ≤ R) : Confined R (T x) ↔ Confined R x := by
  constructor
  · intro h n
    cases n with
    | zero => exact v
    | succ i => rw [Function.iterate_succ_apply];exact h i
  exact fun h i => by rw [← Function.iterate_succ_apply];exact h _

lemma inside_band (j : ℕ) : 3^j ≤ bandFloor j := by
  unfold bandFloor
  rw [pow_succ']
  omega

lemma compact_magnitude (u : a < j/3) (v : i ≤ j/3) :
    collatzStep^[i] a ≤ bandFloor j := by
  refine (forward_magnitude a i).trans (le_trans ?_ (inside_band j))
  calc
    _ ≤ 4^(j/3)*2^(j/3) := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) v)
        (u.le.trans (Nat.lt_two_pow_self (n:=j/3)).le)
    _ = 2^(3*(j/3)) := by rw [← mul_pow,pow_mul];rfl
    _ ≤ 3^j := (Nat.pow_le_pow_left (by decide) _).trans
      (Nat.pow_le_pow_right (by decide) (by omega))

lemma compact_door (u : a ∈ shown (j/3)) (n : ℕ) :
    collatzStep^[n] a ≤ bandFloor j := by
  obtain ⟨m,_,k,b,f,_⟩ := mem_filter.mp u
  have t := mem_range.mp m
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases v : n ≤ j/3
    · exact compact_magnitude t v
    let r := n-(k+1)-1
    have e : n = r+(k+1)+1 := by unfold r; omega
    rw [e,Function.iterate_succ_apply,Function.iterate_add_apply,f,
      ← Function.iterate_succ_apply]
    exact ih _ (by omega)

lemma Passes.below (q : Passes x a) : x ≤ a := by
  rcases q with rfl|⟨o,e⟩
  · exact le_rfl
  rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr o)] at e
  omega

lemma compact_pass (u : a ∈ shown (j/3)) (q : Passes x a) :
    Confined (bandFloor j) x := by
  intro n
  obtain ⟨i,_,e⟩ := clock_moves shortcut_clock x n
  rw [← e]
  have v := q.below
  rcases q with rfl|⟨_,h⟩
  · exact compact_door u i
  cases i with
  | zero => exact v.trans (compact_door u 0)
  | succ i =>
    rw [Function.iterate_succ_apply,h]
    exact compact_door u i

end CollatzConjecture.Ceiling.InwardBalance

namespace CollatzConjecture.Ceiling.InwardBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting HighComponentPower TritBandScreen
open SquareRootClock (DepthBound window_weight)
open CertifiedTargetMargin (Miss same_density at_eight reduced)
open CommonOrbitPower hiding flag_yes flag_no flag_bounds excess_mono_list event_nonneg
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

variable {S A : Finset ℕ} {P Q : ℕ → Prop} {C : ℝ}


lemma confined_finite : Confined R x ↔ ¬ Leaves (R+1) x := by
  refine ⟨fun p ⟨i,_,h⟩ => (p i).not_gt h,?_⟩
  intro u i
  exact le_of_not_gt fun h => u (exit_short ⟨i,h⟩)

lemma literal_height (x n : ℕ) :
    ∃ t : ℕ, collatzStep^[n] x = T^[t] x ∨ collatzStep^[n] x = 2*T^[t] x := by
  induction n with
  | zero => exact ⟨0,Or.inl rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨t,g|g⟩ := ih
    · refine ⟨t+1,?_⟩
      rw [g,Function.iterate_succ_apply']
      rcases Nat.even_or_odd (T^[t] x) with ⟨v,e⟩|o
      · rw [e,← two_mul,T_even]
        exact Or.inl (by simp [collatzStep])
      exact Or.inr (by rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr o),T_odd o])
    exact ⟨t,Or.inl (by rw [g];simp [collatzStep])⟩

lemma literal_cap (h : Confined R x) (n : ℕ) : collatzStep^[n] x ≤ 2*R := by
  obtain ⟨t,b⟩ := literal_height x n
  have := h t
  omega

lemma limited_door (h : Confined R x) (p : reachesTarget a x) :
    a ∈ shortList collatzStep (2*R+1) x := by
  have g : (range (visitDate x a+1)).card ≤ (range (2*R+1)).card := by
    refine card_le_card_of_injOn (fun i => collatzStep^[i] x)
      (fun i _ => mem_range.mpr (Nat.lt_succ_of_le (literal_cap h i))) ?_
    intro i u j v b
    exact along_injective p (Nat.le_of_lt_succ (mem_range.mp u))
      (Nat.le_of_lt_succ (mem_range.mp v)) b
  rw [card_range,card_range] at g
  exact trace_mem.mpr ⟨visitDate x a,by omega,visitDate_eq p⟩

theorem finite_into :
    IntoDoor R a x ↔ ¬Leaves (R+1) x ∧ a ∈ shortList collatzStep (2*R+1) x := by
  rw [← confined_finite]
  exact ⟨fun u => ⟨u.1,limited_door u.1 u.2⟩,fun u => ⟨u.1,seen_reaches u.2⟩⟩

theorem finite_other :
    closedOther R x ↔ ¬Leaves (R+1) x ∧ 1 ∉ shortList collatzStep (2*R+1) x := by
  rw [← confined_finite]
  exact ⟨fun u => ⟨u.1,fun v => u.2 (seen_reaches v)⟩,
    fun u => ⟨u.1,fun v => u.2 (limited_door u.1 v)⟩⟩

end CollatzConjecture.Ceiling.InwardBalance

namespace CollatzConjecture.Ceiling.InwardBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting HighComponentPower TritBandScreen
open SquareRootClock (DepthBound window_weight)
open CertifiedTargetMargin (Miss same_density at_eight reduced)
open CommonOrbitPower hiding flag_yes flag_no flag_bounds excess_mono_list event_nonneg
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

variable {S A : Finset ℕ} {P Q : ℕ → Prop} {C : ℝ}

/-!
## The inward charge of a door

A shortcut may skip an ordinary door while following an odd
input. Both ways to pass it are included in ordinaryH.
-/

lemma no_door_out (R a : ℕ) : lowerOut R (IntoDoor R a) = 0 := by
  refine sum_eq_zero fun x _ => ?_
  split
  · rename_i h
    rw [flag_no (fun p : IntoDoor R a (T x) => h.not_ge (p.1 0)),zero_mul]
  rfl

lemma door_toll_inside (u : a ∈ shown (j/3)) (l : x ≤ bandFloor j) :
    fluxToll (IntoDoor (bandFloor j) a) x = -(flag (Passes x a)*TaoDensity.H x) := by
  by_cases v : Confined (bandFloor j) x
  · rw [← visit_toll (shown_spec u).1.1,fluxToll,fluxToll,IntoDoor,IntoDoor,
      confine_step l,and_iff_right v,and_iff_right v]
  have z : ¬Passes x a := mt (compact_pass u) v
  rw [fluxToll,IntoDoor,IntoDoor,confine_step l,flag_no (fun p => v p.1),
    flag_no (fun p => v p.1),flag_no z]
  ring

lemma door_row (u : a ∈ shown (j/3)) :
    ∑ x ∈ range (bandFloor j+1), flag (Passes x a) * TaoDensity.H x = ordinaryH a := by
  have v := mem_range.mp (mem_filter.mp u).1
  have d := inside_band j
  have e : j < 3^j := Nat.lt_pow_self (by decide)
  refine (sum_subset (range_mono (show 2*(a+1) ≤ bandFloor j+1 by omega)) ?_).symm
  intro x _ f
  have h := not_lt.mp (mt mem_range.mpr f)
  rw [flag_no (fun p : Passes x a => by have := p.below;omega),zero_mul]

noncomputable def doorInlet (j a : ℕ) :=
  bandInward j (IntoDoor (bandFloor j) a)

theorem inlet_receipt (u : a ∈ shown (j/3)) :
    doorInlet j a = ordinaryH a + columnBill (bandFloor j) (IntoDoor (bandFloor j) a) := by
  have f := boundary_local (bandFloor j) (IntoDoor (bandFloor j) a)
  rw [sum_congr rfl (fun x m => door_toll_inside u (Nat.le_of_lt_succ (mem_range.mp m))),
    sum_neg_distrib,door_row u,sub_neg_eq_add,add_comm,no_door_out,sub_zero] at f
  rw [doorInlet,bandInward_table]
  exact f.symm

end CollatzConjecture.Ceiling.InwardBalance

namespace CollatzConjecture.Ceiling.InwardBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting HighComponentPower TritBandScreen
open SquareRootClock (DepthBound window_weight)
open CertifiedTargetMargin (Miss same_density at_eight reduced)
open CommonOrbitPower hiding flag_yes flag_no flag_bounds excess_mono_list event_nonneg
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

variable {S A : Finset ℕ} {P Q : ℕ → Prop} {C : ℝ}

/-!
## Recover the exact cycle statistic on the same inward window

Auxiliary starts on truly unbounded paths are used only to
invoke an exhaustion lemma. Such a start cannot reach a door
so it never affects a column. The observable uses finite_into.
-/

noncomputable def doorStarts (j : ℕ) :=
  (range (bandFloor j+1)).filter fun x => Confined (bandFloor j) x ∨ ¬Bounded x

lemma door_starts_all : Exhausts doorStarts := by
  intro x
  by_cases q : Bounded x
  · obtain ⟨B,h⟩ := short_ceiling q
    filter_upwards [band_floor_top.eventually (eventually_ge_atTop B)] with j l
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((h 0).trans l)),
      Or.inl (fun t => (h t).trans l)⟩
  filter_upwards [band_floor_top.eventually (eventually_ge_atTop x)] with j l
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le l),Or.inr q⟩

lemma observed_door (q : a ∈ shown (j/3)) (x : ℕ) :
    (x ∈ doorStarts j ∧ a ∈ shortList collatzStep (2*bandFloor j+1) x)
    ↔ IntoDoor (bandFloor j) a x := by
  constructor
  · rintro ⟨m,v⟩
    have r := seen_reaches v
    have b := (ancestor_bounded r).mpr ((ancestor_bounded (show reachesTarget (collatzStep a) a from ⟨1,rfl⟩)).mpr (shown_spec q).1.2.bounded)
    exact ⟨(mem_filter.mp m).2.resolve_right (not_not.mpr b),r⟩
  rintro ⟨u,v⟩
  exact ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (u 0)),Or.inl u⟩,limited_door u v⟩

lemma column_door (q : a ∈ shown (j/3)) :
    doorInlet j a = receipt (doorStarts j) (2*bandFloor j+1) a := by
  rw [inlet_receipt q,receipt,column_series]
  refine congrArg (ordinaryH a + ·) ?_
  simp_rw [observed_door q]
  rw [tsum_eq_sum (s:=range (bandFloor j+1)) (fun x v => ?_)]
  · rfl
  rw [flag_no (fun p : IntoDoor (bandFloor j) a x =>
      v (mem_range.mpr (Nat.lt_succ_of_le (p.1 0)))),zero_mul]

noncomputable def doorInwardSquare (j : ℕ) :=
  ∑ a ∈ shown (j/3), doorInlet j a ^ 2

theorem cycle_inlet_limit {μ : (Set ℕ → Prop) → ℝ} (g : CommonLaw μ) :
    Tendsto doorInwardSquare atTop (𝓝 (scale^2 * μ OtherFork)) := by
  have v : Tendsto (fun j => 2*bandFloor j+1) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [band_floor_top.eventually (eventually_ge_atTop k)] with j a
    omega
  have u : Tendsto (fun j : ℕ => j/3) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (3*k)] with j a
    omega
  refine (door_energy_limit g door_starts_all v u).congr fun j => ?_
  exact sum_congr rfl fun a m => by rw [column_door m]

end CollatzConjecture.Ceiling.InwardBalance

namespace CollatzConjecture.Ceiling.InwardBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting HighComponentPower TritBandScreen
open SquareRootClock (DepthBound window_weight)
open CertifiedTargetMargin (Miss same_density at_eight reduced)
open CommonOrbitPower hiding flag_yes flag_no flag_bounds excess_mono_list event_nonneg
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

variable {S A : Finset ℕ} {P Q : ℕ → Prop} {C : ℝ}


def closedHome (R x : ℕ) := Confined R x ∧ One x

lemma closed_main (x : ℕ) :
    ∀ᶠ j in atTop, closedHome (bandFloor j) x ↔ One x := by
  by_cases a : One x
  · obtain ⟨L,h⟩ := short_ceiling (home_bounded a)
    filter_upwards [band_floor_top.eventually (eventually_ge_atTop L)] with j l
    exact ⟨fun p => p.2,fun _ => ⟨fun i => (h i).trans l,a⟩⟩
  exact Eventually.of_forall fun _ => ⟨fun p => p.2,fun t => (a t).elim⟩

lemma closed_main_out (R : ℕ) : lowerOut R (closedHome R) = 0 := by
  refine sum_eq_zero fun x _ => ?_
  split
  · rename_i h
    rw [flag_no (fun p : closedHome R (T x) => h.not_ge (p.1 0)),zero_mul]
  rfl

noncomputable def mainInlet (j : ℕ) := bandInward j (closedHome (bandFloor j))

theorem main_inlet_limit {b : ℕ → ℝ} (p : DensityList b) :
    Tendsto mainInlet atTop (𝓝 (scale*b 8)) := by
  have f := bill_converges closed_main
  rw [invariant_formula (P:=One) (fun x => (shortcut_one x 1).symm) (p 1)] at f
  rw [same_density p]
  refine f.congr fun j => ?_
  have u (x) (l : x ≤ bandFloor j) : closedHome (bandFloor j) (T x) ↔ closedHome (bandFloor j) x :=
    and_congr (confine_step l) (shortcut_one x 1).symm
  rw [mainInlet,bandInward_balance u,closed_main_out,add_zero]

theorem main_inlet_eight (h : 2 ≤ j) :
    mainInlet j = bandInward j (IntoDoor (bandFloor j) 8) := by
  have l : 9 ≤ bandFloor j :=
    (Nat.pow_le_pow_right (n:=3) (by decide) h).trans (inside_band j)
  unfold mainInlet bandInward
  refine sum_congr rfl fun v m => ?_
  have d := (mem_Ico.mp m).1
  have a : closedHome (bandFloor j) v ↔ IntoDoor (bandFloor j) 8 v :=
    and_congr Iff.rfl ⟨at_eight (by omega),fun g => follows g ⟨3,by decide⟩⟩
  rw [a]

end CollatzConjecture.Ceiling.InwardBalance

namespace CollatzConjecture.Ceiling.InwardBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting HighComponentPower TritBandScreen
open SquareRootClock (DepthBound window_weight)
open CertifiedTargetMargin (Miss same_density at_eight reduced)
open CommonOrbitPower hiding flag_yes flag_no flag_bounds excess_mono_list event_nonneg
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

open CertifiedTargetMargin hiding flag_yes flag_no flag_bounds
/-!
## A lower bound on mass that must lie beyond the fixed cutoff

A matched low label in any transient tree has a first common vertex.
On the reference cycle both paths have already passed through 8.
A matched label on another cycle might witness only the bare cycle.
-/

def Safe (a : ℕ) := One a ∨ ¬Cyclic a

lemma shared_no_gain (k : K ≤ 3*R+3) (lx : K < x) (ly : K < y)
    (t : Together R x y) : gain K (Common x y) = 0 := by
  refine sum_eq_zero fun z hz => ?_
  obtain ⟨m,e⟩ := mem_filter.mp hz
  have l := Nat.le_of_lt_succ (mem_range.mp m)
  have f : ∀ᶠ H : ℕ in atTop, Ready R H x ∧ Ready R H y := by
    filter_upwards [ready_eventually (x+y) R] with H h
    exact ⟨h x (mem_Icc.mpr (by omega)),h y (mem_Icc.mpr (by omega))⟩
  obtain ⟨H,⟨⟨px,py⟩,q⟩,h⟩ := ((f.and (read_delta x y z)).and (eventually_ge_atTop z)).exists
  rw [← q] at e
  exact ((positive_fork px py (l.trans k) h (l.trans_lt lx) (l.trans_lt ly) e).2.2 t).elim

lemma transient_common (m : a ∈ Common x y) (n : ¬Cyclic a) :
    (Common x y).Infinite ∨ ¬NoFork (Common x y) := by
  by_contra! h
  obtain ⟨c,p⟩ := h
  obtain ⟨z,b,f⟩ := first_common (show (Common x y).Nonempty from ⟨a,m⟩)
  have sur := ((c.injOn_iff_bijOn_of_mapsTo common_step).mp p).surjOn
  obtain ⟨u,i,e⟩ := sur b
  obtain ⟨j,rfl⟩ := f u i
  have v : Cyclic z := ⟨j+1,Nat.succ_pos _,by rwa [Function.iterate_succ_apply']⟩
  exact n (v.forward (f a m))

lemma shared_points (sx : 4 < x) (sy : 4 < y)
    (p : Land R a x) (q : Land R a y) (s : Safe a) :
    (Common x y).Infinite ∨ ¬NoFork (Common x y) := by
  rcases s with r|r
  · exact Or.inr (eight_forces_fork
      ⟨at_eight sx ((landed_one p).mpr r),at_eight sy ((landed_one q).mpr r)⟩)
  exact transient_common (a:=a)
    ⟨(firstOddLanding_some_spec p).2.2,(firstOddLanding_some_spec q).2.2⟩ r

lemma shared_saving (k : K ≤ 3*R+3) (lx : K+4 < x) (ly : K+4 < y)
    (p : Land R a x) (q : Land R a y) (s : Safe a) :
    1 ≤ difference K (Common x y) := by
  have t := shared_points (by omega) (by omega) p q s
  have d := shared_no_gain k (by omega : K < x) (by omega : K < y) ⟨a,p,q⟩
  rw [difference,headSum_eq,d,points]
  rcases t with h|h
  · rw [CommonOrbitPower.flag_yes h,loss_zero (infinite_injective h)]
    linarith [(CommonOrbitPower.flag_bounds (¬NoFork (Common x y))).1]
  rw [CommonOrbitPower.flag_yes h]
  linarith [(loss_bounds K x y).2,(CommonOrbitPower.flag_bounds (Common x y).Infinite).1]

end CollatzConjecture.Ceiling.InwardBalance

namespace CollatzConjecture.Ceiling.InwardBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting HighComponentPower TritBandScreen
open SquareRootClock (DepthBound window_weight)
open CertifiedTargetMargin (Miss same_density at_eight reduced)
open CommonOrbitPower hiding flag_yes flag_no flag_bounds excess_mono_list event_nonneg
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

open CertifiedTargetMargin hiding flag_yes flag_no flag_bounds
/-!
## A lower bound on the actual tail of the target variation
-/

variable {G : Finset ℕ} {b : ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ} {w : ℕ → ℕ → ℝ}

lemma home_no_gain (k4 : 4 ≤ K) (l : Land R i x) (q : Land R j y)
    (a : One x) (v : HighBridge K i j) :
    gain K (Common x y) = 0 := by
  refine sum_eq_zero fun z hz => ?_
  obtain ⟨r,h⟩ := mem_filter.mp hz
  have zz := Nat.le_of_lt_succ (mem_range.mp r)
  obtain ⟨H,⟨m,u,v,f,p,e,g,t,c,d⟩,s⟩ :=
    ((lifted_bridge l q v).and (read_delta x y z)).exists
  rw [← s] at h
  have w := negate_bridge (zz.trans (f.le.trans p)) (by omega) p h e g t c d
  exact ((negative_fork (R:=m) (by omega) p (by omega) (by rw [w];norm_num :
    net H x y m < 0)).1 a).elim

lemma home_link_pair (k4 : 4 ≤ K) (k : K ≤ 3*R+3) (g : ∀ a ∈ G, One a) (x y : ℕ) :
    Frontier.flag (JoinedLabels K R G x y) ≤ difference K (Common x y) +
      3 * (Frontier.flag (x ≤ K+4) + Frontier.flag (y ≤ K+4)) := by
  by_cases a : x ≤ K+4 ∨ y ≤ K+4
  · have u : 1 ≤ Frontier.flag (x ≤ K+4) + Frontier.flag (y ≤ K+4) := by
      rcases a with t|t
      · rw [CommonOrbitPower.flag_yes t];exact le_add_of_nonneg_right (CommonOrbitPower.flag_bounds _).1
      rw [CommonOrbitPower.flag_yes t];exact le_add_of_nonneg_left (CommonOrbitPower.flag_bounds _).1
    have d : 0 ≤ difference K (Common x y) := sub_nonneg.mpr (score_bound ..)
    linarith [(CommonOrbitPower.flag_bounds (JoinedLabels K R G x y)).2]
  push Not at a
  rw [CommonOrbitPower.flag_no (not_le.mpr a.1),CommonOrbitPower.flag_no (not_le.mpr a.2),zero_add,mul_zero,add_zero]
  by_cases z : JoinedLabels K R G x y
  · rw [CommonOrbitPower.flag_yes z]
    obtain ⟨i,f,j,t,p,q,h⟩ := z
    rcases h with rfl|v
    · exact shared_saving k a.1 a.2 p q (Or.inl (g _ f))
    have ox := (landed_one p).mpr (g _ f)
    have oy := (landed_one q).mpr (g _ t)
    have d := home_no_gain k4 p q ox v
    have e : ¬NoFork (Common x y) :=
      eight_forces_fork ⟨at_eight (by omega) ox,at_eight (by omega) oy⟩
    rw [difference,headSum_eq,d,points,CommonOrbitPower.flag_yes e]
    linarith [(loss_bounds K x y).2,(CommonOrbitPower.flag_bounds (Common x y).Infinite).1]
  rw [CommonOrbitPower.flag_no z]
  exact sub_nonneg.mpr (score_bound ..)

theorem graph_reserve (p : DensityList b) (h : CommonLaw μ) (c : CellLaw w) (l : 4 ≤ K)
    (k : K ≤ 3*R+3) (g : ∀ a ∈ G, One a) :
    linkSum K G (w R) ≤ obstruction μ - targetExcess K b := by
  have u : Tendsto (fun N : ℕ => 6 * ((K+4:ℕ):ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have f := (difference_limit p h l).add u
  rw [add_zero] at f
  refine le_of_tendsto_of_tendsto (link_limit c K R G) f ?_
  filter_upwards [eventually_gt_atTop 0] with N n
  have t := sum_le_sum (s:=square N) (fun u _ => home_link_pair l k g u.1 u.2)
  rw [sum_add_distrib] at t
  rw [← joined_sample]
  refine (div_le_div_of_nonneg_right (t.trans
    (add_le_add le_rfl (small_sum N (K+4)))) (sq_nonneg _)).trans_eq ?_
  rw [add_div,mean]
  have z : (N:ℝ) ≠ 0 := by positivity
  field_simp

theorem graph_variation (p : DensityList b) (h : CommonLaw μ) (l : 4 ≤ K)
    (r : 1 ≤ R) (k : K ≤ 3*R+3) (g : Width K (CertifiedTargetMargin.active R) L) :
    b 8 ^ 2 ≤ (L : ℝ) * (obstruction μ - targetExcess K b) := by
  obtain ⟨w,c⟩ := has_cell_law
  let G := (CertifiedTargetMargin.active R).filter One
  have s : Width K G L := fun U q => g U (q.trans (filter_subset ..))
  have e := graph_reserve p h c l k (G:=G) (fun _ m => (mem_filter.mp m).2)
  rw [same_density p,← good_weight p c r]
  exact (width_bound (cell_nonneg c R) s).trans
    (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _))

theorem matching_variation (p : DensityList b) (h : CommonLaw μ) (l : 4 ≤ K) :
    b 8 ^ 2 ≤ (reduced K : ℝ) * (obstruction μ - targetExcess K b) :=
  graph_variation p h l (by omega) (by omega) (reduced_width K)

end CollatzConjecture.Ceiling.InwardBalance

namespace CollatzConjecture.Ceiling.InwardBalance
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting HighComponentPower TritBandScreen
open SquareRootClock (DepthBound window_weight)
open CertifiedTargetMargin (Miss same_density at_eight reduced)
open CommonOrbitPower hiding flag_yes flag_no flag_bounds excess_mono_list event_nonneg
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

open CertifiedTargetMargin hiding flag_yes flag_no flag_bounds
variable {k b : ℕ} {c : ℝ}

variable {S A : Finset ℕ} {P Q : ℕ → Prop} {C : ℝ}

/-!
## A positive, single table calculation of the full obstruction

Square only after grouping by first exit or by ordinary
entrance. These two types of column never share a start.
Restore the normalization at the ordinary parent 8.
-/

noncomputable def inwardExcess (j : ℕ) :=
  positiveSquare j + 2 * doorInwardSquare j

theorem inward_excess_limit {μ : (Set ℕ → Prop) → ℝ} (g : CommonLaw μ) :
    Tendsto inwardExcess atTop (𝓝 (scale^2 * obstruction μ)) := by
  rw [obstruction,mul_add,mul_left_comm (scale^2) 2]
  exact (positive_square_limit g).add ((cycle_inlet_limit g).const_mul 2)

theorem inward_zero :
    Tendsto inwardExcess atTop (𝓝 0) ↔ ∀ n : ℕ, 0 < n → ∃ t : ℕ, collatzStep^[t] n = 1 := by
  obtain ⟨μ,g⟩ := common_law
  rw [← obstruction_zero_iff g]
  constructor
  · intro l
    exact (mul_eq_zero.mp (tendsto_nhds_unique (inward_excess_limit g) l)).resolve_left
      (pow_ne_zero 2 scale_pos.ne')
  intro u
  simpa only [u,mul_zero] using inward_excess_limit g

def InwardTest (K : ℕ) :=
  ∃ᶠ j in atTop, (reduced K:ℝ) * inwardExcess j ≤ mainInlet j ^ 2

theorem inlet_sign {b : ℕ → ℝ} (p : DensityList b) (l : 4 ≤ K) (t : InwardTest K) :
    targetExcess K b ≤ 0 := by
  obtain ⟨μ,g⟩ := common_law
  have v := ((inward_excess_limit g).const_mul (reduced K : ℝ)).sub ((main_inlet_limit p).pow 2)
  have f : (reduced K:ℝ) * (scale^2 * obstruction μ) - (scale*b 8)^2 ≤ 0 := by
    by_contra! h
    obtain ⟨j,a,c⟩ := (t.and_eventually (v.eventually (lt_mem_nhds h))).exists
    exact (not_lt.mpr (sub_nonpos.mpr a)) c
  have e : (reduced K:ℝ)*obstruction μ ≤ b 8^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos scale_pos)
    linarith only [f]
  have r := matching_variation p g l
  have d : 0 < (reduced K:ℝ) := by
    by_contra! h
    have q := le_antisymm h (Nat.cast_nonneg _)
    rw [q,zero_mul,same_density p] at r
    exact (sq_pos_of_pos (CertifiedTargetMargin.one_pos p)).not_ge r
  apply nonpos_of_mul_nonpos_right _ d
  linarith only [e,r]

theorem inlet_complete :
    (∀ K ≥ 4, InwardTest K) ↔ ∀ n : ℕ, 0 < n → ∃ t : ℕ, collatzStep^[t] n = 1 := by
  obtain ⟨b,p⟩ := density_list
  constructor
  · intro h
    apply (target_test p).mp
    intro K
    apply sub_nonpos.mp
    exact (excess_mono_list b (le_max_right 4 K)).trans
      (inlet_sign p (le_max_left ..) (h _ (le_max_left ..)))
  intro h K _
  have f := (((main_inlet_limit p).pow 2).sub ((inward_zero.mpr h).const_mul (reduced K:ℝ)))
  rw [mul_zero,sub_zero] at f
  have u : 0 < (scale*b 8)^2 := by
    rw [same_density p]
    exact sq_pos_of_pos (mul_pos scale_pos (CertifiedTargetMargin.one_pos p))
  exact (f.eventually (lt_mem_nhds u)).frequently.mono fun _ a => (sub_pos.mp a).le

end CollatzConjecture.Ceiling.InwardBalance
