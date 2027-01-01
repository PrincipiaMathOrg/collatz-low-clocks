import Collatz.Community.Ledger.SelectedEntryDomination
import Collatz.Community.Ledger.FutureReciprocalLevels
import Collatz.Community.Ledger.PositiveStopTail
import Collatz.Community.Ledger.LandingDelayComparison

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
# A signed block bounds the entire absolute tail at 4

For Matthew Hart n-9443a4ec93, Ryan Sandford n-070bb2b0c9 and
Anton Shakov n-a9bd8a5d1a. Uses their community work on entries
and reciprocal levels, Eric Hou's slow sites, the trit and density
modules by jtsonis based on work by Lech Mazur, and the rare-event
comparison based on Sven Ullrich n-ec5c699490.

Let d be the natural density of starts reaching 1, lambda=ln(4/3)/2
and H_n the reciprocal sum on T^n x=4. D_m is the positive stop
law's unsettled mass after m additional shortcut steps.

* dory_low. For starts on one level, the small values are bounded
  by the mass of late stops which DO settle. Distinct visits to
  points of this level are disjoint, including across dates.
* dory_high. The large inputs cost O(j^-4) over the positive
  comparison. Early first stops are tested at height 3^(151j),
  and the total cost is independent of the final date.
* dory_both. Uniformly for n >= m + 93000 j,
    |lambda d - H_n| <= B (D_m-lambda(1-d)) + O(j^-4).
* dory_future. For every X >= lambda d and every n >= 3m,
    m |X-H_n| <= B sum_{m<=i<2m} (X-H_i) + o(1),
  uniformly in X and n.
* dory_absolute. The one-sided lambda-H_n <= C/n is equivalent
  to |lambda-H_n| <= C'/n. The rate itself remains open.
-/

namespace CollatzConjecture.Ceiling.AbsoluteLevelComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast RareOctaveFlux SelectedLandingRates PositiveStopLaw PrefixLandingLaw PositiveStopTail FutureReciprocalLevels FirstExitPredecessors ParitySurvivors HarmonicResidues HarmonicParity SelectedEntryDomination LandingDelayComparison StoppingDateMargin
open Frontier (DensityList density_list)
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

noncomputable def moorCharge (x : ℕ) := |supply x| + deltaCash x

lemma moor_nonneg (x : ℕ) : 0 ≤ moorCharge x :=
  add_nonneg (abs_nonneg _) (delta_cash_nn x)

lemma moor_summable : Summable moorCharge := supply_summable.abs.add (delta_mark_sum delta_gate)

lemma moor_shell (hc : 0 < C) (o : PondOsc C) (l : 1 ≤ L) :
    ∑ x ∈ Ico (3^L) (3^(L+1)), moorCharge x ≤ jettyBlock C (L/150) := by
  have w : AdjacentBound C := ⟨hc,fun i a => o i (i+1) a (by omega)⟩
  have m : ∑ x ∈ Ico (3^L) (3^(L+1)), deltaCash x =
      ∑ y ∈ deltaSlice L, TaoDensity.H y := by
    rw [deltaSlice,sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases v : DeltaStop x
    · rw [deltaCash,flag_yes v,one_mul,ite_eq_left v]
    rw [deltaCash,flag_no v,zero_mul,ite_eq_right v]
  unfold moorCharge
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

end CollatzConjecture.Ceiling.AbsoluteLevelComparison

namespace CollatzConjecture.Ceiling.AbsoluteLevelComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast RareOctaveFlux SelectedLandingRates PositiveStopLaw PrefixLandingLaw PositiveStopTail FutureReciprocalLevels FirstExitPredecessors ParitySurvivors HarmonicResidues HarmonicParity SelectedEntryDomination LandingDelayComparison StoppingDateMargin
open Frontier (DensityList density_list)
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

lemma moor_group (hc : 0 < C) (o : PondOsc C) (p : 1 ≤ j) (i : ℕ) (u : i ≤ 150) :
    ∑ x ∈ Ico (3^(150*j)) (3^(150*j+i)), moorCharge x ≤
      (i:ℝ) * jettyBlock C j := by
  induction i with
  | zero => simp
  | succ i e =>
    have h := moor_shell hc o (by omega : 1 ≤ 150*j+i)
    rw [show (150*j+i)/150 = j by omega] at h
    rw [← Nat.add_assoc,← sum_Ico_consecutive _
      (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 150*j ≤ 150*j+i))
      (Nat.pow_le_pow_right (by decide) (by omega : 150*j+i ≤ 150*j+i+1))]
    exact (add_le_add (e (by omega)) h).trans_eq (by push_cast;ring)

lemma moor_step (hc : 0 < C) (o : PondOsc C) (p : 1 ≤ j) :
    (∑ x ∈ range (3^(150*(j+1))), moorCharge x) + jettyPrice C (j+1) ≤
      (∑ x ∈ range (3^(150*j)), moorCharge x) + jettyPrice C j := by
  have a := moor_group hc o p 150 le_rfl
  rw [← show 150*(j+1)=150*j+150 by omega] at a
  change _ ≤ (150:ℝ)*jettyBlock C j at a
  rw [← sum_range_add_sum_Ico _ (Nat.pow_le_pow_right
    (by decide : 0 < 3) (by omega : 150*j ≤ 150*(j+1)))]
  linarith only [a,jetty_drop hc p]

lemma moor_iterate (hc : 0 < C) (o : PondOsc C) (p : 1 ≤ j) (n : ℕ) :
    (∑ x ∈ range (3^(150*(j+n))), moorCharge x) + jettyPrice C (j+n) ≤
      (∑ x ∈ range (3^(150*j)), moorCharge x) + jettyPrice C j := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [← Nat.add_assoc]
    exact (moor_step hc o (by omega : 1 ≤ j+n)).trans ih

end CollatzConjecture.Ceiling.AbsoluteLevelComparison

namespace CollatzConjecture.Ceiling.AbsoluteLevelComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast RareOctaveFlux SelectedLandingRates PositiveStopLaw PrefixLandingLaw PositiveStopTail FutureReciprocalLevels FirstExitPredecessors ParitySurvivors HarmonicResidues HarmonicParity SelectedEntryDomination LandingDelayComparison StoppingDateMargin
open Frontier (DensityList density_list)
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

lemma moor_total (hc : 0 < C) (o : PondOsc C) (p : 1 ≤ j) :
    (∑' x, moorCharge x) ≤ (∑ x ∈ range (3^(150*j)), moorCharge x) + jettyPrice C j := by
  have a : Tendsto (fun n : ℕ => 150*(j+n)) atTop atTop := by
    refine tendsto_atTop.2 fun t => ?_
    filter_upwards [eventually_ge_atTop t] with n l
    omega
  have u : Tendsto (fun n : ℕ => 3^(150*(j+n))) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 3)).comp a
  refine le_of_tendsto' (moor_summable.hasSum.tendsto_sum_nat.comp u) fun n => ?_
  exact (le_add_of_nonneg_right (by unfold jettyPrice;positivity)).trans
    (moor_iterate hc o p n)

lemma moor_toll (v : ∀ i, 0 ≤ f i) (b : ∀ i, f i ≤ 1) (x : ℕ) :
    deltaEntry DeltaStop f x ≤ moorCharge x := by
  rw [deltaEntry,moorCharge]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_left (le_abs_self _) (v x)).trans ?_
    exact mul_le_of_le_one_left (abs_nonneg _) (b x)
  exact mul_le_of_le_one_left (delta_positive DeltaStop x)
    ((sub_le_self _ (v _)).trans (b x))

theorem moor_tail (p : 1 ≤ j) (v : ∀ i, 0 ≤ f i) (b : ∀ i, f i ≤ 1)
    (q : ∀ x < 3^(150*j), f x = 0) :
    deltaFlux DeltaStop f ≤ jettyPrice ledgerC j := by
  let L := 3^(150*j)
  let g (x : ℕ) := if x ∈ range L then moorCharge x else 0
  have a : Summable g := summable_of_ne_finset_zero (s:=range L)
    fun x t => by unfold g;rw [ite_eq_right t]
  have z : (∑' x, g x) = ∑ x ∈ range L, moorCharge x := by
    rw [tsum_eq_sum (s:=range L) (fun x t => by unfold g;rw [ite_eq_right t])]
    exact sum_congr rfl fun x h => ite_eq_left h
  have d := delta_entry_sum delta_gate (delta_bounded v b)
  have e (x : ℕ) : deltaEntry DeltaStop f x + g x ≤ moorCharge x := by
    unfold g
    split
    · rename_i h
      rw [deltaEntry,q x (mem_range.mp h),zero_mul,zero_add]
      exact add_le_of_nonpos_left
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (v _)) (delta_positive _ _))
    exact (add_zero _).le.trans (moor_toll v b _)
  have l := (d.add a).tsum_le_tsum e moor_summable
  rw [d.tsum_add a,z] at l
  have s := moor_total ledger_oscillation.1 ledger_oscillation.2 p
  rw [add_comm] at l
  exact le_of_add_le_add_left (l.trans s)

end CollatzConjecture.Ceiling.AbsoluteLevelComparison

namespace CollatzConjecture.Ceiling.AbsoluteLevelComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast RareOctaveFlux SelectedLandingRates PositiveStopLaw PrefixLandingLaw PositiveStopTail FutureReciprocalLevels FirstExitPredecessors ParitySurvivors HarmonicResidues HarmonicParity SelectedEntryDomination LandingDelayComparison StoppingDateMargin
open Frontier (DensityList density_list)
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

/-- The shortcut orbit passes a specified point, with date zero included. -/
def DoryVisit (r x : ℕ) := ∃ i : ℕ, T^[i] x = r

lemma dory_above (h : r < x) : DoryVisit r (T x) ↔ DoryVisit r x := by
  constructor
  · rintro ⟨i,u⟩
    exact ⟨i+1,by rwa [Function.iterate_succ_apply]⟩
  rintro ⟨_|i,u⟩
  · exact (h.ne (by simpa using u.symm)).elim
  exact ⟨i,by rwa [← Function.iterate_succ_apply]⟩

lemma dory_time (u : InLevel t x) (v : InLevel n x) : t = n := by
  rcases lt_trichotomy t n with a|a|a
  · exact (settled_disjoint (estuary_future ((settled_step ..).mpr (Or.inr u)) a) v).elim
  · exact a
  exact (settled_disjoint (estuary_future ((settled_step ..).mpr (Or.inr v)) a) u).elim

lemma dory_unique (u : InLevel n r) (v : InLevel n y)
    (a : DoryVisit r x) (b : DoryVisit y x) : r = y := by
  obtain ⟨t,i⟩ := a
  obtain ⟨s,j⟩ := b
  have p : InLevel (n+t) x := by rw [InLevel,Function.iterate_add_apply,i];exact u
  have q : InLevel (n+s) x := by rw [InLevel,Function.iterate_add_apply,j];exact v
  have := Nat.add_left_cancel (dory_time p q)
  exact i.symm.trans (this.symm ▸ j)

lemma dory_late (u : InLevel n r) (a : DoryVisit r x)
    (q : m + 300*kk R ≤ n) (v : DeltaRegion R x) :
    ReachesOne (deltaSite delta_gate x) ∧ ¬ Settled m (deltaSite delta_gate x) := by
  obtain ⟨i,t⟩ := a
  have b : InLevel (n+i) x := by rw [InLevel,Function.iterate_add_apply,t];exact u
  refine ⟨(shortcut_one x _).mp (settled_one ((settled_step ..).mpr (Or.inr b))),fun h => ?_⟩
  rcases v with v|v
  · have z : kk x ≤ kk R := Nat.succ_le_succ (Nat.log_mono_right v)
    have e : Settled (m+deltaDate delta_gate x) x := by
      simpa only [Settled,Function.iterate_add_apply,deltaSite] using h
    exact settled_disjoint (estuary_future e (by have := delta_short delta_gate x;omega : m+deltaDate delta_gate x ≤ n+i)) b
  rw [delta_fix delta_gate v] at h
  exact settled_disjoint (estuary_future h (by omega : m ≤ n+i)) b

end CollatzConjecture.Ceiling.AbsoluteLevelComparison

namespace CollatzConjecture.Ceiling.AbsoluteLevelComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast RareOctaveFlux SelectedLandingRates PositiveStopLaw PrefixLandingLaw PositiveStopTail FutureReciprocalLevels FirstExitPredecessors ParitySurvivors HarmonicResidues HarmonicParity SelectedEntryDomination LandingDelayComparison StoppingDateMargin
open Frontier (DensityList density_list)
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

/-- The part of the unsettled mass which will settle. -/
noncomputable def doryRemainder (f : ℕ → ℝ) (m : ℕ) :=
  deltaDelay delta_gate m - scale*(1-f 1)

def DoryLate (m x : ℕ) := ReachesOne x ∧ ¬ Settled m x

lemma dory_center (p : DensityList f) (m : ℕ) :
    deltaMass delta_gate (fun x => flag (DoryLate m x)) = doryRemainder f m := by
  have a (x : ℕ) : ReachesOne (T x) ↔ ReachesOne x := (shortcut_one x 1).symm
  have g : deltaMass delta_gate (fun x => flag (ReachesOne x)) = scale*f 1 :=
    delta_density delta_gate (R:=1) (fun _ _ => a _) (fun _ _ => a _) (p 1)
  have e : (fun x => flag (DoryLate m x)) = fun x => flag (ReachesOne x)-deltaSeen m x := by
    funext x
    unfold deltaSeen DoryLate
    by_cases v : Settled m x
    · rw [flag_no (fun z => z.2 v),flag_yes (show ReachesOne x from settled_one v),flag_yes v,sub_self]
    rw [flag_no v,and_iff_left v,sub_zero]
  rw [e,delta_linear delta_gate (q:=deltaSeen m) (delta_flag ReachesOne) (delta_flag (Settled m)),g,
    doryRemainder,deltaDelay]
  ring

lemma dory_nn (p : DensityList f) (m : ℕ) : 0 ≤ doryRemainder f m := by
  rw [← dory_center p]
  exact delta_nonnegative delta_gate (fun _ => (flag_bounds _).1) (fun _ => (flag_bounds _).2)

lemma dory_decreasing (f : ℕ → ℝ) : Antitone (doryRemainder f) :=
  fun _ _ h => sub_le_sub (delta_decreasing delta_gate h) le_rfl

end CollatzConjecture.Ceiling.AbsoluteLevelComparison

namespace CollatzConjecture.Ceiling.AbsoluteLevelComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast RareOctaveFlux SelectedLandingRates PositiveStopLaw PrefixLandingLaw PositiveStopTail FutureReciprocalLevels FirstExitPredecessors ParitySurvivors HarmonicResidues HarmonicParity SelectedEntryDomination LandingDelayComparison StoppingDateMargin
open Frontier (DensityList density_list)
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

noncomputable def doryTest (S : Finset ℕ) (x : ℕ) :=
  ∑ r ∈ S, flag (DoryVisit r x)

lemma dory_nonneg (S : Finset ℕ) (x : ℕ) : 0 ≤ doryTest S x :=
  sum_nonneg fun _ _ => (flag_bounds _).1

lemma dory_union (h : ∀ r ∈ S, InLevel n r) (x : ℕ) :
    doryTest S x = flag (∃ r ∈ S, DoryVisit r x) := by
  by_cases a : ∃ r ∈ S, DoryVisit r x
  · rw [flag_yes a]
    obtain ⟨r,v,w⟩ := a
    unfold doryTest
    rw [sum_eq_single_of_mem r v,flag_yes w]
    intro i m z
    exact flag_no fun g => z (dory_unique (h i m) (h r v) g w)
  rw [flag_no a]
  exact sum_eq_zero fun i v => flag_no fun g => a ⟨i,v,g⟩

lemma dory_sum (c : DeltaGate P) (h : ∀ r ∈ S, InLevel n r) :
    (∑ r ∈ S, deltaMass c (fun x => flag (DoryVisit r x))) = deltaMass c (doryTest S) := by
  have v (x : ℕ) : |doryTest S x| ≤ 1 := by rw [dory_union h];exact delta_flag (fun y => ∃ r ∈ S, DoryVisit r y) x
  rw [delta_discrete c v]
  simp_rw [fun r => delta_discrete c (delta_flag (DoryVisit r))]
  have z (r : ℕ) (_ : r ∈ S) : Summable (fun x => flag (DoryVisit r x)*deltaAtom c x) :=
    strait_item c _
  rw [← Summable.tsum_finsetSum z]
  exact tsum_congr fun x => (sum_mul S (fun r => flag (DoryVisit r x)) _).symm

end CollatzConjecture.Ceiling.AbsoluteLevelComparison

namespace CollatzConjecture.Ceiling.AbsoluteLevelComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast RareOctaveFlux SelectedLandingRates PositiveStopLaw PrefixLandingLaw PositiveStopTail FutureReciprocalLevels FirstExitPredecessors ParitySurvivors HarmonicResidues HarmonicParity SelectedEntryDomination LandingDelayComparison StoppingDateMargin
open Frontier (DensityList density_list)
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

lemma dory_pack (p : DensityList f) (h : ∀ r ∈ S, InLevel n r) (q : m+300*kk R ≤ n) :
    (∑ r ∈ S, deltaMass (delta_region R) (fun x => flag (DoryVisit r x))) ≤ doryRemainder f m := by
  let c := delta_region R
  let g := fun x => flag (DoryLate m x)
  rw [dory_sum c h,← dory_center p,← estuary_nest delta_gate c (fun _ v => Or.inr v)]
  rw [estuary_retest c (g:=doryTest S ∘ deltaSite c)
    (fun x v => by simp only [Function.comp_apply,delta_fix c v]),
    estuary_retest c (f:=g ∘ deltaSite delta_gate)
      (g:=(g ∘ deltaSite delta_gate) ∘ deltaSite c)
      (fun x v => by simp only [Function.comp_apply,delta_fix c v])]
  refine delta_mono c (fun _ => dory_nonneg ..) (fun x => ?_) (fun _ => (flag_bounds _).2)
  change doryTest S (deltaSite c x) ≤ flag (DoryLate m (deltaSite delta_gate (deltaSite c x)))
  rw [dory_union h]
  by_cases a : ∃ r ∈ S, DoryVisit r (deltaSite c x)
  · rw [flag_yes a]
    obtain ⟨r,v,w⟩ := a
    have d : DoryLate m (deltaSite delta_gate (deltaSite c x)) :=
      dory_late (h r v) w q (delta_hit c x)
    exact (flag_yes d).ge
  rw [flag_no a]
  exact (flag_bounds _).1

end CollatzConjecture.Ceiling.AbsoluteLevelComparison

namespace CollatzConjecture.Ceiling.AbsoluteLevelComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast RareOctaveFlux SelectedLandingRates PositiveStopLaw PrefixLandingLaw PositiveStopTail FutureReciprocalLevels FirstExitPredecessors ParitySurvivors HarmonicResidues HarmonicParity SelectedEntryDomination LandingDelayComparison StoppingDateMargin
open Frontier (DensityList density_list)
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

lemma dory_floor :
    ∃ B : ℝ, 0 < B ∧ ∀ R r : ℕ, r ≤ R → ¬ 3 ∣ r →
      1/(r:ℝ) ≤ B*deltaMass (delta_region R) (fun x => flag (DoryVisit r x)) := by
  obtain ⟨A,u,b⟩ := quay_floor
  refine ⟨A/scale,div_pos u scale_pos,?_⟩
  intro R r q v
  have a : 0 < r := Nat.pos_of_ne_zero (fun e => v (e.symm ▸ dvd_zero 3))
  have h : facetStable (r+1) (DoryVisit r) := fun _ g => dory_above g
  obtain ⟨d,w⟩ := facet_mean h
  have z := b r r (by omega) le_rfl v _ _ h w ⟨0,rfl⟩
  have k : deltaMass (delta_region R) (fun x => flag (DoryVisit r x)) = scale*d :=
    delta_density (delta_region R) (R:=r)
      (fun _ m => dory_above (lt_of_not_ge (fun e => m (Or.inl (e.trans q)))))
      (fun _ g => dory_above g) w
  rw [k,← mul_assoc,div_mul_cancel₀ _ scale_pos.ne',div_le_iff₀ (by positivity)]
  exact z.trans_eq (by ring)

/-- Every finite set of units on one level, bounded in height,
is controlled by the part of the stop law still due to settle. -/
theorem dory_unit :
    ∃ B : ℝ, 0 < B ∧ ∀ f, DensityList f → ∀ R (S : Finset ℕ) n m, m+300*kk R ≤ n →
      (∀ r ∈ S, r ≤ R ∧ ¬ 3 ∣ r ∧ InLevel n r) →
      (∑ r ∈ S, 1/(r:ℝ)) ≤ B*doryRemainder f m := by
  obtain ⟨B,h,b⟩ := dory_floor
  refine ⟨B,h,?_⟩
  intro f p R S n m q v
  have e := sum_le_sum (s:=S) (fun r u => b R r (v r u).1 (v r u).2.1)
  rw [← mul_sum] at e
  exact e.trans (mul_le_mul_of_nonneg_left (dory_pack p (fun r u => (v r u).2.2) q) h.le)

end CollatzConjecture.Ceiling.AbsoluteLevelComparison

namespace CollatzConjecture.Ceiling.AbsoluteLevelComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast RareOctaveFlux SelectedLandingRates PositiveStopLaw PrefixLandingLaw PositiveStopTail FutureReciprocalLevels FirstExitPredecessors ParitySurvivors HarmonicResidues HarmonicParity SelectedEntryDomination LandingDelayComparison StoppingDateMargin
open Frontier (DensityList density_list)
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

lemma dory_even (h : ∀ r ∈ S, Even r) :
    (∑ r ∈ S, 1/(r:ℝ)) = (1/2:ℝ)*(∑ r ∈ S.image T, 1/(r:ℝ)) := by
  have a (r : ℕ) (u : r ∈ S) : r = 2*T r := by
    obtain ⟨k,w⟩ := h r u
    rw [w,← two_mul,T_even]
  have z : Set.InjOn T S := fun x u y v e => (a x u).trans (by rw [e,← a y v])
  rw [sum_image z,mul_sum]
  refine sum_congr rfl fun x u => ?_
  have w : (x:ℝ) = 2*(T x:ℝ) := by exact_mod_cast a x u
  rw [w]
  ring

lemma dory_odd (h : ∀ r ∈ S, ¬Even r) :
    (∑ r ∈ S, 1/(r:ℝ)) ≤ 2*(∑ r ∈ S.image T, 1/(r:ℝ)) := by
  have a (r : ℕ) (u : r ∈ S) : 2*T r = 3*r+1 := T_odd ((Nat.even_or_odd r).resolve_left (h r u))
  have z : Set.InjOn T S := fun x u y v e => by
    have := a x u
    have := a y v
    omega
  rw [sum_image z,mul_sum]
  apply sum_le_sum
  intro x u
  have q := a x u
  have b : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have w : 0 < (T x:ℝ) := by exact_mod_cast (show 0 < T x by omega)
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ b w,one_mul]
  exact_mod_cast (show T x ≤ 2*x by omega)

end CollatzConjecture.Ceiling.AbsoluteLevelComparison

namespace CollatzConjecture.Ceiling.AbsoluteLevelComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast RareOctaveFlux SelectedLandingRates PositiveStopLaw PrefixLandingLaw PositiveStopTail FutureReciprocalLevels FirstExitPredecessors ParitySurvivors HarmonicResidues HarmonicParity SelectedEntryDomination LandingDelayComparison StoppingDateMargin
open Frontier (DensityList density_list)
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

/-- Remove powers of two. Each odd start maps injectively to a unit. -/
theorem dory_low :
    ∃ B : ℝ, 0 < B ∧ ∀ f, DensityList f → ∀ R (S : Finset ℕ) n m j,
      2^(j+1) ≤ R → m+300*kk R+j ≤ n →
      (∀ r ∈ S, 0 < r ∧ r < 2^j ∧ InLevel n r) →
      (∑ r ∈ S, 1/(r:ℝ)) ≤ B*doryRemainder f m := by
  obtain ⟨B,h,b⟩ := dory_unit
  refine ⟨4*B,by positivity,?_⟩
  intro f p R S n m j
  induction j generalizing S n with
  | zero =>
    intro _ _ g
    have e : S = ∅ := eq_empty_iff_forall_notMem.mpr fun r v => by
      obtain ⟨t,z,_⟩ := g r v
      rw [pow_zero] at z
      omega
    rw [e,sum_empty]
    exact mul_nonneg (by positivity) (dory_nn p m)
  | succ j ih =>
    intro u v g
    let l := n-1
    have e (x : ℕ) (w : x ∈ S) : InLevel l (T x) := by
      have z := (g x w).2.2
      rw [InLevel,← Function.iterate_succ_apply,show l.succ=n by unfold l;omega]
      exact z
    let A := S.filter Even
    let D := S.filter (fun x => ¬ Even x)
    have z : 2^(j+1) ≤ R := (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_succ (j+1))).trans u
    have i := ih (A.image T) l z (by unfold l;omega) (by
      intro r w
      obtain ⟨x,q,rfl⟩ := mem_image.mp w
      obtain ⟨w,⟨k,s⟩⟩ := mem_filter.mp q
      obtain ⟨t,a,_⟩ := g x w
      have y : x = 2*T x := by rw [s,← two_mul,T_even]
      rw [pow_succ] at a
      exact ⟨by omega,by omega,e x w⟩)
    have d := b f p R (D.image T) l m (by unfold l;omega) (by
      intro r w
      obtain ⟨x,q,rfl⟩ := mem_image.mp w
      obtain ⟨w,o⟩ := mem_filter.mp q
      have := T_odd ((Nat.even_or_odd x).resolve_left o)
      obtain ⟨t,a,_⟩ := g x w
      rw [pow_succ] at u
      exact ⟨by omega,by omega,e x w⟩)
    have y := dory_odd (S:=D) (fun _ q => (mem_filter.mp q).2)
    rw [← sum_filter_add_sum_filter_not S Even,dory_even (S:=A) (fun _ q => (mem_filter.mp q).2)]
    change (1/2:ℝ)*(∑ r ∈ A.image T,1/(r:ℝ)) + (∑ r ∈ D,1/(r:ℝ)) ≤ _
    linarith only [i,d,y]

end CollatzConjecture.Ceiling.AbsoluteLevelComparison

namespace CollatzConjecture.Ceiling.AbsoluteLevelComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast RareOctaveFlux SelectedLandingRates PositiveStopLaw PrefixLandingLaw PositiveStopTail FutureReciprocalLevels FirstExitPredecessors ParitySurvivors HarmonicResidues HarmonicParity SelectedEntryDomination LandingDelayComparison StoppingDateMargin
open Frontier (DensityList density_list)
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

noncomputable def doryHigh (n j : ℕ) :=
  ∑ x ∈ Ico (3^(152*j)) (2^n*5), wharfTest n x / (x:ℝ)

lemma dory_split :
    ∃ B : ℝ, 0 < B ∧ ∀ f, DensityList f → ∀ n m j : ℕ, 1 ≤ j → m+93000*j ≤ n →
      lakeLevel n ≤ doryHigh n j + B*doryRemainder f m := by
  obtain ⟨B,h,b⟩ := dory_low
  refine ⟨B,h,?_⟩
  intro f p n m j v q
  let L := (3:ℕ)^(152*j)
  let R := (2:ℕ)^(304*j+1)
  have w : L ≤ 2^(304*j) := by
    rw [show 304*j=2*(152*j) by omega,pow_mul]
    exact Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) _
  have g : kk R ≤ 304*j+2 := Nat.log_lt_of_lt_pow (by unfold R;positivity)
    ((Nat.pow_le_pow_left (by decide : 2 ≤ 3) (304*j+1)).trans_lt
      (Nat.pow_lt_pow_right (by decide : 1 < 3) (by omega : 304*j+1<304*j+2)))
  let S := (range L).filter (InLevel n)
  have t := b f p R S n m (304*j) le_rfl (by omega) (by
    intro x e
    obtain ⟨a,u⟩ := mem_filter.mp e
    have d : 0 < x := Nat.pos_of_ne_zero (fun k => by
      rw [InLevel,k,Function.iterate_fixed (show T 0=0 from rfl)] at u
      omega)
    exact ⟨d,(mem_range.mp a).trans_le w,u⟩)
  have e : L ≤ 2^n*5 := w.trans ((Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : 304*j ≤ n)).trans (by omega))
  have a : 2*(2^n*2+1) ≤ 2^n*5 := by
    have : 2 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ n)
    omega
  rw [← lake_extend_div a,← sum_range_add_sum_Ico _ e,add_comm]
  apply add_le_add le_rfl
  refine le_trans (le_of_eq ?_) t
  unfold S
  rw [sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases z : InLevel n x
  · rw [flag_yes z,ite_eq_left z]
  rw [flag_no z,ite_eq_right z,zero_div]

end CollatzConjecture.Ceiling.AbsoluteLevelComparison

namespace CollatzConjecture.Ceiling.AbsoluteLevelComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast RareOctaveFlux SelectedLandingRates PositiveStopLaw PrefixLandingLaw PositiveStopTail FutureReciprocalLevels FirstExitPredecessors ParitySurvivors HarmonicResidues HarmonicParity SelectedEntryDomination LandingDelayComparison StoppingDateMargin
open Frontier (DensityList density_list)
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

noncomputable def doryBand (j i x : ℕ) := flag (3^(151*j) ≤ x ∧ InLevel i x)
noncomputable def doryRow (n j r x : ℕ) :=
  jettyTerm delta_gate r (doryBand j (n-(r+1))) x

lemma dory_price :
    ∃ B : ℝ, 0 < B ∧ ∀ j ≥ 1, jettyPrice ledgerC j ≤ B/(j:ℝ)^5 := by
  obtain ⟨A,u,b⟩ := headland_exp 5 (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num)
  have := ledger_oscillation.1
  refine ⟨270*ledgerC + 149600*A,by positivity,?_⟩
  intro j d
  unfold jettyPrice
  rw [add_div,mul_div_assoc 149600]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (b j d) (by norm_num))

lemma dory_height (r j L : ℕ) (g : r ≤ j) :
    2^r * 3^(L*j) ≤ (3:ℕ)^((L+1)*j) := by
  rw [Nat.add_mul,one_mul,add_comm (L*j),pow_add]
  exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by decide : 0 < 2) g).trans
    (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _))

lemma dory_part (g : r ≤ j) (p : x < 3^(150*j)) (i : ℕ) :
    jettyPart delta_gate r (doryBand j i) x = 0 := by
  rw [jettyPart]
  split
  · rename_i h
    have d : deltaSite delta_gate x < 3^(151*j) :=
      (bluff_growth x _).trans_lt ((Nat.mul_lt_mul_of_pos_left p (by positivity)).trans_le
        (dory_height _ _ 150 (h.trans g)))
    exact flag_no fun a => d.not_ge a.1
  rfl

end CollatzConjecture.Ceiling.AbsoluteLevelComparison

namespace CollatzConjecture.Ceiling.AbsoluteLevelComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast RareOctaveFlux SelectedLandingRates PositiveStopLaw PrefixLandingLaw PositiveStopTail FutureReciprocalLevels FirstExitPredecessors ParitySurvivors HarmonicResidues HarmonicParity SelectedEntryDomination LandingDelayComparison StoppingDateMargin
open Frontier (DensityList density_list)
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

lemma dory_row_nn (n j r x : ℕ) : 0 ≤ doryRow n j r x :=
  mul_nonneg (mul_nonneg (flag_bounds _).1 (flag_bounds _).1) (H_nonneg _)

lemma dory_row (u : r < j) (p : j ≤ n) :
    (∑ x ∈ range (2^n*5), doryRow n j r x) ≤ jettyPrice ledgerC j := by
  let i := n-(r+1)
  have w : ∀ x ≥ 2^i*5, doryBand j i x = 0 := by
    intro x h
    have := Nat.two_pow_pos i
    exact flag_no fun t => by have := lake_small t.2;omega
  have e : 2*(2^r*(2^i*5)) = (2:ℕ)^n*5 := by
    rw [← Nat.mul_assoc _ (2^i),← Nat.pow_add,← Nat.mul_assoc,← Nat.pow_succ']
    rw [show (r+i).succ=n by unfold i;omega]
  rw [← e]
  unfold doryRow
  rw [← jetty_finite delta_gate w]
  apply moor_tail (by omega)
  · intro x
    rw [jettyPart]
    split
    · exact (flag_bounds _).1
    exact le_rfl
  · intro x
    rw [jettyPart]
    split
    · exact (flag_bounds _).2
    exact zero_le_one
  exact fun _ v => dory_part u.le v i

lemma dory_cash (v : 0 < j) (L N : ℕ) (u : 3^(150*j) ≤ L) :
    (∑ x ∈ Ico L N, deltaCash x) ≤ jettyPrice ledgerC j := by
  let D := (3:ℕ)^(150*j)
  have a : Disjoint (range D) (Ico L N) := by
    refine disjoint_left.mpr fun x t w => ?_
    exact (mem_range.mp t).not_ge (u.trans (mem_Ico.mp w).1)
  have d := (moor_summable.sum_le_tsum (range D ∪ Ico L N) (fun x _ => moor_nonneg x)).trans
    (moor_total ledger_oscillation.1 ledger_oscillation.2 v)
  rw [sum_union a] at d
  exact (sum_le_sum (s:=Ico L N)
    (fun x _ => show deltaCash x ≤ moorCharge x from le_add_of_nonneg_left (abs_nonneg (supply x)))).trans
      (le_of_add_le_add_left d)

end CollatzConjecture.Ceiling.AbsoluteLevelComparison

namespace CollatzConjecture.Ceiling.AbsoluteLevelComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast RareOctaveFlux SelectedLandingRates PositiveStopLaw PrefixLandingLaw PositiveStopTail FutureReciprocalLevels FirstExitPredecessors ParitySurvivors HarmonicResidues HarmonicParity SelectedEntryDomination LandingDelayComparison StoppingDateMargin
open Frontier (DensityList density_list)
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

lemma dory_big (h : 3^(152*j) ≤ x) (q : deltaDate delta_gate x ≤ j) :
    3^(151*j) ≤ deltaSite delta_gate x := by
  apply le_of_not_gt
  intro b
  have v : x ≤ 2^(deltaDate delta_gate x)*deltaSite delta_gate x :=
    lower_clock x _
  exact ((Nat.mul_lt_mul_of_pos_left b (by positivity)).trans_le
    (dory_height _ _ 151 q)).not_ge (h.trans v)

lemma dory_paid (h : 3^(152*j) ≤ x) (u : InLevel n x) (e : deltaDate delta_gate x = r+1)
    (a : r < j) (b : j ≤ n) : doryRow n j r x = TaoDensity.H x := by
  have g : InLevel (n-(r+1)) (deltaSite delta_gate x) := by
    rw [InLevel,deltaSite,← Function.iterate_add_apply,show n-(r+1)+deltaDate delta_gate x=n by omega]
    exact u
  have k := dory_big h (by omega)
  rw [doryRow,jettyTerm,doryBand,flag_yes e,flag_yes (And.intro k g),one_mul,one_mul]

lemma dory_late_nn (b : m ≤ n) (x : ℕ) :
    0 ≤ ∑ i ∈ range m, wharfPart n i x := by
  rw [wharf_slice b]
  split
  · exact mul_nonneg (wharf_test_nn _ _) (H_nonneg _)
  exact le_rfl

lemma dory_early (p : j ≤ n) (h : 3^(152*j) ≤ x) :
    wharfTest n x * TaoDensity.H x ≤
      (∑ i ∈ range (n-j), wharfPart n i x) + deltaCash x +
      ∑ r ∈ range j, doryRow n j r x := by
  have e := dory_late_nn (by omega : n-j ≤ n) x
  have a : 0 ≤ ∑ r ∈ range j, doryRow n j r x := sum_nonneg (fun _ _ => dory_row_nn ..)
  have c := delta_cash_nn x
  by_cases g : InLevel n x
  · have t : deltaDate delta_gate x ≤ n := delta_first delta_gate (by
      rw [show T^[n] x = 4 from g];exact Or.inl (by norm_num))
    rcases lt_or_ge j (deltaDate delta_gate x) with v|v
    · rw [wharf_slice (by omega : n-j ≤ n),ite_eq_left (And.intro (by omega) t)]
      exact (le_add_of_nonneg_right c).trans (le_add_of_nonneg_right a)
    rw [wharfTest,flag_yes g,one_mul]
    cases z : deltaDate delta_gate x with
    | zero =>
      have d := delta_hit delta_gate x
      rw [deltaSite,z,Function.iterate_zero_apply] at d
      rw [deltaCash,flag_yes d,one_mul]
      exact (le_add_of_nonneg_left e).trans (le_add_of_nonneg_right a)
    | succ r =>
      have f := single_le_sum (f:=fun r => doryRow n j r x) (fun _ _ => dory_row_nn ..)
        (mem_range.mpr (by omega : r < j))
      rw [dory_paid h g z (by omega) p] at f
      exact f.trans (le_add_of_nonneg_left (add_nonneg e c))
  rw [wharfTest,flag_no g,zero_mul]
  exact add_nonneg (add_nonneg e c) a

end CollatzConjecture.Ceiling.AbsoluteLevelComparison

namespace CollatzConjecture.Ceiling.AbsoluteLevelComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast RareOctaveFlux SelectedLandingRates PositiveStopLaw PrefixLandingLaw PositiveStopTail FutureReciprocalLevels FirstExitPredecessors ParitySurvivors HarmonicResidues HarmonicParity SelectedEntryDomination LandingDelayComparison StoppingDateMargin
open Frontier (DensityList density_list)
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

lemma dory_tilt (v : 1 ≤ j) (p : j ≤ n) :
    (∑ x ∈ Ico (3^(152*j)) (2^n*5), wharfTest n x * TaoDensity.H x) ≤
      wharfLate n (n-j) + (1+j:ℝ)*jettyPrice ledgerC j := by
  let S := Ico (3^(152*j)) (2^n*5)
  have s : S ⊆ range (2^n*5) := fun _ h => mem_range.mpr (mem_Ico.mp h).2
  have a := sum_le_sum (s:=S) (fun x u => dory_early p (mem_Ico.mp u).1)
  rw [sum_add_distrib,sum_add_distrib,sum_comm (f:=fun x r => doryRow n j r x)] at a
  have c := dory_cash v (3^(152*j)) (2^n*5) (Nat.pow_le_pow_right (by decide)
    (by omega : 150*j ≤ 152*j))
  have z : (∑ x ∈ S, ∑ i ∈ range (n-j), wharfPart n i x) ≤ wharfLate n (n-j) :=
    sum_le_sum_of_subset_of_nonneg s (fun x _ _ => dory_late_nn (by omega : n-j ≤ n) x)
  have y (r : ℕ) (u : r ∈ range j) :
      ∑ x ∈ S, doryRow n j r x ≤ jettyPrice ledgerC j :=
    (sum_le_sum_of_subset_of_nonneg s (fun x _ _ => dory_row_nn n j r x)).trans
      (dory_row (mem_range.mp u) p)
  have e := sum_le_sum y
  rw [sum_const,card_range,nsmul_eq_mul] at e
  exact (a.trans (add_le_add (add_le_add z c) e)).trans_eq (by ring)

end CollatzConjecture.Ceiling.AbsoluteLevelComparison

namespace CollatzConjecture.Ceiling.AbsoluteLevelComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast RareOctaveFlux SelectedLandingRates PositiveStopLaw PrefixLandingLaw PositiveStopTail FutureReciprocalLevels FirstExitPredecessors ParitySurvivors HarmonicResidues HarmonicParity SelectedEntryDomination LandingDelayComparison StoppingDateMargin
open Frontier (DensityList density_list)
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

/-- The part above the cutoff already agrees from above with the
positive law, with an error independent of the final date. -/
theorem dory_high :
    ∃ (R : ℕ) (C : ℝ), 0 < R ∧ 0 < C ∧ ∀ n j : ℕ, R ≤ j → j ≤ n →
      doryHigh n j ≤ scale - deltaDelay delta_gate (n-j) + C/(j:ℝ)^4 := by
  obtain ⟨R,A,r,t,a⟩ := wharf_tail
  obtain ⟨B,h,b⟩ := wharf_late
  obtain ⟨D,u,d⟩ := dory_price
  refine ⟨R+45300,A+B+2*D,by omega,by positivity,?_⟩
  intro n j p q
  have v : 0 < j := by omega
  have z : ((j:ℝ)^4) ≤ (↑(152*j:ℕ):ℝ)^5 := by
    refine (pow_le_pow_right₀ (by exact_mod_cast v : (1:ℝ) ≤ j) (by decide : 4 ≤ 5)).trans ?_
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show j ≤ 152*j by omega)) _
  have g := (abs_le.mp (a (152*j) (by omega) (2^n*5) _ (wharf_test n))).1
  simp only [pondErr,sum_sub_distrib] at g
  have i := div_le_div_of_nonneg_left t.le (by positivity) z
  have w := (abs_le.mp (b n (n-j) j (by omega) (by omega))).1
  have y : (1+j:ℝ)*jettyPrice ledgerC j ≤ 2*D/(j:ℝ)^4 := by
    refine (mul_le_mul_of_nonneg_left (d j v) (by positivity : 0 ≤ (1+j:ℝ))).trans ?_
    refine (mul_le_mul_of_nonneg_right (show (1+j:ℝ) ≤ 2*j by
      linarith only [show (1:ℝ) ≤ j by exact_mod_cast v]) (by positivity : 0 ≤ D/(j:ℝ)^5)).trans_eq ?_
    field_simp
  rw [add_div,add_div,doryHigh]
  linarith only [g,i,w,y,dory_tilt v q]

end CollatzConjecture.Ceiling.AbsoluteLevelComparison

namespace CollatzConjecture.Ceiling.AbsoluteLevelComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast RareOctaveFlux SelectedLandingRates PositiveStopLaw PrefixLandingLaw PositiveStopTail FutureReciprocalLevels FirstExitPredecessors ParitySurvivors HarmonicResidues HarmonicParity SelectedEntryDomination LandingDelayComparison StoppingDateMargin
open Frontier (DensityList density_list)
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

/-- Both sides of the individual level approximation, centered at
the actual limit even if the conjecture fails. -/
theorem dory_both :
    ∃ (R : ℕ) (B C : ℝ), 0 < R ∧ 0 < B ∧ 0 < C ∧
    ∀ f, DensityList f → ∀ n m j : ℕ, R ≤ j → m+93000*j ≤ n →
      |scale*f 1 - lakeLevel n| ≤ B*doryRemainder f m + C/(j:ℝ)^4 := by
  obtain ⟨R,A,r,t,a⟩ := dory_high
  obtain ⟨B,h,b⟩ := dory_split
  obtain ⟨L,D,l,u,d⟩ := wharf_slack
  refine ⟨R+L,B+1,A+D,by omega,by positivity,by positivity,?_⟩
  intro f p n m j v q
  have x := b f p n m j (by omega) q
  have y := a n j (by omega) (by omega)
  have z := delta_missing delta_gate p (n-j)
  have w := d n m j (by omega) (by omega)
  have g : 0 ≤ A/(j:ℝ)^4 := by positivity
  have e : 0 ≤ D/(j:ℝ)^4 := by positivity
  have s := dory_nn p m
  have c := mul_nonneg h.le s
  rw [add_div,add_mul,one_mul]
  apply abs_le.mpr
  constructor
  · linarith only [x,y,z,s,e]
  unfold doryRemainder at *
  linarith only [w,c,g]

end CollatzConjecture.Ceiling.AbsoluteLevelComparison

namespace CollatzConjecture.Ceiling.AbsoluteLevelComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast RareOctaveFlux SelectedLandingRates PositiveStopLaw PrefixLandingLaw PositiveStopTail FutureReciprocalLevels FirstExitPredecessors ParitySurvivors HarmonicResidues HarmonicParity SelectedEntryDomination LandingDelayComparison StoppingDateMargin
open Frontier (DensityList density_list)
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

/-- The center may range from the actual limit up to the conjectured
value, or beyond. All constants are independent of this choice. -/
theorem dory_block :
    ∃ (R : ℕ) (B C : ℝ), 0 < R ∧ 0 < B ∧ 0 < C ∧
    ∀ f, DensityList f → ∀ X ≥ scale*f 1, ∀ m n : ℕ, R ≤ m → 3*m ≤ n →
      m * |X - lakeLevel n| ≤
        B * (m*X - wharfSum m m) + (B*wharfLoss m + C/(m:ℝ)^3) := by
  obtain ⟨R,B,C,r,u,h,b⟩ := dory_both
  let D := C*(↑(186000:ℕ):ℝ)^4
  refine ⟨93000*R,B+1,D,by positivity,by positivity,by unfold D;positivity,?_⟩
  intro f p X x m n v q
  have t : 0 < m := by omega
  have w := (b f p n (m+m) (m/93000) (by omega) (by omega)).trans
    (add_le_add le_rfl (wharf_power t (by omega : m ≤ 186000*(m/93000)) h.le))
  have a : |X-lakeLevel n| ≤ X-scale*f 1 + (B*doryRemainder f (m+m)+D/(m:ℝ)^4) :=
    (abs_sub_le X (scale*f 1) _).trans (add_le_add (abs_of_nonneg (sub_nonneg.mpr x)).le w)
  have z := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) m)
  have e : (m:ℝ)*(D/(m:ℝ)^4) = D/(m:ℝ)^3 := by field_simp
  rw [mul_add,mul_add,e] at z
  have g : (m:ℝ) * (X-scale*f 1) + m*doryRemainder f (m+m) ≤
      m*X - wharfSum m m + wharfLoss m := by
    unfold doryRemainder
    linarith only [wharf_mean m m]
  have i := mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ B+1)
  have y := mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (dory_nn p (m+m))
  have l := mul_nonneg u.le (mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (sub_nonneg.mpr x))
  linarith only [i,y,z,l]

end CollatzConjecture.Ceiling.AbsoluteLevelComparison

namespace CollatzConjecture.Ceiling.AbsoluteLevelComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast RareOctaveFlux SelectedLandingRates PositiveStopLaw PrefixLandingLaw PositiveStopTail FutureReciprocalLevels FirstExitPredecessors ParitySurvivors HarmonicResidues HarmonicParity SelectedEntryDomination LandingDelayComparison StoppingDateMargin
open Frontier (DensityList density_list)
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

/-- A signed block of deficits bounds the absolute pointwise error
everywhere in the subsequent tail, paying o(1) on the block scale. -/
theorem dory_future :
    ∃ B : ℝ, 0 < B ∧ ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ f, DensityList f →
    ∀ X ≥ scale*f 1, ∀ m n : ℕ, R ≤ m → 3*m ≤ n →
      m * |X - lakeLevel n| ≤ B * (m*X - wharfSum m m) + ε := by
  obtain ⟨R,B,C,_,u,_,b⟩ := dory_block
  refine ⟨B,u,?_⟩
  intro ε h
  have a : Tendsto (fun m : ℕ => C/(m:ℝ)^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  have w := (wharf_loss_zero.const_mul B).add a
  rw [mul_zero,add_zero] at w
  obtain ⟨L,g⟩ := eventually_atTop.1 (w.eventually (gt_mem_nhds h))
  exact ⟨R+L,fun f p X x m n v q => (b f p X x m n (by omega) q).trans
    (add_le_add le_rfl (g m (by omega)).le)⟩

def DoryWindow (X : ℝ) :=
  ∃ (L : ℕ) (B : ℝ), 0 < B ∧ ∀ m ≥ L, m * X - wharfSum m m ≤ B

theorem dory_forward (p : DensityList f) (x : scale*f 1 ≤ X) (w : DoryWindow X) :
    WharfRate (fun n => |X-lakeLevel n|) := by
  obtain ⟨L,D,h,g⟩ := w
  obtain ⟨B,u,b⟩ := dory_future
  obtain ⟨R,r⟩ := b 1 zero_lt_one
  refine ⟨3*(L+R+1),6*(B*D+1),by positivity,?_⟩
  intro n v
  let m := n / 3
  have a : m ≥ L+R+1 := by unfold m;omega
  have q : (n:ℝ) ≤ 6*m := by exact_mod_cast (show n ≤ 6*m by unfold m;omega)
  have t := (r f p X x m n (by omega) (by unfold m;omega)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (g m (by omega)) u.le) le_rfl)
  exact (mul_le_mul_of_nonneg_right q (abs_nonneg _)).trans (by
    rw [mul_assoc];exact mul_le_mul_of_nonneg_left t (by norm_num))

end CollatzConjecture.Ceiling.AbsoluteLevelComparison

namespace CollatzConjecture.Ceiling.AbsoluteLevelComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast RareOctaveFlux SelectedLandingRates PositiveStopLaw PrefixLandingLaw PositiveStopTail FutureReciprocalLevels FirstExitPredecessors ParitySurvivors HarmonicResidues HarmonicParity SelectedEntryDomination LandingDelayComparison StoppingDateMargin
open Frontier (DensityList density_list)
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

lemma dory_reverse (h : WharfRate (fun n => |X-lakeLevel n|)) : DoryWindow X := by
  obtain ⟨L,B,u,b⟩ := h
  refine ⟨L+1,B,u,?_⟩
  intro m e
  have v : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have f (i : ℕ) (_ : i ∈ range m) : X - lakeLevel (i+m) ≤ B/m := by
    refine le_trans (le_abs_self _) (le_trans ?_ (div_le_div_of_nonneg_left u.le v
      (Nat.cast_le.mpr (show m ≤ i+m by omega))))
    exact (le_div_iff₀ (v.trans_le (Nat.cast_le.mpr (show m ≤ i+m by omega)))).mpr
      (by rw [mul_comm];exact b _ (by omega))
  have g := sum_le_sum f
  rw [sum_sub_distrib,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul,← wharfSum] at g
  exact g.trans_eq (by field_simp)

theorem dory_iff (p : DensityList f) (x : scale*f 1 ≤ X) :
    WharfRate (fun n => |X-lakeLevel n|) ↔ DoryWindow X :=
  ⟨dory_reverse,dory_forward p x⟩

/-- At the conjectured center both directions of the rate follow
from the one-sided pointwise bound alone. -/
theorem dory_absolute :
    WharfRate (fun n => |scale-lakeLevel n|) ↔ WharfRate (fun n => scale-lakeLevel n) := by
  obtain ⟨f,p⟩ := density_list
  have a : scale*f 1 ≤ scale := by
    have := mul_nonneg scale_pos.le (jetty_miss p)
    linarith only [this]
  exact (dory_iff p a).trans wharf_equivalence.symm

end CollatzConjecture.Ceiling.AbsoluteLevelComparison
