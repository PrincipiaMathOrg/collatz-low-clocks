import Collatz.Community.Ledger.ParentBinBalance
import Collatz.Community.Ledger.UniformSurvivalClock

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
# A single histogram of ordinary visits with repetitions

This proves (1) and the negative-part limit of n-ef0c40605b.
It also obtains the infinite-path term directly by a signed sum.
There is no need to identify the home basin in the finite experiment.

* Take every ordinary visit by starts 1,...,N in a central time
  window (a,b] on the clock of CommonSetClockLaw. Include repeats.
  With cut = False, take the entire prefix up to the upper date.
  Divide the count in each bin by N and feed ParentBinBalance.
* taffetas_table and taffetas_norm give convergence of the whole
  balance vector in sum norm. The scale factor is p^2 for p the
  standard normal mass of the window, or Phi(b) for the prefix.
* taffetas_iff and taffetas_full use only images of occupied bins.
  Omit 4, sum the absolute values and subtract the square at 8.
  The limit is p^2 times the full obstruction. taffetas_median gives
  the quarter factor for the median prefix and a diverging cutoff.
* taffetas_signed sums ALL outputs with their signs to obtain the
  infinite common-path mass scaled by p^2. taffetas_gates sums only
  the negative magnitudes away from 4 to obtain the scaled probability
  of a shared stem into a different cycle.

The asymptotic upper estimate is still open.
-/

namespace CollatzConjecture.Ceiling.RepeatedVisitHistogram
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ParentBinBalance CappedParentBalance CommonSetClockLaw UniformSurvivalClock HarmonicLevels HarmonicResidues HarmonicClockLaw FirstHitGaussian RayAccounting
open CommonOrbitPower hiding flag_yes flag_no flag_bounds
open InwardBalance (main_door)
open Frontier hiding flag
open Fork FirstExitPredecessors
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


lemma taffetas_past (h : 1 < N) (β : ℝ) : ∃ T : ℕ, β < noonPhase N T := by
  have t : 0 < noonTick N := div_pos (mul_pos (mul_pos (by norm_num) scale_pos)
    (Real.sqrt_pos_of_pos (div_pos scale_pos <| Real.log_pos (by exact_mod_cast h)))) noon_ln
  obtain ⟨i,u⟩ := exists_nat_gt ((β-noonPhase N 0)/noonTick N)
  refine ⟨0+i,?_⟩
  rw [noon_add]
  linarith [(div_lt_iff₀ t).mp u]

noncomputable def taffetasStop (N : ℕ) (β : ℝ) : ℕ :=
  if h : 1 < N then Nat.find (taffetas_past h β) else 0

/-- All visits, with repetitions. Set cut to False for the prefix. -/
noncomputable def taffetasDates (cut : Prop) (α β : ℝ) (N z x : ℕ) :=
  (range (taffetasStop N β)).filter (fun i =>
    collatzStep^[i] x = z ∧ noonPhase N i ≤ β ∧ (cut → α < noonPhase N i))

noncomputable def taffetasRow (cut : Prop) (α β : ℝ) (N z : ℕ) : ℝ :=
  (∑ x ∈ Icc 1 N, ((taffetasDates cut α β N z x).card:ℝ)) / N

variable {cut : Prop}

lemma taffetas_mem (h : 1 < N) :
    i ∈ taffetasDates cut α β N z x ↔
      collatzStep^[i] x = z ∧ noonPhase N i ≤ β ∧ (cut → α < noonPhase N i) := by
  rw [taffetasDates,mem_filter,mem_range]
  refine ⟨And.right,fun a => ⟨?_,a⟩⟩
  have d : β < noonPhase N (taffetasStop N β) := by
    rw [taffetasStop,dite_eq_left h]
    exact Nat.find_spec (taffetas_past h β)
  exact lt_of_not_ge fun r => d.not_ge ((noon_mono N r).trans a.2.1)

lemma taffetas_unique (p : ¬Cyclic z) (v : collatzStep^[i] x = z)
    (w : collatzStep^[j] x = z) : i = j := by
  have s : ∀ a b : ℕ, collatzStep^[a] x = z → collatzStep^[b] x = z → ¬ a < b := by
    intro a b f g h
    apply p
    refine ⟨b-a,by omega,?_⟩
    rw [← f,← Function.iterate_add_apply,Nat.sub_add_cancel h.le,g,f]
  exact le_antisymm (le_of_not_gt (s j i w v)) (le_of_not_gt (s i j v w))

end CollatzConjecture.Ceiling.RepeatedVisitHistogram

namespace CollatzConjecture.Ceiling.RepeatedVisitHistogram
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ParentBinBalance CappedParentBalance CommonSetClockLaw UniformSurvivalClock HarmonicLevels HarmonicResidues HarmonicClockLaw FirstHitGaussian RayAccounting
open CommonOrbitPower hiding flag_yes flag_no flag_bounds
open InwardBalance (main_door)
open Frontier hiding flag
open Fork FirstExitPredecessors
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


variable {cut : Prop}

lemma taffetas_exact (h : 1 < N) (p : ¬Cyclic z) (l : α ≤ β) (x : ℕ) :
    ((taffetasDates cut α β N z x).card:ℝ) =
      flag (NoonBy N β z x) - if cut then flag (NoonBy N α z x) else 0 := by
  by_cases v : NoonBy N β z x
  · rw [flag,ite_eq_left v]
    obtain ⟨i,r,b⟩ := v
    have d : NoonBy N α z x ↔ noonPhase N i ≤ α := by
      refine ⟨?_,fun a => ⟨i,r,a⟩⟩
      rintro ⟨j,s,a⟩
      rwa [taffetas_unique p r s]
    have w : taffetasDates cut α β N z x =
        if cut → α < noonPhase N i then {i} else ∅ := by
      ext k
      rw [taffetas_mem h]
      by_cases e : k = i
      · subst k
        split <;> simp_all
      have g : collatzStep^[k] x ≠ z := fun a => e (taffetas_unique p a r)
      split <;> simp [e,g]
    rw [w,d]
    by_cases c : cut <;> by_cases q : noonPhase N i ≤ α <;> simp [c,q,flag,← not_le]
  have w : taffetasDates cut α β N z x = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun i a => ?_
    obtain ⟨r,b,_⟩ := (taffetas_mem h).mp a
    exact v ⟨i,r,b⟩
  have a : ¬NoonBy N α z x := by rintro ⟨i,q,b⟩; exact v ⟨i,q,b.trans l⟩
  simp [w,flag,v,a]

theorem taffetas_row (cut : Prop) (l : α ≤ β) (N : ℕ) :
    ChantillyRow N (taffetasRow cut α β N) where
  nn := fun u => by unfold taffetasRow; positivity
  transient := by
    intro u v
    rw [taffetasRow,chantilly_raw,total]
    refine div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity)
    intro x _
    by_cases h : 1 < N
    · rw [taffetas_exact h v l]
      refine (sub_le_self _ ?_).trans ?_
      · split
        · exact (flag_bounds _).1
        exact le_rfl
      by_cases s : NoonBy N β u x
      · simp [flag,s,noon_reach s]
      simp only [flag,ite_eq_right s]
      split <;> norm_num
    simp only [taffetasDates,taffetasStop,dite_eq_right h,range_zero,filter_empty,card_empty,
      Nat.cast_zero]
    exact (flag_bounds _).1

end CollatzConjecture.Ceiling.RepeatedVisitHistogram

namespace CollatzConjecture.Ceiling.RepeatedVisitHistogram
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ParentBinBalance CappedParentBalance CommonSetClockLaw UniformSurvivalClock HarmonicLevels HarmonicResidues HarmonicClockLaw FirstHitGaussian RayAccounting
open CommonOrbitPower hiding flag_yes flag_no flag_bounds
open InwardBalance (main_door)
open Frontier hiding flag
open Fork FirstExitPredecessors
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


noncomputable def taffetasMass (cut : Prop) (α β : ℝ) :=
  harborPhi β - if cut then harborPhi α else 0

lemma taffetas_fixed (p : DensityList f) (cut : Prop) (l : α ≤ β) (v : ¬Cyclic z) :
    Tendsto (fun N => taffetasRow cut α β N z) atTop (𝓝 (taffetasMass cut α β * f z)) := by
  have t := noon_all p z β
  have u := noon_all p z α
  unfold taffetasMass
  by_cases c : cut
  · rw [ite_eq_left c,mul_comm,mul_sub]
    refine (t.sub u).congr' ?_
    filter_upwards [eventually_gt_atTop 1] with N h
    simp only [taffetasRow,taffetas_exact (cut:=cut) h v l,ite_eq_left c,sum_sub_distrib,
      sub_div,noonShare,← total_norm,total]
  rw [ite_eq_right c,sub_zero,mul_comm]
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with N h
  simp only [taffetasRow,taffetas_exact (cut:=cut) h v l,ite_eq_right c,sub_zero,
    noonShare,← total_norm,total]

/-- At each positive-mass periodic site this is enough to produce
any prescribed number of laps from each sufficiently early arrival. -/
lemma taffetas_laps (h : 1 < N) (d : 0 < k)
    (u : ∀ i j : ℕ, j ≤ i+k*m → noonPhase N j ≤ noonPhase N i + (β-α))
    (v : Function.IsPeriodicPt collatzStep k z) (cut : Prop)
    (w : NoonBy N α z x) :
    m ≤ (taffetasDates cut α β N z x).card := by
  obtain ⟨i,r,b⟩ := w
  have g : ∃ q : ℕ, α < noonPhase N (i+k*q) := by
    obtain ⟨T,n⟩ := taffetas_past h α
    exact ⟨T,n.trans_le (noon_mono N (by have := Nat.le_mul_of_pos_left T d; omega))⟩
  let j := Nat.find g - 1
  have a : α < noonPhase N (i+k*(Nat.find g)) := Nat.find_spec g
  have f : Nat.find g ≠ 0 := by
    intro e
    rw [e,mul_zero,add_zero] at a
    exact a.not_ge b
  have o : j+1 = Nat.find g := by unfold j;omega
  have c : noonPhase N (i+k*j) ≤ α :=
    le_of_not_gt (Nat.find_min g (show j < Nat.find g by omega))
  rw [← card_range m]
  refine card_le_card_of_injOn (fun q => i+k*(j+1+q)) ?_ ?_
  · intro q s
    have e := mem_range.mp s
    apply (taffetas_mem h).mpr
    refine ⟨?_,?_,fun _ => ?_⟩
    · change collatzStep^[i+k*(j+1+q)] x = z
      rw [Nat.add_comm i,Function.iterate_add_apply,r]
      exact v.mul_const _
    · have p : i+k*(j+1+q) ≤ i+k*j+k*m := by
        rw [Nat.add_assoc i,← Nat.mul_add]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left k (by omega)) i
      exact (u _ _ p).trans (by linarith)
    exact a.trans_le (noon_mono N (Nat.add_le_add_left
      (Nat.mul_le_mul_left k (by omega)) i))
  intro a _ b _ e
  exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left d (Nat.add_left_cancel e))

end CollatzConjecture.Ceiling.RepeatedVisitHistogram

namespace CollatzConjecture.Ceiling.RepeatedVisitHistogram
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ParentBinBalance CappedParentBalance CommonSetClockLaw UniformSurvivalClock HarmonicLevels HarmonicResidues HarmonicClockLaw FirstHitGaussian RayAccounting
open CommonOrbitPower hiding flag_yes flag_no flag_bounds
open InwardBalance (main_door)
open Frontier hiding flag
open Fork FirstExitPredecessors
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


lemma taffetas_many (cut : Prop) (l : α < β) (c : Cyclic z) (m : ℕ) :
    ∀ᶠ N in atTop, (m:ℝ) * noonShare z α N ≤ taffetasRow cut α β N z := by
  obtain ⟨k,d,v⟩ := c
  filter_upwards [eventually_gt_atTop 1,noon_shift (k*m) (sub_pos.mpr l)] with N h u
  rw [noonShare,← total_norm,total,taffetasRow,← mul_div_assoc,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity)
  intro x _
  by_cases b : NoonBy N α z x
  · rw [flag,ite_eq_left b,mul_one]
    exact_mod_cast taffetas_laps h d u v cut b
  rw [flag,ite_eq_right b,mul_zero]
  positivity

theorem taffetas_infinite (p : DensityList f) (cut : Prop) (l : α < β)
    (u : 0 < harborPhi α) (c : Cyclic z) (d : 0 < f z) :
    Tendsto (fun N => taffetasRow cut α β N z) atTop atTop := by
  have r := mul_pos d u
  apply tendsto_atTop.mpr
  intro X
  obtain ⟨m,e⟩ := exists_nat_gt (X/(f z * harborPhi α))
  have b := ((noon_all p z α).const_mul (m:ℝ)).eventually
    (lt_mem_nhds ((div_lt_iff₀ r).mp e))
  filter_upwards [b,taffetas_many cut l c m] with N h i
  exact h.le.trans i

theorem taffetas_table_aux (p : DensityList f) (cut : Prop) (l : α < β)
    (u : 0 < harborPhi α) :
    ChantillyTable f (taffetasMass cut α β) (taffetasRow cut α β) where
  row := taffetas_row cut l.le
  fixed := fun _ h => taffetas_fixed p cut l.le h
  lap := fun _ c h => (taffetas_infinite p cut l u c h).eventually (eventually_gt_atTop 1)

end CollatzConjecture.Ceiling.RepeatedVisitHistogram

namespace CollatzConjecture.Ceiling.RepeatedVisitHistogram
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ParentBinBalance CappedParentBalance CommonSetClockLaw UniformSurvivalClock HarmonicLevels HarmonicResidues HarmonicClockLaw FirstHitGaussian RayAccounting
open CommonOrbitPower hiding flag_yes flag_no flag_bounds
open InwardBalance (main_door)
open Frontier hiding flag
open Fork FirstExitPredecessors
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


open MeasureTheory ProbabilityTheory

variable {μ : (Set ℕ → Prop) → ℝ} {M₀ : ℕ → ℕ}

theorem taffetas_pos (cut : Prop) (l : α < β) : 0 < taffetasMass cut α β := by
  by_cases c : cut
  · rw [taffetasMass,ite_eq_left c]
    have r : Set.Iic β \ Set.Iic α = Set.Ioc α β := by
      ext x
      simp only [Set.mem_sdiff,Set.mem_Iic,Set.mem_Ioc,not_le,and_comm]
    have g := gauge_nonzero (s:=Set.Ioc α β)
      (by rw [Real.volume_Ioc]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr l)).ne')
    rw [← r,measureReal_sdiff (Set.Iic_subset_Iic.mpr l.le) measurableSet_Iic] at g
    exact g
  rw [taffetasMass,ite_eq_right c,sub_zero]
  exact (gauge_strict β).1

theorem taffetas_table (p : DensityList f) (cut : Prop) (l : α < β) :
    ChantillyTable f (taffetasMass cut α β) (taffetasRow cut α β) :=
  taffetas_table_aux p cut l (gauge_strict _).1

theorem taffetas_norm (p : DensityList f) (cut : Prop) (l : α < β) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ S : Finset ℕ,
      ∑ z ∈ S, |chantillyBin (taffetasRow cut α β N) z -
        taffetasMass cut α β ^ 2 * targetBalance f z| ≤ ε :=
  chantilly_norm p (taffetas_table p cut l) e

theorem taffetas_limit (w : CommonLaw μ) (cut : Prop) (l : α < β)
    (b : Tendsto M₀ atTop atTop) :
    Tendsto (fun N => chantillyScore (M₀ N) (taffetasRow cut α β N)) atTop
      (𝓝 (taffetasMass cut α β ^ 2 * obstruction μ)) := by
  obtain ⟨f,p⟩ := density_list
  exact chantilly_limit p w (taffetas_table p cut l) b

theorem taffetas_median (w : CommonLaw μ) (b : Tendsto M₀ atTop atTop) :
    Tendsto (fun N => chantillyScore (M₀ N) (taffetasRow False (-1) 0 N)) atTop
      (𝓝 (obstruction μ / 4)) := by
  have t := taffetas_limit w False (by norm_num : (-1:ℝ) < 0) b
  rw [taffetasMass,ite_eq_right id,sub_zero,harbor_half] at t
  convert t using 2
  ring

theorem taffetas_test (cut : Prop) (l : α < β) (b : Tendsto M₀ atTop atTop) :
    (∀ ε : ℝ, 0 < ε → ∀ N, ∃ n ≥ N,
      chantillyScore (M₀ n) (taffetasRow cut α β n) < ε) ↔
      ∀ x : ℕ, 0 < x → ∃ j, collatzStep^[j] x = 1 := by
  obtain ⟨f,p⟩ := density_list
  exact chantilly_test p (taffetas_table p cut l) (taffetas_pos cut l).ne' b

end CollatzConjecture.Ceiling.RepeatedVisitHistogram

namespace CollatzConjecture.Ceiling.RepeatedVisitHistogram
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ParentBinBalance CappedParentBalance CommonSetClockLaw UniformSurvivalClock HarmonicLevels HarmonicResidues HarmonicClockLaw FirstHitGaussian RayAccounting
open CommonOrbitPower hiding flag_yes flag_no flag_bounds
open InwardBalance (main_door)
open Frontier hiding flag
open Fork FirstExitPredecessors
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


/-- Only image sites of occupied bins are needed, computed by one
additional ordinary step from each observation in the window. -/
noncomputable def taffetasSites (cut : Prop) (α β : ℝ) (N : ℕ) :=
  (Icc 1 N).biUnion fun x =>
    ((range (taffetasStop N β)).filter (fun i =>
       noonPhase N i ≤ β ∧ (cut → α < noonPhase N i))).image
      (fun i => collatzStep (collatzStep^[i] x))

variable {cut : Prop}

lemma taffetas_zero (s : z ∉ taffetasSites cut α β N) (m : u ∈ parents (2*z) z) :
    taffetasRow cut α β N u = 0 := by
  rw [taffetasRow,sum_eq_zero,zero_div]
  intro x r
  have a : taffetasDates cut α β N u x = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun i q => ?_
    obtain ⟨k,v,f⟩ := mem_filter.mp q
    apply s
    exact mem_biUnion.mpr ⟨x,r,mem_image.mpr
      ⟨i,mem_filter.mpr ⟨k,f⟩,by rw [v]; exact loom_par.mp m⟩⟩
  rw [a,card_empty,Nat.cast_zero]

lemma taffetas_skip (s : z ∉ taffetasSites cut α β N) :
    chantillyBin (taffetasRow cut α β N) z = 0 := by
  let F := taffetasRow cut α β N
  have u : ∀ a ∈ parents (2*z) z, F a = 0 := fun _ m => taffetas_zero s m
  have a : ∀ a ∈ parents (2*z) z, F a ≤ 1 :=
    fun a m => (u a m).trans_le (by norm_num)
  rw [chantillyBin,ite_eq_left a,sum_eq_zero u,
    sum_eq_zero (fun t m => show F t ^ 2 = 0 by rw [u _ m];norm_num)]
  norm_num

noncomputable def taffetasTop (cut : Prop) (α β : ℝ) (N : ℕ) :=
  N + (taffetasSites cut α β N).sup id

lemma taffetas_top (cut : Prop) (α β : ℝ) :
    Tendsto (taffetasTop cut α β) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_add_right n _) tendsto_id

lemma taffetas_subset (cut : Prop) (α β : ℝ) (N : ℕ) :
    taffetasSites cut α β N ⊆ range (taffetasTop cut α β N + 1) := by
  intro i m
  rw [mem_range,Nat.lt_succ_iff]
  exact (le_sup (f:=id) m).trans (Nat.le_add_left _ _)

end CollatzConjecture.Ceiling.RepeatedVisitHistogram

namespace CollatzConjecture.Ceiling.RepeatedVisitHistogram
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ParentBinBalance CappedParentBalance CommonSetClockLaw UniformSurvivalClock HarmonicLevels HarmonicResidues HarmonicClockLaw FirstHitGaussian RayAccounting
open CommonOrbitPower hiding flag_yes flag_no flag_bounds
open InwardBalance (main_door)
open Frontier hiding flag
open Fork FirstExitPredecessors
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


variable {μ : (Set ℕ → Prop) → ℝ} {M₀ : ℕ → ℕ}

noncomputable def taffetasScore (cut : Prop) (α β : ℝ) (N : ℕ) :=
  (∑ z ∈ (taffetasSites cut α β N).erase 4, |chantillyBin (taffetasRow cut α β N) z|) -
    taffetasRow cut α β N 8 ^ 2

noncomputable def taffetasSigned (cut : Prop) (α β : ℝ) (N : ℕ) :=
  ∑ z ∈ taffetasSites cut α β N, chantillyBin (taffetasRow cut α β N) z

lemma taffetas_eq (cut : Prop) (α β : ℝ) (N : ℕ) :
    taffetasScore cut α β N =
      chantillyScore (taffetasTop cut α β N) (taffetasRow cut α β N) := by
  unfold taffetasScore chantillyScore
  congr 1
  refine sum_subset (erase_subset_erase 4 (taffetas_subset cut α β N)) ?_
  intro z a u
  rw [taffetas_skip (show z ∉ taffetasSites cut α β N from
    fun s => u (mem_erase.mpr ⟨(mem_erase.mp a).1,s⟩)),abs_zero]

theorem taffetas_full (w : CommonLaw μ) (cut : Prop) (l : α < β) :
    Tendsto (taffetasScore cut α β) atTop
      (𝓝 (taffetasMass cut α β ^ 2 * obstruction μ)) :=
  (taffetas_limit w cut l (taffetas_top cut α β)).congr (fun N => (taffetas_eq cut α β N).symm)

theorem taffetas_iff (cut : Prop) (l : α < β) :
    (∀ ε : ℝ, 0 < ε → ∀ N, ∃ n ≥ N, taffetasScore cut α β n < ε) ↔
      ∀ x : ℕ, 0 < x → ∃ j, collatzStep^[j] x = 1 := by
  simp only [taffetas_eq]
  exact taffetas_test cut l (taffetas_top cut α β)

theorem taffetas_signed (w : CommonLaw μ) (cut : Prop) (l : α < β) :
    Tendsto (taffetasSigned cut α β) atTop
      (𝓝 (taffetasMass cut α β ^ 2 * μ Set.Infinite)) := by
  obtain ⟨f,p⟩ := density_list
  have t := ((signed_limit p w).comp (taffetas_top cut α β)).const_mul (taffetasMass cut α β ^ 2)
  rw [Metric.tendsto_nhds]
  intro ε e
  filter_upwards [taffetas_norm p cut l (half_pos e),
    (Metric.tendsto_nhds.mp t) _ (half_pos e)] with N h b
  rw [Real.dist_eq] at b ⊢
  refine (abs_sub_le _ _ _).trans_lt ((add_lt_add_of_le_of_lt ?_ b).trans_eq (add_halves ε))
  dsimp only [taffetasSigned,Function.comp_apply,signedHead]
  rw [sum_subset (taffetas_subset cut α β N) (fun _ _ a => taffetas_skip a),
    mul_sum,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans (h _)

end CollatzConjecture.Ceiling.RepeatedVisitHistogram

namespace CollatzConjecture.Ceiling.RepeatedVisitHistogram
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ParentBinBalance CappedParentBalance CommonSetClockLaw UniformSurvivalClock HarmonicLevels HarmonicResidues HarmonicClockLaw FirstHitGaussian RayAccounting
open CommonOrbitPower hiding flag_yes flag_no flag_bounds
open InwardBalance (main_door)
open Frontier hiding flag
open Fork FirstExitPredecessors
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

noncomputable def taffetasGates (cut : Prop) (α β : ℝ) (N : ℕ) :=
  ∑ z ∈ (taffetasSites cut α β N).erase 4, max (-chantillyBin (taffetasRow cut α β N) z) 0

lemma taffetas_max (X : ℝ) : max (-X) 0 = (|X| - X)/2 := by
  rcases le_total 0 X with p|p
  · rw [max_eq_right (neg_nonpos.mpr p),abs_of_nonneg p];ring
  rw [max_eq_left (neg_nonneg.mpr p),abs_of_nonpos p];ring

lemma taffetas_split (cut : Prop) (α β : ℝ) (N : ℕ) :
    taffetasGates cut α β N =
      (taffetasScore cut α β N - taffetasSigned cut α β N +
        (taffetasRow cut α β N 8 ^ 2 + chantillyBin (taffetasRow cut α β N) 4))/2 := by
  let S := taffetasSites cut α β N
  let F := chantillyBin (taffetasRow cut α β N)
  have e : ∑ z ∈ S.erase 4, F z = (∑ z ∈ S, F z) - F 4 := by
    by_cases q : 4 ∈ S
    · exact sum_erase_eq_sub q
    rw [erase_eq_of_notMem q,show F 4 = 0 from taffetas_skip q,sub_zero]
  unfold taffetasGates taffetasScore taffetasSigned
  simp only [taffetas_max,← sum_div,sum_sub_distrib]
  dsimp only [S,F] at e
  rw [e]
  ring

lemma taffetas_home (cut : Prop) (l : α < β) :
    Tendsto (fun N => taffetasRow cut α β N 8 ^ 2 + chantillyBin (taffetasRow cut α β N) 4)
      atTop (𝓝 0) := by
  obtain ⟨f,p⟩ := density_list
  have t := taffetas_table p cut l
  have d := ((t.fixed 8 main_door.1).pow 2).add (chantilly_point p t 4)
  have a : targetBalance f 4 = -f 8 ^ 2 := tendsto_nhds_unique (balance_limit p 4)
    (((p 8).pow 2).neg.congr fun N => (reference N).symm)
  rw [a,mul_neg,mul_pow,add_neg_cancel] at d
  exact d

theorem taffetas_gates (w : CommonLaw μ) (cut : Prop) (l : α < β) :
    Tendsto (taffetasGates cut α β) atTop
      (𝓝 (taffetasMass cut α β ^ 2 * μ OtherFork)) := by
  have v := (((taffetas_full w cut l).sub (taffetas_signed w cut l)).add
    (taffetas_home cut l)).div_const (2:ℝ)
  rw [obstruction,show ∀ a b c : ℝ, (a*(b+2*c)-a*b+0)/2 = a*c from by intros;ring] at v
  exact v.congr fun N => (taffetas_split cut α β N).symm

end CollatzConjecture.Ceiling.RepeatedVisitHistogram
