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
# Any split of one time budget recovers the missing mass

Write V(N,i) for the fraction of starts from 16 through N staying
above 15 from date zero through shortcut date i. Let L be the largest
integer satisfying 4^L <= N^4 * 3^L.

* fold_uniform. V(N,i)+V(N,j)-1 tends to 1-b_1 uniformly over
  i+j=L. The split may be picked after looking at the sample.
  The normal distribution disappears by reflection.
* fold_lower. For all i+j <= L the same quantity is at least
  1-b_1-o(1). The opposite inequality holds for all i+j >= L.
* fold_midpoint. At h maximal with 4^h <= N^2 * 3^h,
  twice V(N,h) minus one tends to 1-b_1.
* fold_sufficient, fold_exact. A Boolean finite test of the two
  survivor counts, at arbitrarily large samples for each list K,
  suffices for the signed parent inequality. No normal table is
  needed to run it. The qualifying samples are not proved to exist.
* fold_half, fold_single. In particular any split within the budget
  with the two surviving counts summing to at most N-15, at
  arbitrarily large N, implies Collatz. One midpoint census suffices
  if at most half the starts survive there. The strict positive gap
  in the other direction under a permanent deficit is fold_gap.

The only timing input is UniformSurvivalClock. The final implication
uses the community target test and the finite landing margin.
-/

namespace CollatzConjecture.Ceiling.MirroredSurvivalCounts
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork UniformSurvivalClock FirstHitGaussian UnweightedSurvivalTransfer
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (one_pos prob_le branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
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
open scoped ENNReal NNReal

lemma fold_phi (a : ℝ) : harborPhi a + harborPhi (-a) = 1 := by
  let μ := gaussianReal 0 1
  have v : μ {a} = 0 := gaussianReal_absolutelyContinuous 0
    (by norm_num : (1:ℝ≥0) ≠ 0) (measure_singleton _)
  have f : μ (Set.Iic (-a)) = μ (Set.Ici a) := by
    have e : μ.map (fun x => -x) = μ := by
      unfold μ
      rw [gaussianReal_map_neg,neg_zero]
    have w : (fun x : ℝ => -x) ⁻¹' Set.Iic (-a) = Set.Ici a := by ext;simp
    calc
      _ = (μ.map (fun x => -x)) (Set.Iic (-a)) := by rw [e]
      _ = _ := by rw [Measure.map_apply (by fun_prop) measurableSet_Iic,w]
  have z := probReal_add_probReal_compl (μ:=μ) (s:=Set.Iic a) measurableSet_Iic
  rw [Set.compl_Iic,Measure.real,Measure.real,measure_congr (Ioi_ae_eq_Ici' v),← f] at z
  exact z

/-- Only powers of integers occur in the time budget. -/
def FoldBudget (N t : ℕ) := 4^t ≤ (N^2)^2 * 3^t

lemma fold_allowed (l : 0 < N) (t : ℕ) :
    FoldBudget N t ↔ scale*t ≤ 2*Real.log N := by
  rw [FoldBudget,harbor_date (by positivity : 0 < N^2)]
  push_cast
  rw [Real.log_pow]
  norm_num

def FoldPair (N i j : ℕ) := FoldBudget N (i+j) ∧ ¬ FoldBudget N (i+j+1)

end CollatzConjecture.Ceiling.MirroredSurvivalCounts

namespace CollatzConjecture.Ceiling.MirroredSurvivalCounts
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork UniformSurvivalClock FirstHitGaussian UnweightedSurvivalTransfer
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (one_pos prob_le branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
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
lemma fold_phase (v : 1 < N) (i j : ℕ) :
    FoldBudget N (i+j) ↔ gaugeDate N j ≤ -gaugeDate N i := by
  have t := Real.log_pos (by exact_mod_cast v : (1:ℝ) < N)
  have w : 0 < harborRoot (Real.log N) := Real.sqrt_pos.mpr (div_pos scale_pos t)
  have b : 0 < Real.log 3/2 := half_pos (Real.log_pos (by norm_num))
  rw [fold_allowed (by omega),gaugeDate,gaugeDate,harborTime,harborTime,← neg_div,
    div_le_div_iff_of_pos_right b,← neg_mul,mul_le_mul_iff_left₀ w,Nat.cast_add]
  constructor <;> intro h <;> linarith only [h]

noncomputable def foldRead (N i j : ℕ) := bankRaw N i + bankRaw N j - 1

/-- A one-sided test may leave any amount of budget unused. -/
theorem fold_lower (p : DensityList f) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ i j, FoldBudget N (i+j) →
      1 - f 1 - ε ≤ foldRead N i j := by
  filter_upwards [eventually_gt_atTop 1,gauge_survival p (half_pos e)] with N l a
  intro i j h
  have t := mul_le_mul_of_nonneg_left (gauge_mono ((fold_phase l i j).mp h)) (one_pos p).le
  have w := congrArg (fun r : ℝ => f 1 * r) (fold_phi (gaugeDate N i))
  rw [foldRead]
  linarith only [t,w,(abs_le.mp (a i)).1,(abs_le.mp (a j)).1]

end CollatzConjecture.Ceiling.MirroredSurvivalCounts

namespace CollatzConjecture.Ceiling.MirroredSurvivalCounts
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork UniformSurvivalClock FirstHitGaussian UnweightedSurvivalTransfer
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (one_pos prob_le branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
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
/-- The upper side works even if the total budget is exceeded. -/
theorem fold_upper (p : DensityList f) (H : ℕ) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ i j, ¬ FoldBudget N (i+j+H) →
      foldRead N i j ≤ 1 - f 1 + ε := by
  have b : 0 < ε/3 := by positivity
  filter_upwards [eventually_gt_atTop 1,gauge_survival p b,
    gauge_shift (gauge_lag H) (one_pos p).le b] with N l a r
  intro i j h
  rw [Nat.add_assoc,fold_phase l] at h
  have t := mul_le_mul_of_nonneg_left (gauge_mono (le_of_not_ge h)) (one_pos p).le
  have q := (abs_le.mp (r (gaugeDate N j))).2
  rw [← gauge_add] at q
  have w := congrArg (fun r : ℝ => f 1 * r) (fold_phi (gaugeDate N i))
  rw [foldRead]
  linarith only [t,w,q,(abs_le.mp (a i)).2,(abs_le.mp (a j)).2]

/-- Every split, including the worst or the best in the same data. -/
theorem fold_uniform (p : DensityList f) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ i j, FoldPair N i j →
      |foldRead N i j - (1 - f 1)| ≤ ε := by
  filter_upwards [fold_lower p e,fold_upper p 1 e] with N l r
  intro i j h
  rw [abs_le]
  constructor <;> linarith only [l i j h.1,r i j h.2]

end CollatzConjecture.Ceiling.MirroredSurvivalCounts

namespace CollatzConjecture.Ceiling.MirroredSurvivalCounts
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork UniformSurvivalClock FirstHitGaussian UnweightedSurvivalTransfer
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (one_pos prob_le branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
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
/-- The fixed point has an integer-only characterization. -/
def FoldCenter (N h : ℕ) := 4^h ≤ N^2*3^h ∧ ¬ 4^(h+1) ≤ N^2*3^(h+1)

lemma fold_center_iff (p : 0 < N) : FoldCenter N k ↔ k = ⌊Real.log N / scale⌋₊ := by
  have t := Real.log_nonneg (by exact_mod_cast p : (1:ℝ) ≤ N)
  rw [FoldCenter,harbor_date p,harbor_date p,not_le,eq_comm,Nat.floor_eq_iff (div_nonneg t scale_pos.le),
    le_div_iff₀' scale_pos,div_lt_iff₀' scale_pos,Nat.cast_succ]

lemma fold_fixed (p : 0 < N) (d : FoldCenter N k) :
    FoldBudget N (k+k) ∧ ¬FoldBudget N (k+k+2) := by
  rw [FoldCenter,harbor_date p,harbor_date p,not_le,Nat.cast_succ] at d
  rw [fold_allowed p,fold_allowed p,not_le]
  push_cast
  constructor <;> linarith only [d.1,d.2]

theorem fold_midpoint (p : DensityList f) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ k, FoldCenter N k →
      |(2 * bankRaw N k - 1) - (1 - f 1)| ≤ ε := by
  filter_upwards [eventually_gt_atTop 0,fold_lower p e,fold_upper p 2 e] with N l a r
  intro k d
  obtain ⟨i,j⟩ := fold_fixed l d
  specialize a k k i
  specialize r k k j
  rw [foldRead] at a r
  rw [abs_le]
  constructor <;> linarith only [a,r]

end CollatzConjecture.Ceiling.MirroredSurvivalCounts

namespace CollatzConjecture.Ceiling.MirroredSurvivalCounts
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork UniformSurvivalClock FirstHitGaussian UnweightedSurvivalTransfer
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (one_pos prob_le branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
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
/-- A fixed violation forces a uniform lower bound for all splits
within the budget, even selected after looking at the sample. -/
theorem fold_failure (p : DensityList f) (k : 16 ≤ K) (z : 0 < targetExcess K f) :
    ∀ᶠ N in atTop, ∀ i j, FoldBudget N (i+j) →
      1 < 2 * branches K * foldRead N i j ^ 2 := by
  let m := (2:ℝ) * branches K
  have g : 1 < m * (1-f 1)^2 :=
    lt_of_not_ge fun r => z.not_ge (certified_by_density p k r)
  have a : 0 < 1-f 1 := by
    have q : f 1 ≤ 1 := le_of_tendsto' (gauge_home p) fun N => prob_le N _
    exact (sub_nonneg.mpr q).lt_of_ne (by intro h;rw [← h] at g;norm_num at g)
  have t : Tendsto (fun u : ℝ => m*u^2) (𝓝[<] (1-f 1)) (𝓝 (m*(1-f 1)^2)) :=
    (continuous_const.mul (continuous_id.pow 2)).continuousWithinAt
  have v : ∀ᶠ u in 𝓝[<] (1-f 1), u < 1-f 1 := self_mem_nhdsWithin
  have r : ∀ᶠ u in 𝓝[<] (1-f 1), 0 < u := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds a)
  obtain ⟨u,b,c,d⟩ := (v.and (r.and (t.eventually (lt_mem_nhds g)))).exists
  filter_upwards [fold_lower p (sub_pos.mpr b)] with N h
  intro i j w
  have l := h _ _ w
  rw [sub_sub_cancel] at l
  exact lt_of_lt_of_le d (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ c.le l 2)
    (show 0 ≤ m by unfold m;positivity))

theorem fold_sign (p : DensityList f) (k : 16 ≤ K)
    (w : ∀ L : ℕ, ∃ N ≥ L, ∃ i j, FoldBudget N (i+j) ∧
        2 * branches K * foldRead N i j ^ 2 ≤ 1) :
    targetExcess K f ≤ 0 := by
  by_contra! h
  obtain ⟨L,v⟩ := eventually_atTop.mp (fold_failure p k h)
  obtain ⟨N,l,i,j,b,c⟩ := w L
  exact c.not_gt (v N l i j b)

end CollatzConjecture.Ceiling.MirroredSurvivalCounts

namespace CollatzConjecture.Ceiling.MirroredSurvivalCounts
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork UniformSurvivalClock FirstHitGaussian UnweightedSurvivalTransfer
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (one_pos prob_le branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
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
/-- No real arithmetic or asymptotic densities in the finite test. -/
def foldStays : ℕ → ℕ → Bool
  | 0, x => decide (15 < x)
  | n+1, x => decide (15 < x) && foldStays n (T x)

lemma fold_stays (n x : ℕ) : foldStays n x = true ↔ BankSafe n x := by
  induction n generalizing x with
  | zero => simp [foldStays,BankSafe]
  | succ n ih =>
    rw [foldStays,Bool.and_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro ⟨p,h⟩ (_|i) l
      · exact p
      rw [Function.iterate_succ_apply]
      exact h i (by omega)
    intro h
    exact ⟨h 0 (Nat.zero_le _),fun i l => by
      rw [← Function.iterate_succ_apply]
      exact h _ (by omega)⟩

def foldCount (N i : ℕ) := ((Icc 16 N).filter (fun x => foldStays i x = true)).card

lemma fold_count (N i : ℕ) : foldCount N i = ((Icc 16 N).filter (BankSafe i)).card :=
  congrArg Finset.card (filter_congr (fun _ _ => fold_stays ..))

def FoldCheck (K N i j : ℕ) :=
  FoldBudget N (i+j) ∧
  (2 * (branches K : ℤ)) * ((foldCount N i : ℤ) + foldCount N j - ((N:ℤ)-15))^2 ≤
    ((N:ℤ)-15)^2

lemma fold_diff (v : 15 < N) (i j : ℕ) :
    foldRead N i j = ((foldCount N i:ℝ) + foldCount N j - (N-15:ℝ))/(N-15) := by
  have b : (N:ℝ)-15 ≠ 0 := (sub_pos.mpr (by exact_mod_cast v)).ne'
  rw [foldRead,sub_div,div_self b,add_div,fold_count,fold_count]
  rfl

lemma fold_check (v : 15 < N) (K i j : ℕ) :
    FoldCheck K N i j ↔ FoldBudget N (i+j) ∧ 2 * branches K * foldRead N i j ^ 2 ≤ 1 := by
  have a : (15:ℝ) < N := by exact_mod_cast v
  have b := sub_pos.mpr a
  rw [FoldCheck,fold_diff v,div_pow,← mul_div_assoc,div_le_one (by positivity)]
  apply and_congr_right
  intro _
  norm_cast

end CollatzConjecture.Ceiling.MirroredSurvivalCounts

namespace CollatzConjecture.Ceiling.MirroredSurvivalCounts
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork UniformSurvivalClock FirstHitGaussian UnweightedSurvivalTransfer
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (one_pos prob_le branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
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
/-- Boolean form uses one shortcut step at a time. -/
def foldPass (K N i j : ℕ) : Bool :=
  decide (4^(i+j) ≤ (N^2)^2 * 3^(i+j)) &&
    decide ((2 * (branches K : ℤ)) * ((foldCount N i : ℤ) + foldCount N j - ((N:ℤ)-15))^2 ≤
      ((N:ℤ)-15)^2)

lemma fold_pass (K N i j : ℕ) : foldPass K N i j = true ↔ FoldCheck K N i j := by
  simp only [foldPass,Bool.and_eq_true,decide_eq_true_eq,FoldCheck,FoldBudget]

theorem fold_sufficient (p : DensityList f) (k : 16 ≤ K)
    (w : ∀ L : ℕ, ∃ N ≥ L, ∃ i j, foldPass K N i j = true) :
    targetExcess K f ≤ 0 := by
  apply fold_sign p k
  intro L
  obtain ⟨N,l,i,j,v⟩ := w (max L 16)
  exact ⟨N,by omega,i,j,(fold_check (by omega : 15 < N) ..).mp ((fold_pass ..).mp v)⟩

noncomputable def foldMid (N : ℕ) := ⌊Real.log N / scale⌋₊

theorem fold_mid_limit (p : DensityList f) :
    Tendsto (fun N => foldRead N (foldMid N) (foldMid N)) atTop (𝓝 (1 - f 1)) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  filter_upwards [eventually_gt_atTop 0,fold_midpoint p (half_pos e)] with N l a
  rw [Real.dist_eq,foldRead,← two_mul]
  exact (a _ ((fold_center_iff l).mpr rfl)).trans_lt (half_lt_self e)

theorem fold_eventual (p : DensityList f) (g : f 1 = 1) (K : ℕ) :
    ∀ᶠ N in atTop, foldPass K N (foldMid N) (foldMid N) = true := by
  have t := ((fold_mid_limit p).pow 2).const_mul (2 * (branches K:ℝ))
  rw [g,sub_self,show (0:ℝ)^2=0 by norm_num,mul_zero] at t
  filter_upwards [eventually_gt_atTop 15,t.eventually (gt_mem_nhds zero_lt_one)] with N l a
  rw [fold_pass,fold_check l]
  have z : 0 < N := by omega
  exact ⟨(fold_fixed z ((fold_center_iff z).mpr rfl)).1,le_of_lt a⟩

/-- All sample sizes and both dates may be chosen separately for
each finite list. The existence of such samples is still open. -/
theorem fold_exact :
    (∀ K : ℕ, 16 ≤ K → ∀ L : ℕ, ∃ N ≥ L, ∃ i j, foldPass K N i j = true) ↔
      ∀ x : ℕ, 0 < x → ∃ t : ℕ, collatzStep^[t] x = 1 := by
  obtain ⟨f,p⟩ := density_list
  constructor
  · intro h
    apply (target_test p).mp
    intro K
    have e : 16 ≤ max K 16 := le_max_right ..
    exact sub_nonpos.mp ((excess_mono_list f (le_max_left K 16)).trans
      (fold_sufficient p e (h _ e)))
  intro h K _ L
  obtain ⟨N,l,u⟩ := ((eventually_ge_atTop L).and (fold_eventual p ((gauge_one p).mpr h) K)).exists
  exact ⟨N,l,_,_,u⟩

end CollatzConjecture.Ceiling.MirroredSurvivalCounts

namespace CollatzConjecture.Ceiling.MirroredSurvivalCounts
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork UniformSurvivalClock FirstHitGaussian UnweightedSurvivalTransfer
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (one_pos prob_le branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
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
/-- A one-sided test, with no penalty for a negative reading. -/
theorem fold_bound (p : DensityList f)
    (w : ∀ L : ℕ, ∃ N ≥ L, ∃ i j, FoldBudget N (i+j) ∧ foldRead N i j ≤ X) :
    1 - f 1 ≤ X := by
  by_contra! h
  have t := half_pos (sub_pos.mpr h)
  obtain ⟨L,u⟩ := eventually_atTop.mp (fold_lower p t)
  obtain ⟨N,l,i,j,b,c⟩ := w L
  linarith only [h,u N l i j b,c]

theorem fold_reverse (p : DensityList f) (H : ℕ)
    (w : ∀ L : ℕ, ∃ N ≥ L, ∃ i j, ¬ FoldBudget N (i+j+H) ∧ X ≤ foldRead N i j) :
    X ≤ 1 - f 1 := by
  by_contra! h
  have t := half_pos (sub_pos.mpr h)
  obtain ⟨L,u⟩ := eventually_atTop.mp (fold_upper p H t)
  obtain ⟨N,l,i,j,b,c⟩ := w L
  linarith only [h,u N l i j b,c]

theorem fold_half
    (w : ∀ L : ℕ, ∃ N ≥ L, ∃ i j, 4^(i+j) ≤ (N^2)^2 * 3^(i+j) ∧
        foldCount N i + foldCount N j + 15 ≤ N) :
    ∀ x : ℕ, 0 < x → ∃ t : ℕ, collatzStep^[t] x = 1 := by
  obtain ⟨f,p⟩ := density_list
  have u : 1 - f 1 ≤ 0 := by
    apply fold_bound p
    intro L
    obtain ⟨N,l,i,j,a,b⟩ := w (max L 16)
    have v : 15 < N := by omega
    refine ⟨N,by omega,i,j,a,?_⟩
    rw [fold_diff v]
    have t : (15:ℝ) ≤ N := by exact_mod_cast v.le
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (le_sub_iff_add_le.mpr (by exact_mod_cast b))) (sub_nonneg.mpr t)
  have z : f 1 ≤ 1 := le_of_tendsto' (gauge_home p) fun N => prob_le N _
  exact (gauge_one p).mp (le_antisymm z (sub_nonpos.mp u))

end CollatzConjecture.Ceiling.MirroredSurvivalCounts

namespace CollatzConjecture.Ceiling.MirroredSurvivalCounts
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork UniformSurvivalClock FirstHitGaussian UnweightedSurvivalTransfer
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (one_pos prob_le branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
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
/-- Just one census at any date not past the predicted midpoint. -/
theorem fold_single
    (w : ∀ L : ℕ, ∃ N ≥ L, ∃ h, 4^h ≤ N^2 * 3^h ∧ 2 * foldCount N h + 15 ≤ N) :
    ∀ x : ℕ, 0 < x → ∃ t : ℕ, collatzStep^[t] x = 1 := by
  apply fold_half
  intro L
  obtain ⟨N,l,h,a,b⟩ := w L
  refine ⟨N,l,h,h,?_,by omega⟩
  rw [pow_add,pow_add,← sq,← sq (3^h),← mul_pow]
  exact Nat.pow_le_pow_left a 2

/-- A positive permanent deficit forces a fixed gap over the
whole budget for every sufficiently large sample. -/
theorem fold_gap (p : DensityList f) (g : f 1 < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop, ∀ i j, FoldBudget N (i+j) →
      (1+c)*((N:ℝ)-15) ≤ (foldCount N i:ℝ) + foldCount N j := by
  have e := half_pos (sub_pos.mpr g)
  refine ⟨_,e,?_⟩
  filter_upwards [eventually_gt_atTop 15,fold_lower p e] with N l a
  intro i j w
  have v := a i j w
  have b : (15:ℝ) < N := by exact_mod_cast l
  rw [fold_diff l,le_div_iff₀ (sub_pos.mpr b)] at v
  linarith only [v]

end CollatzConjecture.Ceiling.MirroredSurvivalCounts
