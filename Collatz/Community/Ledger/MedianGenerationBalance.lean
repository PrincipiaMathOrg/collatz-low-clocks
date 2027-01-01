import Collatz.Community.Ledger.AdjacentGenerationBalance
import Collatz.Community.Ledger.HarmonicCentral
import Collatz.Community.Ledger.MaximalOccupation
import Collatz.Community.Ledger.PassageCount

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
# The two adjacent generations at the median cutoff

This is the small sample in n-13fdb2d004. For m=n+2 use the odd
x satisfying 3^m*x <= 4^m, weighted by 1/x, on generations m-1
and m. As in AdjacentGenerationBalance there is no test for an
eventual visit and the dummy zero terms cancel.

* silk_median proves the median identity by a fair race between
  successes and failures, without a central limit theorem.
* silk_first squeezes odd first contacts at every fixed lag by
  two bounded shifts of that median. The single-path product
  lower bound in MaximalOccupation and fee_numerator control
  the change of variables. HarmonicClockLaw transfers both
  bounds to the reciprocal sample.
* silk_norm, silk_scores give absolute-error convergence of the
  balance and both scalar limits with factor (scale/2)^2.
* silk_escape and silk_test_iff characterize boundedness and
  convergence. silk_blocks permits selected late finite averages.

The cofinal upper remains open. Pointwise nonpositivity at every
date already fails at m=22 for this exact choice of inputs.
-/

namespace CollatzConjecture.Ceiling.MedianGenerationBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddGenerationRows IntegerTritTrace IntegerEntryTrace MovingOddLevels OddTableSquare HarmonicLevels HarmonicClockLaw HarmonicCentral MaximalOccupation PassageCount AdjacentGenerationBalance
open RayAccounting (scale_small)
open FourthLevelFlux (scale scale_pos)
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

def silkBefore (a i : ℕ) : ℝ := if i < a then 1 else 0

lemma silk_test (a : ℕ) : PineTest (silkBefore a) := by
  intro i
  simp only [silkBefore]
  split <;> simp

lemma silk_offset (k a d : ℕ) :
    pineClock k (silkBefore (a+d)) d = pineClock k (silkBefore a) 0 := by
  unfold pineClock
  congr 1
  funext l
  simp [silkBefore]

noncomputable def silkRace (i j : ℕ) : ℝ :=
  pineClock i (silkBefore (i+j)) 0

lemma silk_left (j : ℕ) : silkRace 0 (j+1) = 1 := by
  simp [silkRace,pine_clock_zero,silkBefore]

lemma silk_right (j : ℕ) : silkRace j 0 = 0 := by
  unfold silkRace pineClock pineAverage
  simp [silkBefore]

lemma silk_next (i j : ℕ) :
    2*silkRace (i+1) (j+1) = silkRace i (j+1) + silkRace (i+1) j := by
  rw [silkRace,pine_clock_step i (silk_test _) 0,
    show i+1+(j+1)=i+1+j+1 by omega,silk_offset,silk_offset,
    silkRace,silkRace,show i+(j+1)=i+1+j by omega]

lemma silk_fair (i j : ℕ) (u : 0 < i+j) :
    silkRace i j + silkRace j i = 1 := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ j => rw [silk_left,silk_right,add_zero]
  | succ i ih =>
    induction j with
    | zero => rw [silk_right,silk_left,zero_add]
    | succ j hj =>
      linarith only [silk_next i j,silk_next j i,ih (j+1) (by omega),hj (by omega)]

theorem silk_median (k : ℕ) (u : 0 < k) :
    pineClock k (silkBefore (2*k)) 0 = 1/2 := by
  rw [two_mul]
  change silkRace k k = _
  linarith only [silk_fair k k (by omega)]

end CollatzConjecture.Ceiling.MedianGenerationBalance

namespace CollatzConjecture.Ceiling.MedianGenerationBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddGenerationRows IntegerTritTrace IntegerEntryTrace MovingOddLevels OddTableSquare HarmonicLevels HarmonicClockLaw HarmonicCentral MaximalOccupation PassageCount AdjacentGenerationBalance
open RayAccounting (scale_small)
open FourthLevelFlux (scale scale_pos)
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

def silkEarly (d k l : ℕ) : ℝ := silkBefore (2*k) (l+d)
def silkLate (d k : ℕ) : ℕ → ℝ := silkBefore (2*k+d)

lemma silk_early_test (d k : ℕ) : PineTest (silkEarly d k) :=
  fun _ => silk_test _ _

lemma silk_late_test (d k : ℕ) : PineTest (silkLate d k) :=
  silk_test _

lemma silk_early (v : j^2+2 ≤ k) (d : ℕ) :
    (j:ℝ) * |pineClock k (silkEarly d k) 0 - 1/2| ≤ d := by
  have a : pineClock k (silkEarly d k) 0 = pineClock k (silkBefore (2*k)) d := by
    simp [pineClock,silkEarly]
  rw [a,← silk_median k (by omega)]
  exact pine_shift v (silk_test _) _

lemma silk_late (v : j^2+2 ≤ k) (d : ℕ) :
    (j:ℝ) * |pineClock k (silkLate d k) 0 - 1/2| ≤ d := by
  rw [abs_sub_comm,← silk_median k (by omega),← silk_offset k (2*k) d]
  exact pine_shift v (silk_test _) _

lemma silk_tend (d : ℕ) (g : ℕ → ℕ → ℝ)
    (b : ∀ {j k : ℕ}, j^2+2 ≤ k → (j:ℝ)*|pineClock k (g k) 0-1/2| ≤ d) :
    Tendsto (fun k => pineClock k (g k) 0) atTop (𝓝 (1/2)) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  obtain ⟨j,h⟩ := exists_nat_gt ((d:ℝ)/ε)
  have a : (d:ℝ) < j*ε := (div_lt_iff₀ e).mp h
  filter_upwards [eventually_ge_atTop (j^2+2)] with k v
  rw [Real.dist_eq]
  exact lt_of_mul_lt_mul_left (lt_of_le_of_lt (b v) a) (by positivity)

end CollatzConjecture.Ceiling.MedianGenerationBalance

namespace CollatzConjecture.Ceiling.MedianGenerationBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddGenerationRows IntegerTritTrace IntegerEntryTrace MovingOddLevels OddTableSquare HarmonicLevels HarmonicClockLaw HarmonicCentral MaximalOccupation PassageCount AdjacentGenerationBalance
open RayAccounting (scale_small)
open FourthLevelFlux (scale scale_pos)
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

lemma silk_tv (p : DensityList f) (o : Odd y) (g : ℕ → ℕ → ℝ)
    (b : ∀ k, PineTest (g k))
    (l : Tendsto (fun k => pineClock k (g k) 0) atTop (𝓝 (1/2))) :
    Tendsto (fun k => cedarMass {y} k 0 (g k)) atTop (𝓝 (scale/2 * f y)) := by
  have t : Tendsto (fun k => cedarMass {y} k 0 (g k) - scale * f y * pineClock k (g k) 0)
      atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε e => ?_
    filter_upwards [harmonic_clock_tv (dahlia_set o) (weft_density p o) e] with k a
    rw [Real.dist_eq,sub_zero]
    exact a _ (b k)
  have w := t.add (l.const_mul (scale * f y))
  simpa only [sub_add_cancel,zero_add,show scale * f y * (1/2) = scale/2 * f y by ring] using w

theorem silk_limits (p : DensityList f) (o : Odd y) (d : ℕ) :
    Tendsto (fun k => cedarMass {y} k 0 (silkEarly d k)) atTop (𝓝 (scale/2 * f y)) ∧
    Tendsto (fun k => cedarMass {y} k 0 (silkLate d k)) atTop (𝓝 (scale/2 * f y)) :=
  ⟨silk_tv p o _ (silk_early_test d) (silk_tend d _ fun v => silk_early v d),
   silk_tv p o _ (silk_late_test d) (silk_tend d _ fun v => silk_late v d)⟩

end CollatzConjecture.Ceiling.MedianGenerationBalance

namespace CollatzConjecture.Ceiling.MedianGenerationBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddGenerationRows IntegerTritTrace IntegerEntryTrace MovingOddLevels OddTableSquare HarmonicLevels HarmonicClockLaw HarmonicCentral MaximalOccupation PassageCount AdjacentGenerationBalance
open RayAccounting (scale_small)
open FourthLevelFlux (scale scale_pos)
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

lemma silk_height (o : Odd y) (v : AshHit {y} k x) :
    Arrive y x ∧ firstWeight y x ≤ 1 ∧
    firstWeight y x * (2^cedarTime {y} x * (y:ℝ)) = 3^k * (x:ℝ) := by
  obtain ⟨l,r⟩ := (ash_date (dahlia_set o) ..).mp v
  have g := cedar_first l
  have h : Arrive y x := ⟨_,mem_singleton.mp g.1⟩
  have a : Nat.find h = cedarTime {y} x :=
    le_antisymm (Nat.find_min' h (mem_singleton.mp g.1))
      (le_of_not_gt fun t => g.2 _ t (mem_singleton.mpr (Nat.find_spec h)))
  have q := fee_numerator x (cedarTime {y} x)
  rw [odds_count,fir_dates (dahlia_set o) l,r,mem_singleton.mp g.1] at q
  rw [firstWeight,dite_eq_left h,a]
  exact ⟨h,(path_range ..).2,q⟩

lemma silk_floor (o : Odd y) (i : ℕ) :
    ∃ d : ℕ, ∀ {k x : ℕ}, AshHit {y} k x →
      ((cedarTime {y} x + d < 2*k → 3^(k+i) * x ≤ 4^(k+i)) ∧
       (3^(k+i) * x ≤ 4^(k+i) → cedarTime {y} x < 2*k+d)) := by
  obtain ⟨c,h,_,w⟩ := first_product
  obtain ⟨d,a⟩ := pow_unbounded_of_one_lt (max ((3:ℝ)^i*y) (4^i/c)) (by norm_num : (1:ℝ) < 2)
  obtain ⟨a,b⟩ := max_lt_iff.mp a
  refine ⟨d,fun {k x} v => ?_⟩
  obtain ⟨p,u,g⟩ := silk_height o v
  have l := w y x p
  have t : 0 < firstWeight y x := h.trans_le l
  have j : (1:ℝ) ≤ y := by exact_mod_cast o.pos
  have z : (3:ℝ)^(k+i)*x = 2^cedarTime {y} x * ((3:ℝ)^i*y*firstWeight y x) := by
    rw [pow_add,mul_right_comm,← g]
    ring
  constructor
  · intro r
    suffices (3:ℝ)^(k+i)*x ≤ 4^(k+i) by exact_mod_cast this
    rw [z]
    calc
      _ ≤ (2:ℝ)^cedarTime {y} x * 2^d :=
        mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (by positivity) u).trans a.le)
          (by positivity)
      _ ≤ (2:ℝ)^(2*(k+i)) := by
        rw [← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      _ = _ := by rw [pow_mul,show (2:ℝ)^2=4 by norm_num]
  intro s
  by_contra! r
  have b' : (4:ℝ)^i < 2^d*c := (div_lt_iff₀ h).mp b
  have m : (4:ℝ)^(k+i) < 3^(k+i)*x := by
    rw [z,pow_add]
    calc
      _ < (4:ℝ)^k * (2^d*c) := mul_lt_mul_of_pos_left b' (by positivity)
      _ = 2^(2*k+d)*c := by rw [pow_add,pow_mul,show (2:ℝ)^2=4 by norm_num,mul_assoc]
      _ ≤ _ := by
        apply mul_le_mul (pow_le_pow_right₀ (by norm_num) r) _ h.le (by positivity)
        exact l.trans (le_mul_of_one_le_left t.le (one_le_mul_of_one_le_of_one_le
          (one_le_pow₀ (by norm_num)) j))
  exact m.not_ge (by exact_mod_cast s)

end CollatzConjecture.Ceiling.MedianGenerationBalance

namespace CollatzConjecture.Ceiling.MedianGenerationBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddGenerationRows IntegerTritTrace IntegerEntryTrace MovingOddLevels OddTableSquare HarmonicLevels HarmonicClockLaw HarmonicCentral MaximalOccupation PassageCount AdjacentGenerationBalance
open RayAccounting (scale_small)
open FourthLevelFlux (scale scale_pos)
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

def silkSample (n : ℕ) :=
  (range (4^(n+2)+1)).filter (fun x => 3^(n+2) * x ≤ 4^(n+2))

lemma silk_mem (n x : ℕ) : x ∈ silkSample n ↔ 3^(n+2)*x ≤ 4^(n+2) := by
  rw [silkSample,mem_filter,mem_range]
  exact ⟨And.right,fun a =>
    ⟨Nat.lt_succ_of_le ((Nat.le_mul_of_pos_left _ (by positivity)).trans a),a⟩⟩

lemma silk_compare (o : Odd y) (i : ℕ) :
    ∃ d : ℕ, ∀ n : ℕ, i ≤ n+2 →
      cedarMass {y} (n+2-i) 0 (silkEarly d (n+2-i)) ≤ weftHits (silkSample n) (n+2-i) y ∧
      weftHits (silkSample n) (n+2-i) y ≤ cedarMass {y} (n+2-i) 0 (silkLate d (n+2-i)) := by
  obtain ⟨d,h⟩ := silk_floor o i
  refine ⟨d,fun n a => ?_⟩
  let k := n+2-i
  have b : k+i=n+2 := Nat.sub_add_cancel a
  constructor
  · rw [cedarMass,tsum_eq_sum (s:=silkSample n)]
    · refine sum_le_sum fun x _ => ?_
      rw [cedarWeight,ite_eq_left (Nat.zero_le _)]
      exact mul_le_of_le_one_right (weft_nn ..) (silk_early_test _ _ _).2
    intro x m
    rw [cedarWeight,ite_eq_left (Nat.zero_le _)]
    by_cases v : AshHit {y} k x
    · have l : ¬ cedarTime {y} x + d < 2*k := fun t =>
        m ((silk_mem ..).mpr (by rw [← b]; exact (h v).1 t))
      rw [silkEarly,silkBefore,ite_eq_right l,mul_zero]
    simp [ashWeight,show ¬ AshHit {y} (n+2-i) x from v]
  have z := cedar_sum {y} k 0 (pine_test (silk_late_test d k))
  refine le_trans ?_ (z.sum_le_tsum (silkSample n) ?_)
  · refine sum_le_sum fun x m => ?_
    rw [cedarWeight,ite_eq_left (Nat.zero_le _)]
    by_cases v : AshHit {y} k x
    · have l : cedarTime {y} x < 2*k+d :=
        (h v).2 (by rw [b];exact (silk_mem ..).mp m)
      rw [silkLate,silkBefore,ite_eq_left l,mul_one]
    simp [ashWeight,k] at v ⊢
    simp [v]
  intro x _
  rw [cedarWeight,ite_eq_left (Nat.zero_le _)]
  exact mul_nonneg (weft_nn ..) (silk_late_test _ _ _).1

end CollatzConjecture.Ceiling.MedianGenerationBalance

namespace CollatzConjecture.Ceiling.MedianGenerationBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddGenerationRows IntegerTritTrace IntegerEntryTrace MovingOddLevels OddTableSquare HarmonicLevels HarmonicClockLaw HarmonicCentral MaximalOccupation PassageCount AdjacentGenerationBalance
open RayAccounting (scale_small)
open FourthLevelFlux (scale scale_pos)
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

theorem silk_first (p : DensityList f) : WeftFirst f (scale/2) silkSample := by
  intro y o i
  have t : Tendsto (fun n : ℕ => n+2-i) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (k+i)] with n a
    omega
  obtain ⟨d,h⟩ := silk_compare o i
  obtain ⟨r,s⟩ := silk_limits p o d
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (r.comp t) (s.comp t) ?_ ?_
  · filter_upwards [eventually_ge_atTop i] with n a
    exact (h n (by omega)).1
  filter_upwards [eventually_ge_atTop i] with n a
  exact (h n (by omega)).2

lemma silk_small : scale/2 ≤ 1 := (half_le_self scale_pos.le).trans scale_small

theorem silk_norm (p : DensityList f) :
    Tendsto (fun n => ∑' z, |loomRead (spoolRow (silkSample n) (n+1)) (spoolFeed (silkSample n) n) z -
      (scale/2)^2 * targetBalance f z|) atTop (𝓝 0) :=
  (loom_norm p (spool_data p (weft_two p (silk_first p) (half_pos scale_pos) silk_small))).2

theorem silk_scores (w : CommonLaw μ) :
    Tendsto (fun n => spoolGain (silkSample n) n) atTop (𝓝 ((scale/2)^2 * μ Set.Infinite)) ∧
    Tendsto (fun n => spoolScore (silkSample n) n) atTop (𝓝 ((scale/2)^2 * obstruction μ)) := by
  obtain ⟨f,p⟩ := density_list
  exact weft_pair p w (silk_first p) (half_pos scale_pos) silk_small

theorem silk_test_iff :
    (∀ ε : ℝ, 0 < ε → ∀ N, ∃ n ≥ N, spoolScore (silkSample n) n < ε) ↔
      ∀ x : ℕ, 0 < x → ∃ j, collatzStep^[j] x = 1 := by
  obtain ⟨f,p⟩ := density_list
  exact spool_test p (half_pos scale_pos) (weft_two p (silk_first p) (half_pos scale_pos) silk_small)

end CollatzConjecture.Ceiling.MedianGenerationBalance

namespace CollatzConjecture.Ceiling.MedianGenerationBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddGenerationRows IntegerTritTrace IntegerEntryTrace MovingOddLevels OddTableSquare HarmonicLevels HarmonicClockLaw HarmonicCentral MaximalOccupation PassageCount AdjacentGenerationBalance
open RayAccounting (scale_small)
open FourthLevelFlux (scale scale_pos)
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

theorem silk_escape :
    (∀ ε : ℝ, 0 < ε → ∀ N, ∃ n ≥ N, spoolGain (silkSample n) n < ε) ↔
      NoDivergentOrbit := by
  obtain ⟨μ,w⟩ := common_law
  have t := (silk_scores w).1.const_mul 4
  rw [show 4*((scale/2)^2*μ Set.Infinite) = scale^2*μ Set.Infinite by ring] at t
  rw [← weft_escape_form w t]
  constructor
  · intro l ε e N
    obtain ⟨n,d,h⟩ := l (ε/4) (by positivity) N
    exact ⟨n,d,by linarith only [h]⟩
  intro l ε e N
  obtain ⟨n,d,h⟩ := l (4*ε) (by positivity) N
  exact ⟨n,d,by linarith only [h]⟩

/-- A single late finite set of dates with average below each positive
tolerance suffices, even if the set is selected using the scores. -/
theorem silk_blocks :
    (∀ ε : ℝ, 0 < ε → ∀ N, ∃ S : Finset ℕ, (∀ n ∈ S, N ≤ n) ∧
      ∑ n ∈ S, spoolScore (silkSample n) n < S.card * ε) ↔
      ∀ x : ℕ, 0 < x → ∃ j, collatzStep^[j] x = 1 := by
  rw [← silk_test_iff]
  constructor
  · intro l ε e N
    obtain ⟨S,h,a⟩ := l _ e N
    by_contra! r
    have q := sum_le_sum (s:=S) fun n m => r n (h n m)
    rw [sum_const,nsmul_eq_mul] at q
    exact a.not_ge q
  intro l ε e N
  obtain ⟨n,d,h⟩ := l _ e N
  exact ⟨{n},by simpa,by simpa using h⟩

end CollatzConjecture.Ceiling.MedianGenerationBalance
