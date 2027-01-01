import Collatz.Community.Ledger.LifetimeProductLaw
import Collatz.Community.Ledger.RestoredEntranceSquares
import Collatz.Community.Ledger.OddTableSquare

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
# Finite forward products recover the actual trit square

Proof of the weighted product identification used in (1) and (2)
of n-ddb13c4b8c. Sample x,y independently in 1,...,N. Write
V = 12 * floor(log_2 N). Use the actual positive Collatz map.

* popeline_product. Give each start the product of 3z/(3z+1) over
  odd departures of its shortcut path. The scaled mean on a union
  of components tends to its retained trit supply, uniformly over
  that union and over observation dates >= V chosen per input.
* popeline_square. Use ordinary prefixes through a date >= V to
  test whether the two paths meet, at possibly different times.
  Multiply the indicator by the two shortcut products at two
  further chosen dates >= V, and average with scale squared.
  The result tends to raySquare, uniformly over all three clocks,
  each allowed to depend on both inputs.
* popeline_sample. All three clocks can just be V. The limit
  equals the one-trit square slope from n-ab9dca131d.

This uses no empirical bound on any individual product. It does
not include the phase calculation of the two-bit signed statistic
and does not prove that the square vanishes.
-/

namespace CollatzConjecture.Ceiling.KeptComponentLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight RayAccounting OddTableSquare
open MaximalOccupation (sample_flag)
open LifetimeProductLaw RestoredEntranceSquares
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


/-- The portion of retained trit supply and the local losses work for a
    different union of components on every row. -/
theorem popeline_labels {A : ℕ → ℕ → Prop}
    (v : ∀ i x, A i (T x) ↔ A i x) :
    Tendsto (fun n => scale * positiveStartsFraction (A n) n -
      (portion (A n) keptTrit + portion (A n) traceCost)) atTop (𝓝 0) := by
  choose d m using fun n => MovingLanding.has_late_mean (r:=0)
    (P:=A n) (fun x _ => v n x)
  have w : MovingLanding.Wide (fun _ => 0) id := by
    intro a
    filter_upwards [eventually_ge_atTop a] with i t
    simpa using t
  have b := (MovingLanding.late_event w (A:=A) (fun i x _ => v i x) m).const_mul scale
  rw [mul_zero] at b
  refine b.congr fun n => ?_
  rw [mul_sub,cambrai_density (v n) (m n)]
  rfl

noncomputable def popelineLoss (P : ℕ → Prop) (x : ℕ) :=
  flag (P x) * lifetime x

lemma popeline_toll (v : ∀ x, P (T x) ↔ P x) : Toll (popelineLoss P) := by
  constructor
  · intro x
    rcases lifetime_toll.1 x with ⟨l,h⟩
    exact ⟨mul_nonneg (flag_bounds _).1 l,
      (mul_le_of_le_one_left l (flag_bounds _).2).trans h⟩
  intro x
  rw [popelineLoss,popelineLoss,v,mul_left_comm (factor x),← mul_sub]
  rcases lifetime_toll.2 x with ⟨l,h⟩
  exact ⟨mul_nonneg (flag_bounds _).1 l,
    (mul_le_of_le_one_left l (flag_bounds _).2).trans h⟩

lemma popeline_charge (v : ∀ x, P (T x) ↔ P x) :
    (∑' x, tollCharge (popelineLoss P) x) = portion P traceCost := by
  unfold portion
  refine tsum_congr fun x => ?_
  rw [← lifetime_charge,tollCharge,tollCharge,popelineLoss,popelineLoss,v]
  ring

end CollatzConjecture.Ceiling.KeptComponentLaw

namespace CollatzConjecture.Ceiling.KeptComponentLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight RayAccounting OddTableSquare
open MaximalOccupation (sample_flag)
open LifetimeProductLaw RestoredEntranceSquares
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


noncomputable def popelineMean (P : ℕ → Prop) (n : ℕ) :=
  scale * initialMean n (fun x => flag (P x) * kept x)

lemma popeline_split (P : ℕ → Prop) (n : ℕ) :
    popelineMean P n + scale * initialMean n (popelineLoss P) =
      scale * positiveStartsFraction P n := by
  rw [popelineMean,← sample_flag,← mul_add]
  unfold initialMean
  rw [← add_div,← sum_add_distrib]
  refine congrArg (scale * ·) (congrArg (· / (n:ℝ)) (sum_congr rfl fun x _ => ?_))
  rw [popelineLoss,lifetime]
  ring

/-- Uniform in the choice of the invariant label. -/
theorem popeline_retained {A : ℕ → ℕ → Prop}
    (v : ∀ i x, A i (T x) ↔ A i x) :
    Tendsto (fun n => popelineMean (A n) n - portion (A n) keptTrit)
      atTop (𝓝 0) := by
  have h : Tendsto (fun n => scale * initialMean n (popelineLoss (A n)) -
      portion (A n) traceCost) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε e => ?_
    filter_upwards [uniform_toll_law _ e] with n a
    rw [Real.dist_eq,sub_zero,← popeline_charge (v n)]
    exact a _ (popeline_toll (v n))
  have g := (popeline_labels v).sub h
  rw [sub_zero] at g
  refine g.congr fun n => ?_
  rw [← popeline_split]
  ring

theorem popeline_uniform (e : 0 < ε) :
    ∀ᶠ n in atTop, ∀ P : ℕ → Prop, (∀ x, P (T x) ↔ P x) →
      |popelineMean P n - portion P keptTrit| < ε := by
  let Good (n : ℕ) := ∀ P : ℕ → Prop, (∀ x, P (T x) ↔ P x) →
      |popelineMean P n - portion P keptTrit| < ε
  have h (n : ℕ) : ∃ P : ℕ → Prop, (∀ x, P (T x) ↔ P x) ∧
      (|popelineMean P n - portion P keptTrit| < ε → Good n) := by
    by_cases q : Good n
    · exact ⟨fun _ => True,fun _ => Iff.rfl,fun _ => q⟩
    unfold Good at q
    push Not at q
    obtain ⟨P,v,a⟩ := q
    exact ⟨P,v,fun b => ((not_lt.mpr a) b).elim⟩
  choose A v a using h
  filter_upwards [Metric.tendsto_nhds.mp (popeline_retained v) _ e] with n z
  rw [Real.dist_eq,sub_zero] at z
  exact a n z

end CollatzConjecture.Ceiling.KeptComponentLaw

namespace CollatzConjecture.Ceiling.KeptComponentLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight RayAccounting OddTableSquare
open MaximalOccupation (sample_flag)
open LifetimeProductLaw RestoredEntranceSquares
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


noncomputable def popelineValue (P : ℕ → Prop) (n : ℕ) (τ : ℕ → ℕ) :=
  scale * initialMean n (fun x => flag (P x) * pathWeight x (τ x))

lemma popeline_range (n : ℕ) (P : ℕ → Prop) (τ : ℕ → ℕ) :
    popelineMean P n ≤ popelineValue P n τ := by
  apply mul_le_mul_of_nonneg_left _ scale_pos.le
  exact mean_order (fun _ => mul_le_mul_of_nonneg_left (retained_product ..)
    (flag_bounds _).1) n

lemma popeline_cost (P : ℕ → Prop) {τ : ℕ → ℕ}
    (l : ∀ x, verdictTime n ≤ τ x) :
    popelineValue P n τ - popelineMean P n ≤ scale *
      (initialMean n (fun x => pathWeight x (verdictTime n)) - initialMean n kept) := by
  rw [popelineValue,popelineMean,← mul_sub]
  apply mul_le_mul_of_nonneg_left _ scale_pos.le
  unfold initialMean
  rw [← sub_div,← sub_div,← sum_sub_distrib,← sum_sub_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (Nat.cast_nonneg _)
  rw [← mul_sub]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr (retained_product ..))
    (flag_bounds _).2).trans (sub_le_sub_right (path_anti x (l x)) _)
  
/-- Later observation times may differ on the same row. The supremum
    also includes every union of actual components. -/
theorem popeline_product (e : 0 < ε) :
    ∀ᶠ n in atTop, ∀ P : ℕ → Prop, (∀ x, P (T x) ↔ P x) →
      ∀ τ, (∀ x, verdictTime n ≤ τ x) →
      |popelineValue P n τ - portion P keptTrit| < ε := by
  have b := scale_pos
  filter_upwards [popeline_uniform (half_pos e),
    clock_unspent (ε/2/scale) (by positivity)] with n a h
  intro P v τ l
  have d := (popeline_cost P l).trans_lt ((lt_div_iff₀' b).mp h)
  rw [abs_lt]
  rcases abs_lt.mp (a P v) with ⟨u,w⟩
  have m := popeline_range n P τ
  constructor <;> linarith

end CollatzConjecture.Ceiling.KeptComponentLaw

namespace CollatzConjecture.Ceiling.KeptComponentLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight RayAccounting OddTableSquare
open MaximalOccupation (sample_flag)
open LifetimeProductLaw RestoredEntranceSquares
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


def PopelineRay (x y : ℕ) := (Common x y).Infinite

lemma popeline_stable (x y : ℕ) : PopelineRay x (T y) ↔ PopelineRay x y :=
  (infinite_class (show reachesTarget x x from ⟨0,rfl⟩) (T_collatz y)).symm

lemma popeline_flip (x y : ℕ) : PopelineRay x y ↔ PopelineRay y x := by
  unfold PopelineRay
  have v : Common x y = Common y x := by
    ext z
    constructor <;> exact fun h => ⟨h.2,h.1⟩
  rw [v]

lemma popeline_unit (P : ℕ → Prop) (n : ℕ) :
    0 ≤ popelineMean P n ∧ popelineMean P n ≤ 1 := by
  constructor
  · exact mul_nonneg scale_pos.le (div_nonneg (sum_nonneg fun x _ =>
      mul_nonneg (flag_bounds _).1 (kept_range _).1) (Nat.cast_nonneg _))
  have a : 0 ≤ scale * initialMean n (popelineLoss P) :=
    mul_nonneg scale_pos.le (div_nonneg (sum_nonneg fun x _ =>
      mul_nonneg (flag_bounds _).1 (lifetime_toll.1 _).1) (Nat.cast_nonneg _))
  exact (le_add_of_nonneg_right a).trans ((popeline_split P n).le.trans
    ((mul_le_of_le_one_right scale_pos.le (prob_le n P)).trans scale_small))

lemma popeline_converge (x : ℕ) :
    Tendsto (popelineMean (PopelineRay x)) atTop (𝓝 (rayLevel x)) := by
  have a := popeline_retained (A:=fun _ => PopelineRay x) (fun _ => popeline_stable x)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr a.norm

end CollatzConjecture.Ceiling.KeptComponentLaw

namespace CollatzConjecture.Ceiling.KeptComponentLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight RayAccounting OddTableSquare
open MaximalOccupation (sample_flag)
open LifetimeProductLaw RestoredEntranceSquares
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


lemma popeline_sum (n : ℕ) :
    (∑' y, popelineMean (PopelineRay y) n * keptTrit y) =
      scale * initialMean n (fun x => kept x * rayLevel x) := by
  let G := fun x y => kept x * (flag (PopelineRay x y) * keptTrit y)
  have w (x : ℕ) (_ : x ∈ Icc 1 n) : Summable (G x) :=
    (masked_sum keptTrit_summable (PopelineRay x)).mul_left _
  have g (y : ℕ) :
      popelineMean (PopelineRay y) n * keptTrit y =
        scale * ((∑ x ∈ Icc 1 n, G x y) / n) := by
    rw [popelineMean,initialMean,mul_assoc,div_mul_eq_mul_div,sum_mul]
    refine congrArg (scale * ·) (congrArg (· / (n:ℝ)) (sum_congr rfl fun x _ => ?_))
    dsimp [G]
    rw [popeline_flip y x]
    ring
  simp_rw [g]
  rw [tsum_mul_left,tsum_div_const,Summable.tsum_finsetSum w,initialMean]
  refine congrArg (scale * ·) (congrArg (· / (n:ℝ)) (sum_congr rfl fun x _ => ?_))
  dsimp [G]
  rw [tsum_mul_left]
  rfl

theorem popeline_outer :
    Tendsto (fun n => scale * initialMean n (fun x => kept x * rayLevel x))
      atTop (𝓝 raySquare) := by
  simp_rw [← popeline_sum]
  unfold raySquare testPay
  apply tendsto_tsum_of_dominated_convergence keptTrit_summable.norm
  · intro y
    exact (popeline_converge y).mul_const _
  refine Eventually.of_forall fun n y => ?_
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (popeline_unit _ _).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (popeline_unit _ _).2

end CollatzConjecture.Ceiling.KeptComponentLaw

namespace CollatzConjecture.Ceiling.KeptComponentLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight RayAccounting OddTableSquare
open MaximalOccupation (sample_flag)
open LifetimeProductLaw RestoredEntranceSquares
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


/-- Meet by the indicated date, with an ordinary clock on each arm. -/
def PopelineMet (n x y : ℕ) :=
  ∃ i ≤ n, ∃ j ≤ n, collatzStep^[i] x = collatzStep^[j] y

lemma popeline_bot (K : ℕ) :
    ∃ B, ∀ x ≤ K, ∀ y ≤ K, Same x y → PopelineMet B x y := by
  have g : ∀ᶠ i in atTop, ∀ x ∈ range (K+1),
      ∀ y ∈ range (K+1), Same x y → PopelineMet i x y := by
    refine (eventually_all_finset _).mpr fun x _ => ?_
    refine (eventually_all_finset _).mpr fun y _ => ?_
    by_cases v : Same x y
    · obtain ⟨i,j,h⟩ := Same.iff_paths.mp v
      filter_upwards [eventually_ge_atTop (i+j)] with t l _
      exact ⟨i,by omega,j,by omega,h⟩
    exact Eventually.of_forall fun _ h => (v h).elim
  obtain ⟨B,h⟩ := g.exists
  exact ⟨B,fun x a y b => h x (mem_range.mpr (by omega)) y (mem_range.mpr (by omega))⟩

lemma popeline_cut (b : ∀ x ≤ K, ∀ y ≤ K, Same x y → PopelineMet n x y)
    (u : Timely K m x) (v : Timely K m y) (l : m+n ≤ t) :
    PopelineMet t x y ↔ Same x y := by
  constructor
  · rintro ⟨a,_,d,_,h⟩
    exact Same.iff_paths.mpr ⟨a,d,h⟩
  intro p
  obtain ⟨i,r,a⟩ := u
  obtain ⟨j,s,c⟩ := v
  obtain ⟨d,h,q,g,z⟩ := b _ a _ c ((same_cut ⟨i,rfl⟩ ⟨j,rfl⟩).mp p)
  exact ⟨d+i,by omega,q+j,by omega,by simpa only [Function.iterate_add_apply] using z⟩

/-- On bounded paths the infinite product has already erased the
    distinction between a lap and an infinite common path. -/
lemma popeline_erase (l : 0 < x) (s : PopelineMet t x y ↔ Same x y) :
    kept x * flag (PopelineMet t x y) = kept x * flag (PopelineRay x y) := by
  by_cases a : Bounded x
  · rw [bounded_discount a l,zero_mul,zero_mul]
  simp only [s,PopelineRay,common_infinite,ShareRay,a,not_false_eq_true,and_true]

end CollatzConjecture.Ceiling.KeptComponentLaw

namespace CollatzConjecture.Ceiling.KeptComponentLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight RayAccounting OddTableSquare
open MaximalOccupation (sample_flag)
open LifetimeProductLaw RestoredEntranceSquares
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


noncomputable def popelineError (K m N x : ℕ) :=
  pathWeight x (verdictTime N) - kept x + flag (¬ Timely K m x)

lemma popeline_err_nn (K m N x : ℕ) : 0 ≤ popelineError K m N x :=
  add_nonneg (sub_nonneg.mpr (retained_product ..)) (flag_bounds _).1

lemma popeline_err (n : 0 < N) (b : ℕ) (g : ((behind K N b).card:ℝ) ≤ ε*N) :
    initialMean N (popelineError K (11*Nat.log 2 N+b) N) ≤
      initialMean N (fun x => pathWeight x (verdictTime N)) - initialMean N kept + ε := by
  let m := 11*Nat.log 2 N+b
  have a : initialMean N (fun x => flag (¬Timely K m x)) ≤ ε := by
    change total N (fun x => ¬Timely K m x) / N ≤ ε
    rw [div_le_iff₀ (by positivity),total_card]
    simpa [behind,m] using g
  unfold initialMean at a ⊢
  simp only [popelineError,sum_add_distrib,sum_sub_distrib,add_div,sub_div]
  exact add_le_add le_rfl a

lemma popeline_mean_diff (n : 0 < N) {f g h : ℕ → ℝ} {a : ℝ}
    (b : ∀ x, 0 < x → |f x - g x| ≤ h x + a) :
    |scale * initialMean N f - scale * initialMean N g| ≤ initialMean N h + a := by
  have v : |initialMean N f - initialMean N g| ≤ initialMean N h + a := by
    rw [initialMean,initialMean,← sub_div,← sum_sub_distrib,abs_div,
      abs_of_pos (by positivity : 0 < (N:ℝ))]
    refine (div_le_div_of_nonneg_right ((abs_sum_le_sum_abs ..).trans
      (sum_le_sum (s:=Icc 1 N) fun x q => b x (mem_Icc.mp q).1))
      (Nat.cast_nonneg _)).trans_eq ?_
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,
      add_div,initialMean,mul_div_cancel_left₀ _ (by positivity)]
  rw [← mul_sub,abs_mul,abs_of_pos scale_pos]
  exact (mul_le_of_le_one_left (abs_nonneg _) scale_small).trans v

end CollatzConjecture.Ceiling.KeptComponentLaw

namespace CollatzConjecture.Ceiling.KeptComponentLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight RayAccounting OddTableSquare
open MaximalOccupation (sample_flag)
open LifetimeProductLaw RestoredEntranceSquares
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


lemma popeline_pair_gap (u : verdictTime N ≤ i) (v : verdictTime N ≤ j) :
    |pathWeight x i * pathWeight y j - kept x * kept y| ≤
      pathWeight x (verdictTime N) - kept x + (pathWeight y (verdictTime N) - kept y) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (mul_le_mul (retained_product ..)
    (retained_product ..) (kept_range _).1 (path_range ..).1.le))]
  have a := mul_le_of_le_one_left (sub_nonneg.mpr (retained_product y j)) (path_range x i).2
  have b := mul_le_of_le_one_right (sub_nonneg.mpr (retained_product x i)) (kept_range y).2
  linarith only [a,b,path_anti x u,path_anti y v]

lemma popeline_kernel (l : 0 < x)
    (h : Timely K m x → Timely K m y → (PopelineMet t x y ↔ Same x y))
    (u : verdictTime N ≤ i) (v : verdictTime N ≤ j) :
    |pathWeight x i * pathWeight y j * flag (PopelineMet t x y) -
      kept x * kept y * flag (PopelineRay x y)| ≤
        popelineError K m N y + popelineError K m N x := by
  have a := popeline_pair_gap (x:=x) (y:=y) u v
  have b : |kept x * kept y * flag (PopelineMet t x y) -
      kept x * kept y * flag (PopelineRay x y)| ≤
      flag (¬ Timely K m x) + flag (¬ Timely K m y) := by
    have d (p : Prop) : 0 ≤ kept x * kept y * flag p ∧ kept x * kept y * flag p ≤ 1 :=
      ⟨mul_nonneg (mul_nonneg (kept_range _).1 (kept_range _).1) (flag_bounds _).1,
       (mul_le_of_le_one_right (mul_nonneg (kept_range _).1 (kept_range _).1)
        (flag_bounds _).2).trans ((mul_le_of_le_one_right (kept_range _).1
          (kept_range _).2).trans (kept_range _).2)⟩
    have r := d (PopelineMet t x y)
    have s := d (PopelineRay x y)
    by_cases w : Timely K m x
    · by_cases q : Timely K m y
      · rw [mul_right_comm (kept x),popeline_erase l (h w q),
          mul_right_comm (kept x),sub_self,abs_zero]
        exact add_nonneg (flag_bounds _).1 (flag_bounds _).1
      rw [flag_yes q,abs_le]
      have := (flag_bounds (¬Timely K m x)).1
      constructor <;> linarith
    rw [flag_yes w,abs_le]
    have := (flag_bounds (¬Timely K m y)).1
    constructor <;> linarith
  have c := (abs_sub_le (pathWeight x i * pathWeight y j * flag (PopelineMet t x y))
    (kept x * kept y * flag (PopelineMet t x y)) (kept x * kept y * flag (PopelineRay x y)))
  rw [← sub_mul,abs_mul,abs_of_nonneg (flag_bounds _).1] at c
  have d := (mul_le_of_le_one_right (abs_nonneg _) (flag_bounds (PopelineMet t x y)).2).trans a
  unfold popelineError
  linarith only [c,d,b]

end CollatzConjecture.Ceiling.KeptComponentLaw

namespace CollatzConjecture.Ceiling.KeptComponentLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight RayAccounting OddTableSquare
open MaximalOccupation (sample_flag)
open LifetimeProductLaw RestoredEntranceSquares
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


/-- Three clocks may depend on both starts. The first is ordinary and
    tests for a meeting at possibly different dates. The other two
    count shortcut steps for the two discounts. -/
noncomputable def popelineRow (N : ℕ) (b c d : ℕ → ℕ → ℕ) (x : ℕ) :=
  scale * initialMean N (fun y =>
    pathWeight x (c x y) * pathWeight y (d x y) * flag (PopelineMet (b x y) x y))

noncomputable def popelinePair (N : ℕ) (b c d : ℕ → ℕ → ℕ) :=
  scale * initialMean N (popelineRow N b c d)

def PopelineAfter (N : ℕ) (b : ℕ → ℕ → ℕ) :=
  ∀ x y, verdictTime N ≤ b x y

lemma popeline_inner (n : 0 < N) (l : 0 < x)
    (a : ∀ i j, Timely K m i → Timely K m j →
      ∀ t ≥ verdictTime N, (PopelineMet t i j ↔ Same i j))
    {b c d : ℕ → ℕ → ℕ} (u : PopelineAfter N b) (v : PopelineAfter N c)
    (w : PopelineAfter N d) :
    |popelineRow N b c d x - kept x * popelineMean (PopelineRay x) N| ≤
      initialMean N (popelineError K m N) + popelineError K m N x := by
  let g := fun y => kept x * kept y * flag (PopelineRay x y)
  have f : kept x * popelineMean (PopelineRay x) N = scale * initialMean N g := by
    rw [popelineMean,initialMean,initialMean,mul_left_comm,← mul_div_assoc,mul_sum]
    refine congrArg (scale * ·) (congrArg (· / (N:ℝ)) (sum_congr rfl fun y _ => ?_))
    dsimp [g]
    ring
  rw [popelineRow,f]
  exact popeline_mean_diff n fun y _ => popeline_kernel l
    (fun p q => a _ _ p q _ (u x y)) (v x y) (w x y)

lemma popeline_pair_error (n : 0 < N)
    (a : ∀ i j, Timely K m i → Timely K m j →
      ∀ t ≥ verdictTime N, (PopelineMet t i j ↔ Same i j))
    (h : ∀ x, |popelineMean (PopelineRay x) N - rayLevel x| < ε)
    {b c d : ℕ → ℕ → ℕ} (u : PopelineAfter N b) (v : PopelineAfter N c)
    (w : PopelineAfter N d) :
    |popelinePair N b c d - scale * initialMean N (fun x => kept x * rayLevel x)| ≤
      initialMean N (popelineError K m N) + (initialMean N (popelineError K m N) + ε) := by
  apply popeline_mean_diff n
  intro x l
  have g : |kept x * popelineMean (PopelineRay x) N - kept x * rayLevel x| ≤ ε := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (kept_range _).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (kept_range _).2).trans (h x).le
  exact (abs_sub_le _ (kept x * popelineMean (PopelineRay x) N) _).trans
    ((add_le_add (popeline_inner n l a u v w) g).trans_eq (by ring))

end CollatzConjecture.Ceiling.KeptComponentLaw

namespace CollatzConjecture.Ceiling.KeptComponentLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight RayAccounting OddTableSquare
open MaximalOccupation (sample_flag)
open LifetimeProductLaw RestoredEntranceSquares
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


/-- The square limit from one finite sample with all three dates
    chosen separately on each ordered pair. -/
theorem popeline_square (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ b c d, PopelineAfter N b → PopelineAfter N c → PopelineAfter N d →
      |popelinePair N b c d - raySquare| < ε := by
  let δ := ε/8
  have p : 0 < δ := by unfold δ; positivity
  obtain ⟨K,C,r⟩ := low_clock δ p
  obtain ⟨B,h⟩ := popeline_bot K
  filter_upwards [log_eventually (C+B),clock_unspent _ p,popeline_uniform p,
    Metric.tendsto_nhds.mp popeline_outer _ p,eventually_gt_atTop 0]
    with N l a t q n
  intro b c d u v w
  let m := 11*Nat.log 2 N+C
  have g : ∀ i j, Timely K m i → Timely K m j →
      ∀ t ≥ verdictTime N, (PopelineMet t i j ↔ Same i j) := by
    intro i j fi fj t l₁
    exact popeline_cut h fi fj (by unfold m; unfold verdictTime at l₁; omega)
  have f : ∀ x, |popelineMean (PopelineRay x) N - rayLevel x| < δ :=
    fun x => t _ (popeline_stable x)
  rw [Real.dist_eq] at q
  refine lt_of_le_of_lt (abs_sub_le _ _ _ |>.trans
    (add_le_add (popeline_pair_error n g f u v w) q.le)) ?_
  have z : initialMean N (popelineError K m N) ≤ δ + δ :=
    (popeline_err n C (r N)).trans (add_le_add a.le le_rfl)
  unfold δ at *
  linarith only [e,z]

noncomputable def popelineSample (N : ℕ) :=
  popelinePair N (fun _ _ => verdictTime N) (fun _ _ => verdictTime N)
    (fun _ _ => verdictTime N)

theorem popeline_sample :
    Tendsto popelineSample atTop (𝓝 raySquare) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  filter_upwards [popeline_square e] with N h
  rw [Real.dist_eq]
  exact h _ _ _ (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)

end CollatzConjecture.Ceiling.KeptComponentLaw
