import Collatz.Community.Ledger.SummableDilationError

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
# Summable direction imbalance even with changing tests

Compare x and 3*x+2 on 2^k <= x < 2^(k+1), with cost divided by
2^k * sqrt(k). A test f is any [0,1]-valued shortcut invariant.

* dogwood_band. One summable majorant for the absolute imbalance
  of every interval and every test.
* dogwood_weight. This majorant still sums with the extra factor
  (1+log_2 k)^a for every 0 <= a < 1/2.
* dogwood_moving and dogwood_series. Even use a new test g_x at
  each x. Charge one plus twice the total variation in sup norm.
  The absolute values of the signed octave costs are summable
  if that charge is O((1+log_2 k)^a), with the same range of a.

The tests can be different after every observation on every octave.
Use parity and SummableDilationError for each prefix. Apply finite
summation by parts in x to pay just for changes of the test.
Absolute values are taken after adding the signed differences on
an interval or octave. The sum of absolute differences is separate.
-/

namespace CollatzConjecture.Ceiling.SummableIntervalImbalance
open Finset Filter Topology InvariantDensity TaoDensity SummableDilationError RelativeEndpointTripling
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


def dogwoodIndex (k : ℕ) := Nat.log 4 (k/10)

noncomputable def dogwoodRate (k : ℕ) :=
  pecanWeight (dogwoodIndex k) / 4^dogwoodIndex k

lemma dogwood_pos (k : ℕ) : 0 < dogwoodRate k :=
  div_pos (pecan_pos _) (by positivity)

lemma dogwood_upper (k : ℕ) : k < 40*4^dogwoodIndex k := by
  have v := Nat.lt_pow_succ_log_self (by decide : 1 < 4) (k/10)
  rw [pow_succ'] at v
  unfold dogwoodIndex
  omega

lemma dogwood_lower (a : 10 ≤ k) : 10*(2^dogwoodIndex k)^2 ≤ k := by
  rw [← pow_mul,mul_comm _ 2,pow_mul,show (2:ℕ)^2 = 4 by decide]
  have v : 4^dogwoodIndex k ≤ k/10 := Nat.pow_log_le_self _ (by omega)
  omega

lemma dogwood_log (k : ℕ) : 1+Nat.log 2 k ≤ 6*(dogwoodIndex k+1) := by
  by_cases z : k = 0
  · simp [z,dogwoodIndex]
  have t : k < 2^(6+2*dogwoodIndex k) := by
    refine (dogwood_upper k).trans_le ?_
    rw [pow_add,pow_mul,show (2:ℕ)^2 = 4 by decide]
    exact Nat.mul_le_mul_right _ (by decide)
  have v := Nat.log_lt_of_lt_pow z t
  omega

lemma dogwood_late (M : ℕ) : ∀ᶠ k : ℕ in atTop, M ≤ dogwoodIndex k := by
  filter_upwards [eventually_ge_atTop (40*4^M)] with k b
  exact le_of_not_gt (fun h => (dogwood_upper k).not_ge
    ((Nat.mul_le_mul_left 40 (Nat.pow_le_pow_right (by decide) h.le)).trans b))

end CollatzConjecture.Ceiling.SummableIntervalImbalance

namespace CollatzConjecture.Ceiling.SummableIntervalImbalance
open Finset Filter Topology InvariantDensity TaoDensity SummableDilationError RelativeEndpointTripling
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


lemma dogwood_group {a : ℝ} (u : 0 ≤ a) (S : Finset ℕ) (m : ℕ) :
    ∑ k ∈ S with dogwoodIndex k = m, (1+(Nat.log 2 k:ℝ))^a*dogwoodRate k ≤
      40*(6:ℝ)^a*(((m:ℝ)+1)^a*pecanWeight m) := by
  let T := S.filter fun k => dogwoodIndex k = m
  have v : T ⊆ range (40*4^m) := by
    intro k h
    rw [mem_range,← (mem_filter.mp h).2]
    exact dogwood_upper k
  have b : (T.card:ℝ) ≤ 40*4^m := by
    exact_mod_cast (card_le_card v).trans (card_range _).le
  calc ∑ k ∈ T, (1+(Nat.log 2 k:ℝ))^a*dogwoodRate k
    _ ≤ ∑ _k ∈ T, (6*((m:ℝ)+1))^a*(pecanWeight m/4^m) := by
      refine sum_le_sum fun k h => ?_
      rw [dogwoodRate,(mem_filter.mp h).2]
      refine mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) ?_ u) (div_nonneg (pecan_pos _).le (by positivity))
      rw [← (mem_filter.mp h).2]
      exact_mod_cast dogwood_log k
    _ ≤ (40*4^m)*((6*((m:ℝ)+1))^a*(pecanWeight m/4^m)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right b
        (mul_nonneg (by positivity) (div_nonneg (pecan_pos _).le (by positivity)))
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      field_simp

theorem dogwood_weight {a : ℝ} (u : 0 ≤ a) (v : a < 1/2) :
    Summable fun k : ℕ => (1+(Nat.log 2 k:ℝ))^a*dogwoodRate k := by
  have t := pecan_power u (show 2*a < 1 by linarith)
  simp only [Real.rpow_one] at t
  have y := t.mul_left (40*(6:ℝ)^a)
  refine summable_of_sum_range_le (c:=∑' m : ℕ, 40*(6:ℝ)^a*(((m:ℝ)+1)^a*pecanWeight m))
    (fun k => mul_nonneg (by positivity) (dogwood_pos k).le) ?_
  intro n
  let S := range n
  have p : ∀ i ∈ S, dogwoodIndex i ∈ S.image dogwoodIndex := fun i h => mem_image_of_mem _ h
  rw [← sum_fiberwise_of_maps_to p]
  exact (sum_le_sum fun m _ => dogwood_group u S m).trans
    (y.sum_le_tsum _ (fun j _ => mul_nonneg (by positivity)
      (mul_nonneg (by positivity) (pecan_pos j).le)))

theorem dogwood_summable : Summable dogwoodRate := by
  simpa only [Real.rpow_zero,one_mul] using
    dogwood_weight (le_refl (0:ℝ)) (by norm_num)

end CollatzConjecture.Ceiling.SummableIntervalImbalance

namespace CollatzConjecture.Ceiling.SummableIntervalImbalance
open Finset Filter Topology InvariantDensity TaoDensity SummableDilationError RelativeEndpointTripling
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


lemma dogwood_split (h : BalsamStable f) (N : ℕ) :
    (∑ x ∈ range (2*N), f x) =
      (∑ x ∈ range N, f x) + (∑ x ∈ range N, f (3*x+2)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have u := weir_even (fun _ => f) 0 0 N
    have v := weir_odd (fun _ => f) 0 0 N
    simp only [balsam_read h] at u v
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ,sum_range_succ,u,v]
    ring

lemma dogwood_sum (h : BalsamStable f) (p : 0 < N) :
    ∑ x ∈ range N, (f x - f (3*x+2)) = 2*(N:ℝ)*(Av f N - Av f (2*N)) := by
  unfold Av
  rw [dogwood_split h,sum_sub_distrib,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  ring

lemma dogwood_width (v : 10 ≤ k) :
    (2:ℝ)^dogwoodIndex k ≤ Real.sqrt k := by
  have b := dogwood_lower v
  apply Real.le_sqrt_of_sq_le
  exact_mod_cast (show (2^dogwoodIndex k)^2 ≤ k by omega)

lemma dogwood_scale (p : 0 ≤ W) (c : 0 < C) (y : 0 < X) (v : X ≤ Y)
    (u : X*|Z| ≤ C*W) :
    |Z| ≤ C*(W/X^2)*Y := by
  apply (mul_le_mul_iff_right₀ y).mp
  refine u.trans ?_
  calc C*W
    _ = X*(C*(W/X^2)*X) := by field_simp
    _ ≤ _ := by gcongr

end CollatzConjecture.Ceiling.SummableIntervalImbalance

namespace CollatzConjecture.Ceiling.SummableIntervalImbalance
open Finset Filter Topology InvariantDensity TaoDensity SummableDilationError RelativeEndpointTripling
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


lemma dogwood_prefix :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ k : ℕ in atTop, ∀ N, 2^k ≤ N → N ≤ 2^(k+1) →
    ∀ f, BalsamStable f →
    |∑ x ∈ range N, (f x-f (3*x+2))| ≤ B*dogwoodRate k*(2^k * Real.sqrt k) := by
  obtain ⟨M,C,c,t⟩ := pecan_double
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [dogwood_late M,eventually_ge_atTop 10] with k a v N n w f h
  have b := t (dogwoodIndex k) a N ((Nat.pow_le_pow_right (by decide)
    (dogwood_lower v)).trans n) f h
  have u := dogwood_scale (pecan_pos _).le c (by positivity) (dogwood_width v) b
  rw [← pow_mul,mul_comm (dogwoodIndex k) 2,pow_mul,show (2:ℝ)^2 = 4 by norm_num] at u
  have l : (N:ℝ) ≤ 2*2^k := by rw [pow_succ'] at w;exact_mod_cast w
  have q : 0 < N := lt_of_lt_of_le (by positivity) n
  rw [dogwood_sum h q,abs_mul,
    abs_of_pos (by positivity : 0 < 2*(N:ℝ))]
  calc 2*(N:ℝ)*|Av f N - Av f (2*N)|
    _ ≤ 2*(2*2^k)*(C*dogwoodRate k*Real.sqrt k) :=
      mul_le_mul (by gcongr) u (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- The same summable majorant works for all invariant functions and subintervals. -/
theorem dogwood_band :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ k : ℕ in atTop, ∀ L N, 2^k ≤ L → L ≤ N → N ≤ 2^(k+1) →
    ∀ f, BalsamStable f →
    |∑ x ∈ Ico L N, (f x-f (3*x+2))| / (2^k * Real.sqrt k) ≤ B*dogwoodRate k := by
  obtain ⟨C,c,t⟩ := dogwood_prefix
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [t,eventually_ge_atTop 1] with k v e L N l u b f h
  rw [div_le_iff₀ (by positivity),sum_Ico_eq_sub _ u]
  refine (abs_sub ..).trans ?_
  linarith only [v L l (u.trans b) f h,v N (l.trans u) b f h]

end CollatzConjecture.Ceiling.SummableIntervalImbalance

namespace CollatzConjecture.Ceiling.SummableIntervalImbalance
open Finset Filter Topology InvariantDensity TaoDensity SummableDilationError RelativeEndpointTripling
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


noncomputable def dogwoodFlux (f : ℕ → ℝ) (x : ℕ) := f x-f (3*x+2)

/-- A bound for the change in signed count between two tests. -/
lemma dogwood_change
    (e : ∀ a, BalsamStable a → |∑ x ∈ S, dogwoodFlux a x| ≤ B)
    (u : BalsamStable f) (v : BalsamStable F) (h : ∀ z, |f z-F z| ≤ δ) :
    |(∑ x ∈ S, dogwoodFlux f x) - ∑ x ∈ S, dogwoodFlux F x| ≤ 2*δ*B := by
  by_cases z : δ = 0
  · have t : f = F := by
      funext i
      exact sub_eq_zero.mp (abs_nonpos_iff.mp (by rw [← z];exact h i))
    simp [t,z]
  have p := lt_of_le_of_ne ((abs_nonneg _).trans (h 0)) (Ne.symm z)
  let g (x : ℕ) := (f x-F x+δ)/(2*δ)
  have a : BalsamStable g := by
    intro x
    have d := abs_le.mp (h x)
    refine ⟨div_nonneg (by linarith) (by positivity),?_,?_⟩
    · exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    · unfold g
      rw [(u x).2.2,(v x).2.2]
  have t (x : ℕ) : dogwoodFlux f x-dogwoodFlux F x = 2*δ*dogwoodFlux g x := by
    unfold dogwoodFlux g
    field_simp
    ring
  simp only [← sum_sub_distrib,t,← mul_sum,abs_mul,abs_of_pos (by positivity : 0 < 2*δ)]
  exact mul_le_mul_of_nonneg_left (e g a) (by positivity)

end CollatzConjecture.Ceiling.SummableIntervalImbalance

namespace CollatzConjecture.Ceiling.SummableIntervalImbalance
open Finset Filter Topology InvariantDensity TaoDensity SummableDilationError RelativeEndpointTripling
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


lemma dogwood_abel (g : ℕ → ℕ → ℝ) (u : L ≤ N) :
    (∑ x ∈ Ico L N, dogwoodFlux (g x) x) =
    (∑ x ∈ Ico L N, dogwoodFlux (g N) x) +
    ∑ t ∈ Ico L N, ((∑ x ∈ Ico L (t+1), dogwoodFlux (g t) x) -
      ∑ x ∈ Ico L (t+1), dogwoodFlux (g (t+1)) x) := by
  induction N, u using Nat.le_induction with
  | base => simp
  | succ N h ih =>
    rw [sum_Ico_succ_top h,ih,sum_Ico_succ_top h,sum_Ico_succ_top h,
      sum_Ico_succ_top h,sum_Ico_succ_top h]
    ring

/-- Only variation in the first argument is charged. The second
argument is the integer at which the invariant test is evaluated. -/
def DogwoodBudget (k : ℕ) (g : ℕ → ℕ → ℝ) (W : ℝ) :=
  (∀ t, BalsamStable (g t)) ∧ ∃ d : ℕ → ℝ,
    (∀ t ∈ Ico (2^k) (2^(k+1)), ∀ z, |g t z-g (t+1) z| ≤ d t) ∧
    1+2*∑ t ∈ Ico (2^k) (2^(k+1)), d t ≤ W

lemma dogwood_osc (a : DogwoodBudget k g W) (p : 0 ≤ B)
    (e : ∀ N, 2^k ≤ N → N ≤ 2^(k+1) → ∀ f, BalsamStable f →
      |∑ x ∈ Ico (2^k) N, dogwoodFlux f x| ≤ B) :
    |∑ x ∈ Ico (2^k) (2^(k+1)), dogwoodFlux (g x) x| ≤ W*B := by
  obtain ⟨h,d,u,v⟩ := a
  have t := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ k)
  rw [dogwood_abel g t]
  refine (abs_add_le ..).trans ?_
  have l := mul_le_mul_of_nonneg_right v p
  rw [add_mul,one_mul,mul_assoc,sum_mul,mul_sum] at l
  refine le_trans (add_le_add (e _ t le_rfl _ (h _)) ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum ?_))) l
  intro i s
  rw [← mul_assoc]
  exact dogwood_change (e (i+1) (by have := (mem_Ico.mp s).1;omega) (mem_Ico.mp s).2)
    (h i) (h (i+1)) (u i s)

end CollatzConjecture.Ceiling.SummableIntervalImbalance

namespace CollatzConjecture.Ceiling.SummableIntervalImbalance
open Finset Filter Topology InvariantDensity TaoDensity SummableDilationError RelativeEndpointTripling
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


noncomputable def dogwoodCost (k : ℕ) (g : ℕ → ℕ → ℝ) :=
  (∑ x ∈ Ico (2^k) (2^(k+1)), dogwoodFlux (g x) x) / ((2:ℝ)^k * Real.sqrt k)

/-- Supremum over all adaptive tests with a prescribed variation budget.
One constant and one starting octave work for every budget. -/
theorem dogwood_moving :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ k : ℕ in atTop, ∀ W g, DogwoodBudget k g W →
      |dogwoodCost k g| ≤ W*(B*dogwoodRate k) := by
  obtain ⟨B,b,e⟩ := dogwood_band
  refine ⟨B,b,?_⟩
  filter_upwards [e,eventually_ge_atTop 1] with k v j W g a
  have t : 0 < (2:ℝ)^k * Real.sqrt k := by positivity
  rw [dogwoodCost,abs_div,abs_of_pos t,div_le_iff₀ t,mul_assoc]
  refine dogwood_osc a (mul_nonneg (mul_nonneg b.le (dogwood_pos _).le) t.le) ?_
  intro N l u f h
  exact (div_le_iff₀ t).mp (v (2^k) N le_rfl l u f h)

/-- The test may be chosen separately on each octave after seeing the data. -/
theorem dogwood_series {a : ℝ} (u : 0 ≤ a) (v : a < 1/2)
    (C : ℝ) (G : ℕ → ℕ → ℕ → ℝ)
    (h : ∀ᶠ k : ℕ in atTop, DogwoodBudget k (G k) (C*(1+(Nat.log 2 k:ℝ))^a)) :
    Summable fun k : ℕ => |dogwoodCost k (G k)| := by
  obtain ⟨B,_,e⟩ := dogwood_moving
  refine Summable.of_norm_bounded_eventually ((dogwood_weight u v).mul_left (C*B)) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [h,e] with k p t
  rw [Real.norm_eq_abs,abs_abs]
  exact (t _ _ p).trans (le_of_eq (by ring))

end CollatzConjecture.Ceiling.SummableIntervalImbalance
