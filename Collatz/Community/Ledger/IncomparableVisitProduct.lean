import Collatz.Community.Ledger.FirstContactHeight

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
# Maximal ordinary visits and products over incomparable targets

Part of the rectangle estimates n-c1c46c7f72 and n-c3d8b7e485,
following Matthew Hart's joint entropy question at
23af614bf68442b08f17790db862674c in Principia general.
Use the ordinary Collatz step, including the initial visit.

* pinwale_units bounds each initial-sample frequency at a unit
  target by an absolute multiple of its limiting density. The proof
  applies the maximal principle of MaximalOccupation at the
  corresponding shortcut target, with the time-zero correction.
* pinwale_envelope gives the same inequality plus 1/z at every
  positive z. For multiples of three divisibility suffices.
* pinwale_product gives C^k/k! for the product of k empirical
  frequencies on an antichain, with arbitrary initial-sample sizes
  selected separately. Split off multiples of three. Use disjointness
  for the other targets and AM-GM on the limiting densities.

No independence of visit events on one trajectory is assumed.
-/

namespace CollatzConjecture.Ceiling.IncomparableVisitProduct
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork FourthLevelFlux IntegerEntryTrace IntegerTritTrace MaximalOccupation FirstContactHeight
open RayAccounting hiding from_double
open Frontier hiding flag path_limit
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


/-- The extra shortcut hit at time zero is harmless for a unit. -/
lemma pinwale_test (a : ¬3 ∣ y) : PastTest (fun x => flag (Arrive y x)) := by
  refine ⟨fun _ => (flag_bounds _).1,?_,?_⟩
  · intro x
    dsimp only
    by_cases h : Arrive y (T x)
    · rw [flag_yes h,flag_yes (arrive_pre h),mul_one]
      exact factor_le _
    rw [flag_no h,mul_zero]
    exact (flag_bounds _).1
  intro x g
  dsimp only
  rw [arrive_step (show x ≠ y by rintro rfl; contradiction)]

lemma pinwale_odd (o : Odd y) : reachesTarget y = Arrive y := by
  funext x
  exact propext ⟨arrive_ordinary_odd o,georgette_ordinary⟩

lemma pinwale_via (r : Arrive y (T x)) : reachesTarget (2*y) x := by
  obtain ⟨i,rfl⟩ := r
  induction i generalizing x with
  | zero =>
    rw [Function.iterate_zero_apply]
    rcases Nat.even_or_odd x with ⟨a,rfl⟩|o
    · rw [← two_mul,T_even]
      exact ⟨0,rfl⟩
    exact ⟨1,by rw [Function.iterate_one,collatzStep,
      ite_eq_right (Nat.not_even_iff_odd.mpr o),T_odd o]⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    exact follows (T_collatz x) (ih (x:=T x))

lemma pinwale_arrival {b : ℕ → ℝ} (p : DensityList b) (y : ℕ) :
    Tendsto (positiveStartsFraction (Arrive y)) atTop (𝓝 (b (2*y))) :=
  same_density_outside (R:=y) (P:=reachesTarget (2*y)) (fun _ l =>
    ⟨from_double,fun t => pinwale_via ((arrive_step l.ne').mpr t)⟩) (p _)

lemma pinwale_target (p : DensityList f) (y : ℕ) :
    ∃ z, (¬3 ∣ y → ¬3 ∣ z) ∧ (∀ x, reachesTarget y x → Arrive z x) ∧
      Tendsto (positiveStartsFraction (Arrive z)) atTop (𝓝 (f y)) := by
  rcases Nat.even_or_odd y with ⟨z,e⟩|o
  · rw [← two_mul] at e
    subst y
    exact ⟨z,fun a b => a (dvd_mul_of_dvd_right b _),fun _ => from_double,pinwale_arrival p _⟩
  refine ⟨y,id,fun _ => arrive_ordinary_odd o,?_⟩
  rw [← pinwale_odd o]
  exact p y

lemma pinwale_nn (N z : ℕ) : 0 ≤ densitiesAt N z := by
  unfold densitiesAt predecessorFraction positiveStartsFraction
  positivity

theorem pinwale_units :
    ∃ B : ℝ, 0 < B ∧ ∀ f, DensityList f → ∀ {y : ℕ}, ¬3 ∣ y →
      ∀ N, densitiesAt N y ≤ B*f y := by
  obtain ⟨B,h,v⟩ := maximal_limit
  refine ⟨B,h,?_⟩
  intro f p y a N
  obtain ⟨z,g,b,c⟩ := pinwale_target p y
  have t := v _ (pinwale_test (g a)) (f y) (by simpa only [sample_flag] using c) N
  rw [sample_flag] at t
  exact (positiveStartsFraction_mono b N).trans t

end CollatzConjecture.Ceiling.IncomparableVisitProduct

namespace CollatzConjecture.Ceiling.IncomparableVisitProduct
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork FourthLevelFlux IntegerEntryTrace IntegerTritTrace MaximalOccupation FirstContactHeight
open RayAccounting hiding from_double
open Frontier hiding flag path_limit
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


lemma pinwale_divides (a : 3 ∣ z) (v : reachesTarget z x) : z ∣ x := by
  obtain ⟨i,e⟩ := v
  induction i generalizing x z with
  | zero =>
    rw [Function.iterate_zero_apply] at e
    exact e ▸ dvd_refl x
  | succ i ih =>
    rw [Function.iterate_succ_apply'] at e
    have r : collatzStep^[i] x = 2*z := by
      rw [collatzStep] at e
      split at e
      next h => rw [Nat.even_iff] at h; omega
      omega
    exact dvd_trans (dvd_mul_left _ _) (ih (z:=2*z) (by omega) r)

lemma pinwale_count (a : 3 ∣ z) (u : 0 < z) (N : ℕ) :
    ((range N).filter fun j => reachesTarget z (j+1)).card*z ≤ N := by
  have b : ((range N).filter fun j => reachesTarget z (j+1)) ⊆
      (Icc 1 (N/z)).image (fun j => z*j-1) := by
    intro x h
    obtain ⟨l,g⟩ := mem_filter.mp h
    obtain ⟨j,e⟩ := pinwale_divides a g
    refine mem_image.mpr ⟨j,mem_Icc.mpr ⟨Nat.pos_of_ne_zero ?_,?_⟩,by omega⟩
    · rintro rfl
      simp at e
    rw [Nat.le_div_iff_mul_le u,mul_comm,← e]
    exact mem_range.mp l
  have f := (card_le_card b).trans card_image_le
  rw [Nat.card_Icc,Nat.add_sub_cancel] at f
  exact (Nat.le_div_iff_mul_le u).mp f

lemma pinwale_multiple (a : 3 ∣ z) (u : 0 < z) (N : ℕ) :
    densitiesAt N z ≤ 1/(z:ℝ) := by
  unfold densitiesAt predecessorFraction positiveStartsFraction
  rcases N.eq_zero_or_pos with rfl|b
  · norm_num
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast pinwale_count a u N

/-- All positive targets, including multiples of three. -/
theorem pinwale_envelope :
    ∃ B : ℝ, 0 < B ∧ ∀ f, DensityList f → ∀ {z : ℕ}, 0 < z →
      ∀ N, densitiesAt N z ≤ B*f z + 1/(z:ℝ) := by
  obtain ⟨B,h,v⟩ := pinwale_units
  refine ⟨B,h,?_⟩
  intro f p z u N
  by_cases a : 3 ∣ z
  · exact (pinwale_multiple a u N).trans (le_add_of_nonneg_left (mul_nonneg h.le (visit_nonneg p z)))
  exact (v f p a N).trans (le_add_of_nonneg_right (by positivity))

end CollatzConjecture.Ceiling.IncomparableVisitProduct

namespace CollatzConjecture.Ceiling.IncomparableVisitProduct
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork FourthLevelFlux IntegerEntryTrace IntegerTritTrace MaximalOccupation FirstContactHeight
open RayAccounting hiding from_double
open Frontier hiding flag path_limit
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


/-- Distinct members cannot both be visited by the same start. -/
def PinwaleApart (S : Finset ℕ) : Prop :=
  ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → u ≠ v → ∀ a,
    reachesTarget u a → reachesTarget v a → False

lemma pinwale_apart_of (h : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ reachesTarget v u) :
    PinwaleApart S := by
  intro u r v s b a e g
  obtain ⟨_,j,k⟩ := ((reach_eventually a u).and (reach_eventually a v)).exists
  rcases inside_order (mem_path.mp (j.mpr e)) (mem_path.mp (k.mpr g)) with i|i
  · exact h u r v s b (path_hit i)
  exact h v s u r b.symm (path_hit i)

lemma pinwale_disjoint (h : PinwaleApart S) (N : ℕ) :
    ∑ u ∈ S, densitiesAt N u ≤ 1 := by
  unfold densitiesAt predecessorFraction
  simp_rw [← total_norm]
  rw [← sum_div]
  refine div_le_one_of_le₀ ?_ (by positivity)
  unfold total
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ Icc 1 N, (1:ℝ) := by
      refine sum_le_sum fun x _ => ?_
      by_cases g : ∃ u ∈ S, reachesTarget u x
      · obtain ⟨u,r,s⟩ := g
        rw [sum_eq_single_of_mem u r (fun v j b => flag_no (h j r b x · s)),flag_yes s]
      push Not at g
      rw [sum_eq_zero (fun u r => flag_no (g u r))]
      norm_num
    _ = _ := by simp [Nat.card_Icc]

theorem pinwale_sum (p : DensityList f) (h : PinwaleApart S) :
    ∑ u ∈ S, f u ≤ 1 :=
  le_of_tendsto' (tendsto_finsetSum S (fun u _ => p u)) (pinwale_disjoint h)

lemma pinwale_simplex (a : ∀ u ∈ S, 0 ≤ f u) (b : ∑ u ∈ S, f u ≤ B) :
    (∏ u ∈ S, f u) * (S.card.factorial : ℝ) ≤ B ^ S.card := by
  rcases eq_empty_or_nonempty S with rfl|e
  · simp
  have n := card_pos.mpr e
  have d : 0 < (S.card:ℝ) := by exact_mod_cast n
  have m := Real.geom_mean_le_arith_mean S (fun _ => 1) f
    (by intros; norm_num) (by simpa using d) a
  simp only [Real.rpow_one,sum_const,nsmul_eq_mul,mul_one,one_mul] at m
  have v := prod_nonneg a
  have g := pow_le_pow_left₀ (Real.rpow_nonneg v _) (m.trans
    (div_le_div_of_nonneg_right b d.le)) S.card
  rw [Real.rpow_inv_natCast_pow v n.ne',div_pow,le_div_iff₀ (by positivity)] at g
  exact le_trans (mul_le_mul_of_nonneg_left (show (S.card.factorial:ℝ) ≤ (S.card:ℝ)^S.card
    by exact_mod_cast Nat.factorial_le_pow _) v) g

end CollatzConjecture.Ceiling.IncomparableVisitProduct

namespace CollatzConjecture.Ceiling.IncomparableVisitProduct
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork FourthLevelFlux IntegerEntryTrace IntegerTritTrace MaximalOccupation FirstContactHeight
open RayAccounting hiding from_double
open Frontier hiding flag path_limit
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


lemma pinwale_factorial (a : ∀ u ∈ S, 0 < u) : S.card.factorial ≤ ∏ u ∈ S, u := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert x S g ih =>
    have b : x ∉ S := fun h => (g x h).false
    have d : insert x S ⊆ Icc 1 x := by
      intro u h
      refine mem_Icc.mpr ⟨a u h,?_⟩
      rcases mem_insert.mp h with rfl|e
      · exact le_rfl
      exact (g _ e).le
    have j := card_le_card d
    rw [Nat.card_Icc,Nat.add_sub_cancel,card_insert_of_notMem b] at j
    rw [card_insert_of_notMem b,Nat.factorial_succ,prod_insert b]
    exact Nat.mul_le_mul j (ih fun u h => a u (mem_insert_of_mem h))

lemma pinwale_dilute (a : ∀ u ∈ S, 0 < u) (b : ∀ u ∈ S, 3 ∣ u) (m : ℕ → ℕ) :
    (∏ u ∈ S, densitiesAt (m u) u) * (S.card.factorial:ℝ) ≤ 1 := by
  have g : (S.card.factorial:ℝ) ≤ ∏ u ∈ S, (u:ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast pinwale_factorial a
  refine le_trans (mul_le_mul_of_nonneg_left g
    (prod_nonneg fun u _ => pinwale_nn (m u) u)) ?_
  rw [← prod_mul_distrib]
  calc
    _ ≤ ∏ _ ∈ S, (1:ℝ) := by
      gcongr with u h
      · exact fun u _ => mul_nonneg (pinwale_nn _ _) (by positivity)
      exact (le_div_iff₀ (by exact_mod_cast a u h : (0:ℝ) < u)).mp
        (pinwale_multiple (b u h) (a u h) _)
    _ = _ := by simp


lemma pinwale_combine {j k : ℕ} (a : 1 ≤ B) (e : j + k = n)
    (b : 0 ≤ X) (c : 0 ≤ Y) (g : X * (j.factorial:ℝ) ≤ 1)
    (f : Y * (k.factorial:ℝ) ≤ B ^ k) :
    X * Y * (n.factorial:ℝ) ≤ (2*B)^n := by
  have v := Nat.choose_mul_factorial_mul_factorial (show j ≤ n by omega)
  rw [show n-j=k by omega] at v
  have w : (n.choose j:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast Nat.choose_le_two_pow n j
  have l := pow_le_pow_right₀ a (show k ≤ n by omega)
  calc
    _ = (n.choose j:ℝ) * (X * (j.factorial:ℝ)) * (Y * (k.factorial:ℝ)) := by
      rw [← v]; push_cast; ring
    _ ≤ (2:ℝ)^n * 1 * B^n := by gcongr; exact f.trans l
    _ = _ := by rw [mul_pow,mul_one]

end CollatzConjecture.Ceiling.IncomparableVisitProduct

namespace CollatzConjecture.Ceiling.IncomparableVisitProduct
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork FourthLevelFlux IntegerEntryTrace IntegerTritTrace MaximalOccupation FirstContactHeight
open RayAccounting hiding from_double
open Frontier hiding flag path_limit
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


/-- The box side for each incomparable target can be chosen independently.
In particular, no moment estimate on common sample sizes intervenes. -/
theorem pinwale_product :
    ∃ B : ℝ, 0 < B ∧ ∀ f, DensityList f → ∀ S : Finset ℕ,
      (∀ u ∈ S, 0 < u) → PinwaleApart S → ∀ m : ℕ → ℕ,
        (∏ u ∈ S, densitiesAt (m u) u) * (S.card.factorial:ℝ) ≤ B ^ S.card := by
  obtain ⟨C,c,h⟩ := pinwale_units
  refine ⟨2*(C+1),by positivity,?_⟩
  intro f p S a b m
  let A := S.filter fun u => 3 ∣ u
  let G := S.filter fun u => ¬3 ∣ u
  have y : PinwaleApart G := fun _ u _ v => b (mem_filter.mp u).1 (mem_filter.mp v).1
  have g : (∑ u ∈ G, densitiesAt (m u) u) ≤ C+1 := by
    calc
      _ ≤ ∑ u ∈ G, C*f u :=
        sum_le_sum fun u r => h f p (mem_filter.mp r).2 _
      _ = C * ∑ u ∈ G, f u := (mul_sum ..).symm
      _ ≤ C*1 := mul_le_mul_of_nonneg_left (pinwale_sum p y) c.le
      _ ≤ _ := by linarith
  have d := pinwale_dilute (S:=A) (fun u r => a u (mem_filter.mp r).1)
    (fun _ r => (mem_filter.mp r).2) m
  have e := pinwale_simplex (S:=G) (f:=fun u => densitiesAt (m u) u)
    (fun _ _ => pinwale_nn ..) g
  rw [← prod_filter_mul_prod_filter_not S (fun u => 3 ∣ u)]
  exact pinwale_combine (by linarith : 1 ≤ C+1) (card_filter_add_card_filter_not _)
    (prod_nonneg fun _ _ => pinwale_nn ..) (prod_nonneg fun _ _ => pinwale_nn ..) d e

end CollatzConjecture.Ceiling.IncomparableVisitProduct
