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
# Two heights and the truncation error in the sign at 4

Continuing FirstContactHeight after Matthew Hart's square argument.
See Principia general 86374ec446794bef822c493686c2786c.
Use full ordinary paths and the two events of CommonOrbitPower.
For a sample 1,...,N let its obstruction be the empirical probability
of an infinite common path plus twice the empirical probability of a
shared stem entering a different cycle. Each sample has its own value.

* linalon_cover. All common charges of starts through R are covered
  through K iff every first noncyclic contact and every last entrance
  into a cycle from outside is covered. For the latter use only
  diagonal pairs, even for paths entering different cycles.
* linalon_upper and linalon_point. The limiting error in the sign is
  at most a constant times 2^(-n) if heights fit through R = 2^(20 n).
  A gate above 3R+1 gives one negative increment of magnitude at
  least 1/(C (4R+1))^2, with C the odd unit floor constant.
* linalon_rates and linalon_scale. A power saving in the sign error,
  a pointwise saving on just its increments, and polynomial height
  bounds are equivalent. Also a prescribed-scale version.
* linalon_finite and linalon_exact. The same upper is uniform over
  every finite sample. An empirical error below the cost of one
  ordered pair vanishes and certifies full coverage on that sample.
* linalon_samples. Some power saving on the limiting error iff some
  power saving uniform over all samples. Equivalently a polynomial
  height suffices for exact empirical equality at dyadic sizes.

These concern the truncation in height only. No rate of convergence
in sample size, no height upper, no vanishing of the obstruction and
no decision procedure for infinite paths is claimed.
-/

namespace CollatzConjecture.Ceiling.UniformSignError
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CommonOrbitTwentieth CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover MovingOddLevels LocalBalanceSupport IntegerEntryTrace FirstContactHeight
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

/-- Last entrance into any cycle after a start through R.
Starting on the cycle itself incurs no entrance. -/
def LinalonGates (R K : ℕ) :=
  ∀ x ≤ R, ∀ u, reachesTarget u x → ¬Cyclic u → Cyclic (collatzStep u) → collatzStep u ≤ K

/-- A negative charge in the common set is a last entrance of
the first path. The second path must also use this entrance. -/
lemma linalon_door (t : delta (Common x y) z < 0) :
    ∃ u, reachesTarget u x ∧ reachesTarget u y ∧
      ¬Cyclic u ∧ Cyclic z ∧ collatzStep u = z := by
  have a : Cyclic z := by_contra fun g => t.not_ge (delta_transient g x y)
  have e : ¬Set.InjOn collatzStep (feeders (Common x y) z) :=
    fun d => t.not_ge (delta_nonneg_of_inj d)
  unfold Set.InjOn at e
  push Not at e
  obtain ⟨u,i,v,j,q,d⟩ := e
  obtain ⟨p,h⟩ := feeder_iff.mp i
  obtain ⟨r,g⟩ := feeder_iff.mp j
  by_cases b : Cyclic u
  · exact ⟨v,r.1,r.2,fun c => d (b.injective c q),a,g⟩
  exact ⟨u,p.1,p.2,b,a,h⟩

lemma linalon_double (t : reachesTarget u x) (q : ¬Cyclic u)
    (a : Cyclic (collatzStep u)) : delta (Common x x) (collatzStep u) < 0 := by
  obtain ⟨j,m,c,v⟩ := loom_cycle a
  have s : u ∈ Common x x := ⟨t,t⟩
  have b := common_step s
  have d : 1 < (feeders (Common x x) (collatzStep u)).card :=
    one_lt_card.mpr ⟨u,feeder_iff.mpr ⟨s,rfl⟩,j,
      feeder_iff.mpr ⟨common_forward b v,loom_par.mp m⟩,fun h => q (h.symm ▸ c)⟩
  rw [delta_card,flag_yes b,sub_neg]
  exact_mod_cast d

end CollatzConjecture.Ceiling.UniformSignError

namespace CollatzConjecture.Ceiling.UniformSignError
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CommonOrbitTwentieth CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover MovingOddLevels LocalBalanceSupport IntegerEntryTrace FirstContactHeight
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

lemma linalon_row (a : x ≤ R) (b : y ≤ R) :
    Common x y ∈ commonRows (range (R+1)) :=
  mem_image.mpr ⟨(x,y),mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr a),
    mem_range.mpr (Nat.lt_succ_iff.mpr b)⟩,rfl⟩

/-- Two types of height suffice to cover all charges on low pairs.
The second only uses diagonal pairs. -/
theorem linalon_cover (R K : ℕ) :
    CoversCharges R (range (K+1)) ↔ GeorgetteBound R K ∧ LinalonGates R K := by
  constructor
  · intro l
    constructor
    · intro x a y b z t
      exact Nat.lt_succ_iff.mp (mem_range.mp (l _ (linalon_row a b) z t.ne'))
    intro x a u r q c
    exact Nat.lt_succ_iff.mp (mem_range.mp (l _ (linalon_row a a) _ (linalon_double r q c).ne))
  rintro ⟨h,g⟩ s m z t
  obtain ⟨⟨x,y⟩,d,rfl⟩ := mem_image.mp m
  have b := mem_product.mp d
  have v : x ≤ R := Nat.lt_succ_iff.mp (mem_range.mp b.1)
  have w : y ≤ R := Nat.lt_succ_iff.mp (mem_range.mp b.2)
  refine mem_range.mpr (Nat.lt_succ_iff.mpr ?_)
  rcases t.lt_or_gt with a|a
  · obtain ⟨u,i,_,j,c,rfl⟩ := linalon_door a
    exact g x v u i j c
  exact h x v y w z a

lemma linalon_price (p : DensityList f) (k : 4 ≤ K) :
    selectedExcess (range (K+1)) f = targetExcess K f := by
  have m : 4 ∈ range (K+1) := mem_range.mpr (Nat.lt_succ_iff.mpr k)
  rw [selectedExcess,targetExcess,← sum_erase_add _ _ m,canvas_four p,abs_neg,
    abs_of_nonneg (sq_nonneg _)]
  ring

theorem linalon_upper (p : DensityList f) {μ : (Set ℕ → Prop) → ℝ} (h : CommonLaw μ) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n → ∀ R ≥ 2^(20*n)-1, ∀ K ≥ 4,
      GeorgetteBound R K → LinalonGates R K →
        0 ≤ obstruction μ - targetExcess K f ∧ obstruction μ - targetExcess K f ≤ B/2^n := by
  obtain ⟨A,a,b⟩ := crag_common_list h
  refine ⟨2*A,by positivity,fun n i R j K k c g => ?_⟩
  have d := selected_interval p h ((linalon_cover R K).mpr ⟨c,g⟩)
  rw [linalon_price p k] at d
  rw [mul_div_assoc]
  exact ⟨d.1,d.2.trans (mul_le_mul_of_nonneg_left (b n i R j).2 (by norm_num))⟩

end CollatzConjecture.Ceiling.UniformSignError

namespace CollatzConjecture.Ceiling.UniformSignError
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CommonOrbitTwentieth CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover MovingOddLevels LocalBalanceSupport IntegerEntryTrace FirstContactHeight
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

/-- A high entrance is charged even if there is no noncyclic
merger of different low starts nearby. -/
theorem linalon_point (c : DahliaFloor C) (p : DensityList f)
    (a : x ≤ R) (r : reachesTarget u x) (q : ¬Cyclic u) (b : Cyclic (collatzStep u))
    (h : 3*R+1 < collatzStep u) :
    1 ≤ (C * (4*(R:ℝ)+1))^2 * (-targetBalance f (collatzStep u)) := by
  have v : R < u := by
    simp only [collatzStep,Nat.even_iff] at h
    split at h <;> omega
  have w := georgette_mass c p a v r
  have e := c.1
  have j := w.trans (mul_le_mul_of_nonneg_left (loom_fee p rfl q b) (by positivity))
  rw [felt_cycle p b,neg_neg,← mul_pow]
  exact one_le_pow₀ j

theorem linalon_lower (c : DahliaFloor C) (p : DensityList f)
    (k : 3*R+1 ≤ K) (m : ∀ z, K < z → (C*(4*(R:ℝ)+1))^2 * |targetBalance f z| < 1) :
    GeorgetteBound R K ∧ LinalonGates R K := by
  constructor
  · apply georgette_lower c p k
    intro z l
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)).trans_lt
      ((m z l).trans (by norm_num))
  intro x a u r q b
  by_contra! h
  exact (m _ h).not_ge ((linalon_point c p a r q b (k.trans_lt h)).trans
    (mul_le_mul_of_nonneg_left (neg_le_abs _) (sq_nonneg _)))

/-- The measured loss in a single position is paid out of the
remaining sign error, regardless of which kind of path caused it. -/
theorem linalon_single (p : DensityList f) {μ : (Set ℕ → Prop) → ℝ} (h : CommonLaw μ)
    (k : 4 ≤ K) (l : K < z) :
    |targetBalance f z| ≤ obstruction μ - targetExcess K f := by
  have q : insert z (range (K+1)) ⊆ range (z+1) :=
    insert_subset (mem_range.mpr (by omega)) (range_mono (by omega))
  have g : (∑ u ∈ insert z (range (K+1)), |targetBalance f u|) ≤
      ∑ u ∈ range (z+1), |targetBalance f u| :=
    sum_le_sum_of_subset_of_nonneg q fun _ _ _ => abs_nonneg _
  rw [sum_insert (by rw [mem_range]; omega : z ∉ range (K+1))] at g
  have w := head_le_obstruction p h (k.trans l.le)
  rw [← linalon_price p k]
  rw [← linalon_price p (k.trans l.le)] at w
  unfold selectedExcess at *
  linarith only [g,w]

end CollatzConjecture.Ceiling.UniformSignError

namespace CollatzConjecture.Ceiling.UniformSignError
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CommonOrbitTwentieth CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover MovingOddLevels LocalBalanceSupport IntegerEntryTrace FirstContactHeight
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

theorem linalon_small (p : DensityList f) :
    ∀ᶠ n : ℕ in atTop, ∀ K, 3*2^n+1 ≤ K →
      (∀ z, K < z → |targetBalance f z| ≤ 1/(2:ℝ)^(3*n)) → GeorgetteBound (2^n) K ∧ LinalonGates (2^n) K := by
  obtain ⟨C,c⟩ := dahlia_floor
  have e := c.1
  have u : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [u.eventually (eventually_gt_atTop (25*C^2))] with n a
  intro K k t
  apply linalon_lower c p k
  intro z l
  have r : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  have w : (C*(4*((2^n:ℕ):ℝ)+1))^2 ≤ 25*C^2*((2:ℝ)^n)^2 := by
    push_cast
    calc
      _ ≤ (C*(5*(2:ℝ)^n))^2 := by gcongr; linarith
      _ = _ := by ring
  refine (mul_le_mul_of_nonneg_left (t z l) (sq_nonneg _)).trans_lt ?_
  refine (mul_le_mul_of_nonneg_right w (by positivity : 0 ≤ 1/(2:ℝ)^(3*n))).trans_lt ?_
  rw [mul_comm 3 n,pow_mul,mul_one_div]
  apply (div_lt_iff₀ (by positivity)).mpr
  nlinarith only [mul_lt_mul_of_pos_right a (by positivity : 0 < ((2:ℝ)^n)^2)]

/-- The convergence rate of the actual sign at 4 is tested by
the two kinds of height alone. -/
theorem linalon_transfer (p : DensityList f) {μ : (Set ℕ → Prop) → ℝ} (h : CommonLaw μ) :
    ∀ᶠ n : ℕ in atTop, ∀ K ≥ 4,
      (GeorgetteBound (2^(40*n)) K → LinalonGates (2^(40*n)) K →
        obstruction μ - targetExcess K f ≤ 1/2^n) ∧
      (3*2^n+1 ≤ K → (∀ z, K < z → |targetBalance f z| ≤ 1/(2:ℝ)^(3*n)) →
        GeorgetteBound (2^n) K ∧ LinalonGates (2^n) K) := by
  obtain ⟨B,_,b⟩ := linalon_upper p h
  have v : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [linalon_small p,v.eventually (eventually_ge_atTop B),
    eventually_ge_atTop 1] with n q u l
  intro K k
  refine ⟨fun a g => ?_,q K⟩
  have e : 2^(20*(2*n))-1 ≤ (2:ℕ)^(40*n) := by
    rw [show 20*(2*n) = 40*n by omega]
    exact Nat.sub_le _ _
  refine (b (2*n) (by omega) _ e K k a g).2.trans ?_
  rw [two_mul,pow_add]
  exact (div_le_div_of_nonneg_right u (by positivity : 0 ≤ (2:ℝ)^n * 2^n)).trans_eq (by field_simp)

end CollatzConjecture.Ceiling.UniformSignError

namespace CollatzConjecture.Ceiling.UniformSignError
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CommonOrbitTwentieth CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover MovingOddLevels LocalBalanceSupport IntegerEntryTrace FirstContactHeight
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

def LinalonHeight :=
  ∃ d : ℕ, ∀ᶠ n : ℕ in atTop, GeorgetteBound (2^n) (2^(d*n)) ∧ LinalonGates (2^n) (2^(d*n))

def LinalonPower (f : ℕ → ℝ) (μ : (Set ℕ → Prop) → ℝ) :=
  ∃ d : ℕ, ∀ᶠ n : ℕ in atTop, 4 ≤ (2:ℕ)^(d*n) ∧
    obstruction μ - targetExcess (2^(d*n)) f ≤ 1/2^n

def LinalonPointwise (f : ℕ → ℝ) :=
  ∃ d : ℕ, ∀ᶠ n : ℕ in atTop, ∀ z, 2^(d*n) < z → |targetBalance f z| ≤ 1/(2:ℝ)^n

lemma linalon_large (n : ℕ) : 4 ≤ 3*(2:ℕ)^n+1 := by
  have : 0 < (2:ℕ)^n := by positivity
  omega

lemma linalon_larger (v : LinalonGates R K) (h : K ≤ N) : LinalonGates R N :=
  fun x a u r q b => (v x a u r q b).trans h

theorem linalon_power (p : DensityList f) {μ : (Set ℕ → Prop) → ℝ} (h : CommonLaw μ) :
    LinalonHeight → LinalonPower f μ := by
  rintro ⟨d,e⟩
  refine ⟨d*40+3,?_⟩
  filter_upwards [linalon_transfer p h,(georgette_shift (by decide : 0 < 40)).eventually e,
    eventually_ge_atTop 1] with n q g a
  rw [Nat.add_mul,Nat.mul_assoc]
  have k : 4 ≤ (2:ℕ)^(d*(40*n)+3*n) := (linalon_large n).trans
    ((georgette_large a).trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have l : (2:ℕ)^(d*(40*n)) ≤ 2^(d*(40*n)+3*n) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨k,(q _ k).1 (georgette_larger g.1 l) (linalon_larger g.2 l)⟩

theorem linalon_height (p : DensityList f) (b : LinalonPointwise f) :
    LinalonHeight := by
  obtain ⟨d,h⟩ := b
  refine ⟨d*3+3,?_⟩
  filter_upwards [linalon_small p,(georgette_shift (by decide : 0 < 3)).eventually h,
    eventually_ge_atTop 1] with n q g a
  rw [Nat.add_mul,Nat.mul_assoc]
  refine q _ ((georgette_large a).trans (Nat.pow_le_pow_right (by decide) (by omega)))
    (fun z k => g z ?_)
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) k

lemma linalon_pointwise (p : DensityList f) {μ : (Set ℕ → Prop) → ℝ} (h : CommonLaw μ)
    (b : LinalonPower f μ) : LinalonPointwise f := by
  obtain ⟨d,e⟩ := b
  exact ⟨d,e.mono fun _ k _ z => (linalon_single p h k.1 z).trans k.2⟩

/-- Power rate for the full sign, including negative gates,
is equivalent to a pointwise upper on the increments. -/
theorem linalon_rates (p : DensityList f) {μ : (Set ℕ → Prop) → ℝ} (h : CommonLaw μ) :
    (LinalonHeight ↔ LinalonPower f μ) ∧ (LinalonPower f μ ↔ LinalonPointwise f) :=
  ⟨⟨linalon_power p h,fun b => linalon_height p (linalon_pointwise p h b)⟩,
   ⟨linalon_pointwise p h,fun b => linalon_power p h (linalon_height p b)⟩⟩

end CollatzConjecture.Ceiling.UniformSignError

namespace CollatzConjecture.Ceiling.UniformSignError
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CommonOrbitTwentieth CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover MovingOddLevels LocalBalanceSupport IntegerEntryTrace FirstContactHeight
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

/-- All-log and more general prescribed scales. The same cutoff
is used on all three sides. A lower height assumption only makes
the converse ignore possible initial steps. -/
theorem linalon_scale (p : DensityList f) {μ : (Set ℕ → Prop) → ℝ} (h : CommonLaw μ)
    (H : ℕ → ℕ) (l : ∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop, 3*2^(d*n)+1 ≤ H n) :
    ((∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop,
          GeorgetteBound (2^(d*n)) (H n) ∧ LinalonGates (2^(d*n)) (H n)) ↔
      (∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop, obstruction μ - targetExcess (H n) f ≤ 1/2^(d*n))) ∧
    ((∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop, obstruction μ - targetExcess (H n) f ≤ 1/2^(d*n)) ↔
      (∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop, ∀ z, H n < z → |targetBalance f z| ≤ 1/(2:ℝ)^(d*n))) := by
  have a : (∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop,
          GeorgetteBound (2^(d*n)) (H n) ∧ LinalonGates (2^(d*n)) (H n)) →
      (∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop, obstruction μ - targetExcess (H n) f ≤ 1/2^(d*n)) := by
    intro w d g
    filter_upwards [(georgette_shift g).eventually (linalon_transfer p h),
      w (40*d) (by positivity),l d g] with n q b c
    rw [Nat.mul_assoc] at b
    exact (q (H n) ((linalon_large _).trans c)).1 b.1 b.2
  have e : (∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop, obstruction μ - targetExcess (H n) f ≤ 1/2^(d*n)) →
      (∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop, ∀ z, H n < z → |targetBalance f z| ≤ 1/(2:ℝ)^(d*n)) := by
    intro w d g
    filter_upwards [w d g,l d g] with n q c
    exact fun _ z => (linalon_single p h ((linalon_large _).trans c) z).trans q
  have b : (∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop, ∀ z, H n < z → |targetBalance f z| ≤ 1/(2:ℝ)^(d*n)) →
      (∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop,
          GeorgetteBound (2^(d*n)) (H n) ∧ LinalonGates (2^(d*n)) (H n)) := by
    intro w d g
    filter_upwards [(georgette_shift g).eventually (linalon_small p),l d g,
      w (3*d) (by positivity)] with n q v c
    rw [Nat.mul_assoc] at c
    exact q (H n) v c
  exact ⟨⟨a,b ∘ e⟩,⟨e,a ∘ b⟩⟩

end CollatzConjecture.Ceiling.UniformSignError

namespace CollatzConjecture.Ceiling.UniformSignError
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CommonOrbitTwentieth CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover MovingOddLevels LocalBalanceSupport IntegerEntryTrace FirstContactHeight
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

/-- Use all positive starts up to N with no time cutoff. -/
noncomputable def linalonError (K N : ℕ) :=
  observation N Set.Infinite + 2*observation N OtherFork - targetExcess K (densitiesAt N)

lemma linalon_identity (k : 4 ≤ K) (N : ℕ) :
    linalonError K N = mean N (fun s => points s - selectedSum (range (K+1)) s) := by
  have t : selectedExcess (range (K+1)) (densitiesAt N) = targetExcess K (densitiesAt N) := by
    have m : 4 ∈ range (K+1) := mem_range.mpr (Nat.lt_succ_iff.mpr k)
    rw [selectedExcess,targetExcess,← sum_erase_add _ _ m,reference,abs_neg,
      abs_of_nonneg (sq_nonneg _)]
    ring
  rw [summary_selected,t,linalonError]

lemma linalon_zero (v : CoversCharges R (range (K+1))) (k : 4 ≤ K) (l : N ≤ R) :
    linalonError K N = 0 := by
  rw [linalon_identity k,mean]
  refine div_eq_zero_iff.mpr (Or.inl (sum_eq_zero ?_))
  intro t m
  have e := mem_product.mp m
  have a := (mem_Icc.mp e.1).2.trans l
  have b := (mem_Icc.mp e.2).2.trans l
  exact sub_eq_zero.mpr (price_selected v (not_not.mpr (linalon_row a b))).symm

/-- All sample sizes at once, including those smaller than the
collection of reference paths. Each uses its own obstruction. -/
theorem linalon_finite :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n → ∀ R ≥ 2^(20*n)-1, ∀ K ≥ 4,
      GeorgetteBound R K → LinalonGates R K → ∀ N,
        0 ≤ linalonError K N ∧ linalonError K N ≤ B/2^n := by
  obtain ⟨A,a,b⟩ := crag_finite_list
  refine ⟨2*A,by positivity,fun n i R j K k c g N => ?_⟩
  have v := (linalon_cover R K).mpr ⟨c,g⟩
  by_cases q : N ≤ R
  · rw [linalon_zero v k q]
    exact ⟨le_rfl,by positivity⟩
  rw [linalon_identity k,mul_div_assoc]
  have d := selected_bound v N
  exact ⟨d.1,d.2.trans (mul_le_mul_of_nonneg_left (b n i N (by omega) R j) (by norm_num))⟩

end CollatzConjecture.Ceiling.UniformSignError

namespace CollatzConjecture.Ceiling.UniformSignError
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CommonOrbitTwentieth CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover MovingOddLevels LocalBalanceSupport IntegerEntryTrace FirstContactHeight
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

lemma linalon_start (m : reachesTarget z x) (t : 0 < z) : 1 ≤ x := by
  by_contra! p
  have q : x = 0 := by omega
  subst x
  obtain ⟨i,rfl⟩ := m
  have e : collatzStep^[i] 0 = 0 :=
    Function.iterate_fixed (show collatzStep 0 = 0 by decide) i
  omega

lemma linalon_miss (q : K < z) (d : delta (Common x y) z ≠ 0) :
    1 ≤ points (Common x y) - selectedSum (range (K+1)) (Common x y) := by
  have e := selected_le (insert z (range (K+1))) x y
  unfold selectedSum at *
  rw [sum_insert (by rw [mem_range]; omega : z ∉ range (K+1))] at e
  have b := delta_large d
  linarith only [e,b]

theorem linalon_integral (k : 4 ≤ K) (d : ¬CoversCharges N (range (K+1))) :
    1/(N:ℝ)^2 ≤ linalonError K N := by
  unfold CoversCharges at d
  push Not at d
  obtain ⟨s,m,z,v,g⟩ := d
  obtain ⟨⟨x,y⟩,b,rfl⟩ := mem_image.mp m
  have a := mem_product.mp b
  rw [mem_range] at g
  have w : z ∈ Common x y := by
    by_contra h
    exact v (delta_absent h)
  have e : (x,y) ∈ square N := mem_product.mpr
    ⟨mem_Icc.mpr ⟨linalon_start w.1 (by omega),Nat.lt_succ_iff.mp (mem_range.mp a.1)⟩,
      mem_Icc.mpr ⟨linalon_start w.2 (by omega),Nat.lt_succ_iff.mp (mem_range.mp a.2)⟩⟩
  rw [linalon_identity k,mean]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  exact (linalon_miss (by omega : K < z) v).trans
    (single_le_sum (f:=fun t : ℕ × ℕ => points (Common t.1 t.2) -
      selectedSum (range (K+1)) (Common t.1 t.2))
      (fun t _ => sub_nonneg.mpr (selected_le ..)) e)

/-- An exact criterion on a finite sample. An error below one
ordered pair means all low contacts and gates have been included. -/
theorem linalon_exact (k : 4 ≤ K) (l : 1 ≤ N) :
    (linalonError K N < 1/(N:ℝ)^2 ↔ GeorgetteBound N K ∧ LinalonGates N K) ∧
    (linalonError K N = 0 ↔ GeorgetteBound N K ∧ LinalonGates N K) := by
  rw [← linalon_cover]
  have z : (0:ℝ) < 1/(N:ℝ)^2 := by positivity
  have d : linalonError K N < 1/(N:ℝ)^2 → CoversCharges N (range (K+1)) :=
    fun m => by_contra fun v => m.not_ge (linalon_integral k v)
  exact ⟨⟨d,fun v => (linalon_zero v k le_rfl).trans_lt z⟩,
    ⟨fun v => d (v.trans_lt z),fun v => linalon_zero v k le_rfl⟩⟩

end CollatzConjecture.Ceiling.UniformSignError

namespace CollatzConjecture.Ceiling.UniformSignError
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CommonOrbitTwentieth CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover MovingOddLevels LocalBalanceSupport IntegerEntryTrace FirstContactHeight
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

def LinalonUniform :=
  ∃ d : ℕ, ∀ᶠ n : ℕ in atTop, 4 ≤ (2:ℕ)^(d*n) ∧
    ∀ N, linalonError (2^(d*n)) N ≤ 1/(2:ℝ)^n

def LinalonExact :=
  ∃ d : ℕ, ∀ᶠ n : ℕ in atTop, 4 ≤ (2:ℕ)^(d*n) ∧
    linalonError (2^(d*n)) (2^n) = 0

/-- Uniform in every empirical sample, including arbitrarily
large ones. No rate of convergence to natural densities is used. -/
theorem linalon_uniform (a : LinalonHeight) : LinalonUniform := by
  obtain ⟨B,_,b⟩ := linalon_finite
  obtain ⟨d,e⟩ := a
  refine ⟨d*40+3,?_⟩
  have v : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [v.eventually (eventually_ge_atTop B),
    (georgette_shift (by decide : 0 < 40)).eventually e,eventually_ge_atTop 1] with n u g i
  rw [Nat.add_mul,Nat.mul_assoc]
  have k : 4 ≤ (2:ℕ)^(d*(40*n)+3*n) := (linalon_large n).trans
    ((georgette_large i).trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have l : (2:ℕ)^(d*(40*n)) ≤ 2^(d*(40*n)+3*n) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have w : 2^(20*(2*n))-1 ≤ (2:ℕ)^(40*n) := by
    rw [show 20*(2*n) = 40*n by omega]
    exact Nat.sub_le _ _
  refine ⟨k,fun N => (b (2*n) (by omega) _ w _ k
    (georgette_larger g.1 l) (linalon_larger g.2 l) N).2.trans ?_⟩
  rw [two_mul,pow_add]
  exact (div_le_div_of_nonneg_right u (by positivity : 0 ≤ (2:ℝ)^n * 2^n)).trans_eq (by field_simp)

lemma linalon_limit (p : DensityList f) {μ : (Set ℕ → Prop) → ℝ} (h : CommonLaw μ)
    (k : 4 ≤ K) : Tendsto (linalonError K) atTop (𝓝 (obstruction μ - targetExcess K f)) :=
  (difference_limit p h k).congr (fun N => (linalon_identity k N).symm)

theorem linalon_samples (p : DensityList f) {μ : (Set ℕ → Prop) → ℝ} (h : CommonLaw μ) :
    (LinalonPower f μ ↔ LinalonUniform) ∧ (LinalonPower f μ ↔ LinalonExact) := by
  have a := (linalon_rates p h).1
  constructor
  · refine ⟨fun b => linalon_uniform (a.mpr b),?_⟩
    rintro ⟨d,e⟩
    exact ⟨d,e.mono fun _ k => ⟨k.1,le_of_tendsto' (linalon_limit p h k.1) k.2⟩⟩
  rw [← a]
  constructor
  · intro b
    obtain ⟨d,e⟩ := linalon_uniform b
    refine ⟨d*3,?_⟩
    filter_upwards [(georgette_shift (by decide : 0 < 3)).eventually e,
      eventually_ge_atTop 1] with n c i
    rw [Nat.mul_assoc]
    have w := linalon_exact c.1 (show 1 ≤ (2:ℕ)^n from one_le_pow₀ (by decide))
    refine ⟨c.1,w.2.mpr (w.1.mp ((c.2 _).trans_lt ?_))⟩
    push_cast
    rw [← pow_mul]
    exact one_div_lt_one_div_of_lt (by positivity)
      (pow_lt_pow_right₀ (by norm_num) (by omega))
  rintro ⟨d,e⟩
  exact ⟨d,e.mono fun n c => (linalon_exact c.1 (show 1 ≤ (2:ℕ)^n from one_le_pow₀ (by decide))).2.mp c.2⟩

end CollatzConjecture.Ceiling.UniformSignError
