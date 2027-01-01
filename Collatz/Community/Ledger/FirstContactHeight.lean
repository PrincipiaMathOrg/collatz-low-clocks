import Collatz.Community.Ledger.VisitThresholdIndex
import Collatz.Community.Ledger.CommonOrbitTwentieth
import Collatz.Community.Ledger.LocalBalanceSupport
import Collatz.Community.Ledger.MovingOddLevels
import Collatz.Community.Ledger.MaximalOccupation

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
# Hart's first contacts and power decay of the positive balances

Following Matthew Hart and Alfred Rossi in Principia general
984ee58b62144e48a310ef47be621957, ee77c1ea6ea94f56b55a49898e0c0b1e.
Uses the CommonOrbitPower identities n-6b1d5bc4b2, the twentieth
power estimate n-e8ce172576 and the floor in MovingOddLevels.
Only the direct square criterion is proved here.

Count the first shared vertex with no shared predecessor. Arrival
dates are independent. If the only intersection is a cycle, no
vertex is counted. Use ordinary visit masses, including time zero.

* georgette_upper. Suppose starts at most R = 2^(20 n) have no
  such first meeting above K, n positive. On every finite list above
  K, the sum of positive square balances is at most B / 2^n.
* georgette_point. A meeting above 3R+1 gives a single positive
  balance at least 2 / (C (4R+1))^2. Both parents of this vertex
  admit a small odd unit ancestor. This also covers starts divisible
  by three and arbitrary lengths of path.
* georgette_match. For K at least R the corresponding absence at
  shortcut height K equals ordinary absence at height 2K.
* georgette_rates and georgette_shortcut. Polynomial first-meeting
  heights are equivalent to power decay on the whole positive tail,
  and also to just pointwise power decay of positive balances.
* georgette_scale, georgette_log. The analogue with every inverse
  power of the logarithm, or an arbitrary sufficiently fast cutoff.

These are implications between open bounds. They assume no entropy
formula, and do not bound how high paths climb prior to meeting.
-/

namespace CollatzConjecture.Ceiling.FirstContactHeight
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CommonOrbitTwentieth CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover MovingOddLevels LocalBalanceSupport IntegerEntryTrace
open RayAccounting (visit_along visit_nonneg)
open MaximalOccupation (from_double arrive_ordinary_odd)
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

/-- No positive common head above K among starts through R. A
positive head is a first noncyclic meeting, with the two arrival
dates allowed to differ. -/
def GeorgetteBound (R K : ℕ) :=
  ∀ x ≤ R, ∀ y ≤ R, ∀ z, 0 < delta (Common x y) z → z ≤ K

def GeorgetteTail (f : ℕ → ℝ) (K : ℕ) (ε : ℝ) :=
  ∀ S : Finset ℕ, (∀ z ∈ S, K < z) → ∑ z ∈ S, max (targetBalance f z) 0 ≤ ε

/-- Only the positive heads of the selected low paths can obstruct
the bound on an arbitrary list of noncyclic targets. -/
lemma georgette_list (p : DensityList f)
    {μ : (Set ℕ → Prop) → ℝ} (h : CommonLaw μ)
    (v : ∀ z ∈ S, ∀ x ≤ R, ∀ y ≤ R, delta (Common x y) z ≤ 0) :
    ∑ z ∈ S, max (targetBalance f z) 0 ≤ 2*μ (OutsideRows R) := by
  obtain ⟨A,_,a⟩ := select_charges R
  let G := S.filter fun z => 0 < targetBalance f z
  have b : CoversCharges R (A \ G) := by
    intro s u z l
    refine mem_sdiff.mpr ⟨a _ u _ l,fun g => ?_⟩
    obtain ⟨m,q⟩ := mem_filter.mp g
    have d : ¬Cyclic z := by
      intro c
      rw [felt_cycle p c] at q
      exact q.not_ge (neg_nonpos.mpr (sq_nonneg _))
    obtain ⟨⟨x,y⟩,c,rfl⟩ := mem_image.mp u
    have t := mem_product.mp c
    exact l (le_antisymm (v z m x (Nat.lt_succ_iff.mp (mem_range.mp t.1))
      y (Nat.lt_succ_iff.mp (mem_range.mp t.2))) (delta_transient d x y))
  have g : G \ (A \ G) = G := by
    ext z
    simp only [Finset.mem_sdiff]
    tauto
  have w := (omitted_charge p h b G).trans (selected_interval p h b).2
  rw [g] at w
  refine le_trans (le_of_eq ?_) w
  unfold G
  rw [sum_filter]
  refine sum_congr rfl fun z _ => ?_
  split
  next l => rw [max_eq_left l.le,abs_of_pos l]
  next l => rw [max_eq_right (not_lt.mp l)]

theorem georgette_upper (p : DensityList f) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n → ∀ R ≥ 2^(20*n)-1, ∀ K,
      GeorgetteBound R K → GeorgetteTail f K (B/2^n) := by
  obtain ⟨μ,h⟩ := common_law
  obtain ⟨A,a,b⟩ := crag_common_list h
  refine ⟨2*A,by positivity,fun n u R v K k S s => ?_⟩
  have w (z : ℕ) (m : z ∈ S) (x : ℕ) (q : x ≤ R) (y : ℕ) (d : y ≤ R) :
      delta (Common x y) z ≤ 0 := le_of_not_gt fun l => (s z m).not_ge (k x q y d z l)
  rw [mul_div_assoc]
  exact (georgette_list p h w).trans (mul_le_mul_of_nonneg_left (b n u R v).2 (by norm_num))

end CollatzConjecture.Ceiling.FirstContactHeight

namespace CollatzConjecture.Ceiling.FirstContactHeight
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CommonOrbitTwentieth CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover MovingOddLevels LocalBalanceSupport IntegerEntryTrace
open RayAccounting (visit_along visit_nonneg)
open MaximalOccupation (from_double arrive_ordinary_odd)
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

/-- An orbit reaching above its initial range has passed the first
odd step. Replace the input to that step by 4x+1 if necessary, so
the visit is funded by an odd unit of size at most 4R+1. -/
lemma georgette_lift (a : x ≤ R) (h : R < collatzStep^[n] x) :
    ∃ y : ℕ, Odd y ∧ ¬3 ∣ y ∧ y ≤ 4*R+1 ∧ reachesTarget (collatzStep^[n] x) y := by
  induction n generalizing x with
  | zero =>
    rw [Function.iterate_zero_apply] at h
    omega
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    by_cases q : Odd x
    · have r : collatzStep x = 3*x+1 := by
        rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr q)]
      have b : Odd (canvasOdd x) ∧ ¬3 ∣ canvasOdd x ∧ canvasOdd x ≤ 4*R+1 := by
        rw [Nat.odd_iff] at q ⊢
        unfold canvasOdd
        split <;> omega
      have j : reachesTarget (canvasAt x) (canvasOdd x) := by
        refine ⟨1,?_⟩
        change collatzStep (canvasOdd x) = _
        rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr b.1)]
        rfl
      rw [r]
      exact ⟨_,b.1,b.2.1,b.2.2,follows (follows j (canvas_at q).2.2) ⟨n,rfl⟩⟩
    have d : collatzStep x ≤ R := by
      simp only [collatzStep,Nat.even_iff]
      rw [Nat.odd_iff] at q
      split <;> omega
    exact ih d h

lemma georgette_mass (c : DahliaFloor C) (p : DensityList f)
    (a : x ≤ R) (h : R < u) (r : reachesTarget u x) :
    1 ≤ C * (4*(R:ℝ)+1) * f u := by
  obtain ⟨i,rfl⟩ := r
  obtain ⟨y,o,d,l,b⟩ := georgette_lift a h
  have v : (0:ℝ) < y := by exact_mod_cast o.pos
  have g : (y:ℝ) ≤ 4*(R:ℝ)+1 := by exact_mod_cast l
  have w := (div_le_iff₀ v).mp (c.2 _ p y o d)
  have e := c.1
  refine w.trans ?_
  calc
    _ ≤ C*f y*(4*(R:ℝ)+1) := mul_le_mul_of_nonneg_left g
      (mul_nonneg e.le (visit_nonneg p y))
    _ = C*(4*(R:ℝ)+1)*f y := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (visit_along p b) (by positivity)

end CollatzConjecture.Ceiling.FirstContactHeight

namespace CollatzConjecture.Ceiling.FirstContactHeight
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CommonOrbitTwentieth CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover MovingOddLevels LocalBalanceSupport IntegerEntryTrace
open RayAccounting (visit_along visit_nonneg)
open MaximalOccupation (from_double arrive_ordinary_odd)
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

lemma georgette_parent (a : x ≤ R) (h : 3*R+1 < z) (r : reachesTarget z x) :
    ∃ u, R < u ∧ reachesTarget u x ∧ collatzStep u = z := by
  obtain ⟨i,q⟩ := r
  cases i with
  | zero =>
    rw [Function.iterate_zero_apply] at q
    omega
  | succ i =>
    rw [Function.iterate_succ_apply'] at q
    refine ⟨_,?_,⟨i,rfl⟩,q⟩
    rw [collatzStep] at q
    split at q <;> omega

lemma georgette_cross (r : collatzStep u = z) (q : collatzStep v = z) (d : u ≠ v) :
    (Odd u ∧ z = 3*u+1 ∧ v = 2*z) ∨ (Odd v ∧ z = 3*v+1 ∧ u = 2*z) := by
  simp only [collatzStep,Nat.even_iff,Nat.odd_iff] at r q ⊢
  split at r <;> split at q <;> omega

lemma georgette_pair (p : DensityList f) (n : ¬Cyclic z)
    (r : collatzStep u = z) (q : collatzStep v = z) (d : u ≠ v) :
    targetBalance f z = 2*f u*f v := by
  rcases georgette_cross r q d with ⟨o,rfl,rfl⟩|⟨o,rfl,rfl⟩
  · exact canvas_product p o n
  rw [canvas_product p o n,entrance]
  ring

/-- A single high head forces both parents to carry a low-start
unit price. -/
theorem georgette_point (c : DahliaFloor C) (p : DensityList f)
    (a : x ≤ R) (b : y ≤ R) (h : 3*R+1 < z) (g : 0 < delta (Common x y) z) :
    2 ≤ (C * (4*(R:ℝ)+1))^2 * targetBalance f z := by
  have n : ¬Cyclic z := fun t => g.not_ge (delta_periodic t x y)
  have m : z ∈ Common x y := by
    by_contra v
    exact g.ne' (delta_absent v)
  obtain ⟨u,l,r,q⟩ := georgette_parent a h m.1
  obtain ⟨v,j,s,t⟩ := georgette_parent b h m.2
  have d : u ≠ v := by
    rintro rfl
    exact g.not_ge (delta_nonpos_of_feeder ⟨u,feeder_iff.mpr ⟨⟨r,s⟩,q⟩⟩)
  have w := georgette_mass c p a l r
  have k := georgette_mass c p b j s
  rw [georgette_pair p n q t d]
  nlinarith only [mul_le_mul w k zero_le_one (zero_le_one.trans w)]

end CollatzConjecture.Ceiling.FirstContactHeight

namespace CollatzConjecture.Ceiling.FirstContactHeight
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CommonOrbitTwentieth CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover MovingOddLevels LocalBalanceSupport IntegerEntryTrace
open RayAccounting (visit_along visit_nonneg)
open MaximalOccupation (from_double arrive_ordinary_odd)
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

/-- A pointwise upper suffices on every height above K. -/
theorem georgette_lower (c : DahliaFloor C) (p : DensityList f)
    (k : 3*R+1 ≤ K) (m : ∀ z, K < z → (C*(4*(R:ℝ)+1))^2 * targetBalance f z < 2) :
    GeorgetteBound R K := by
  intro x a y b z g
  exact le_of_not_gt fun h => (m z h).not_ge (georgette_point c p a b (k.trans_lt h) g)

lemma georgette_single (h : GeorgetteTail f K ε) (k : K < z) :
    targetBalance f z ≤ ε := by
  have b := h {z} (fun x m => by rwa [mem_singleton.mp m])
  rw [sum_singleton] at b
  exact (le_max_left ..).trans b

lemma georgette_larger (v : GeorgetteBound R K) (h : K ≤ N) : GeorgetteBound R N :=
  fun x a y b z g => (v x a y b z g).trans h

lemma georgette_weaker (v : GeorgetteTail f K ε) (h : K ≤ N) (b : ε ≤ δ) :
    GeorgetteTail f N δ :=
  fun S l => (v S (fun z m => h.trans_lt (l z m))).trans b

theorem georgette_small (p : DensityList f) :
    ∀ᶠ n : ℕ in atTop, ∀ K, 3*2^n+1 ≤ K →
      (∀ z, K < z → targetBalance f z ≤ 1/(2:ℝ)^(3*n)) → GeorgetteBound (2^n) K := by
  obtain ⟨C,c⟩ := dahlia_floor
  have e := c.1
  have u : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [u.eventually (eventually_gt_atTop (25*C^2))] with n a
  intro K k t
  apply georgette_lower c p k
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
  nlinarith only [mul_lt_mul_of_pos_right a (by positivity : 0 < ((2:ℝ)^n)^2),
    (by positivity : 0 < ((2:ℝ)^n)^3)]

end CollatzConjecture.Ceiling.FirstContactHeight

namespace CollatzConjecture.Ceiling.FirstContactHeight
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CommonOrbitTwentieth CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover MovingOddLevels LocalBalanceSupport IntegerEntryTrace
open RayAccounting (visit_along visit_nonneg)
open MaximalOccupation (from_double arrive_ordinary_odd)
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

/-- Usable at any height. In one direction the whole tail is
controlled. In the converse direction a bound at single sites
suffices. -/
theorem georgette_transfer (p : DensityList f) :
    ∀ᶠ n : ℕ in atTop, ∀ K,
      (GeorgetteBound (2^(40*n)) K → GeorgetteTail f K (1/2^n)) ∧
      (3*2^n+1 ≤ K → (∀ z, K < z → targetBalance f z ≤ 1/(2:ℝ)^(3*n)) →
        GeorgetteBound (2^n) K) := by
  obtain ⟨B,_,b⟩ := georgette_upper p
  have v : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [georgette_small p,v.eventually (eventually_ge_atTop B),
    eventually_ge_atTop 1] with n q u l
  intro K
  refine ⟨fun h => ?_,q K⟩
  have e : 2^(20*(2*n))-1 ≤ (2:ℕ)^(40*n) := by
    rw [show 20*(2*n) = 40*n by omega]
    exact Nat.sub_le _ _
  apply georgette_weaker (b (2*n) (by omega) _ e K h) le_rfl
  rw [two_mul,pow_add]
  exact (div_le_div_of_nonneg_right u (by positivity : 0 ≤ (2:ℝ)^n * 2^n)).trans_eq (by field_simp)

/-- A polynomial bound on ordinary first meetings, written at
dyadic inputs. The definition does not presume they ever meet. -/
def GeorgettePolynomial :=
  ∃ d : ℕ, ∀ᶠ n : ℕ in atTop, GeorgetteBound (2^n) (2^(d*n))

def GeorgettePower (f : ℕ → ℝ) :=
  ∃ d : ℕ, ∀ᶠ n : ℕ in atTop, GeorgetteTail f (2^(d*n)) (1/2^n)

def GeorgettePointwise (f : ℕ → ℝ) :=
  ∃ d : ℕ, ∀ᶠ n : ℕ in atTop, ∀ z, 2^(d*n) < z → targetBalance f z ≤ 1/(2:ℝ)^n

lemma georgette_shift (a : 0 < k) : Tendsto (fun n : ℕ => k*n) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n a) tendsto_id

lemma georgette_large (l : 1 ≤ n) : 3*2^n+1 ≤ (2:ℕ)^(3*n) := by
  calc
    _ ≤ 4*(2:ℕ)^n := by
      have : 0 < (2:ℕ)^n := by positivity
      omega
    _ = 2^(2+n) := by rw [pow_add]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem georgette_power (p : DensityList f) :
    GeorgettePolynomial → GeorgettePower f := by
  rintro ⟨d,h⟩
  refine ⟨d*40,?_⟩
  filter_upwards [georgette_transfer p,(georgette_shift (by decide : 0 < 40)).eventually h]
    with n q g
  rw [Nat.mul_assoc]
  exact (q _).1 g

end CollatzConjecture.Ceiling.FirstContactHeight

namespace CollatzConjecture.Ceiling.FirstContactHeight
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CommonOrbitTwentieth CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover MovingOddLevels LocalBalanceSupport IntegerEntryTrace
open RayAccounting (visit_along visit_nonneg)
open MaximalOccupation (from_double arrive_ordinary_odd)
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

lemma georgette_pointwise (b : GeorgettePower f) : GeorgettePointwise f := by
  obtain ⟨d,h⟩ := b
  exact ⟨d,h.mono fun _ k _ z => georgette_single k z⟩

theorem georgette_polynomial (p : DensityList f) (b : GeorgettePointwise f) :
    GeorgettePolynomial := by
  obtain ⟨d,h⟩ := b
  refine ⟨d*3+3,?_⟩
  filter_upwards [georgette_small p,(georgette_shift (by decide : 0 < 3)).eventually h,
    eventually_ge_atTop 1] with n q g a
  rw [Nat.add_mul,Nat.mul_assoc]
  refine q _ ((georgette_large a).trans (Nat.pow_le_pow_right (by decide) (by omega)))
    (fun z k => g z ?_)
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) k

/-- Hart's rate criterion at dyadic sizes on the ordinary graph.
Only an upper on the individual balances is needed for the converse. -/
theorem georgette_rates (p : DensityList f) :
    (GeorgettePolynomial ↔ GeorgettePower f) ∧ (GeorgettePower f ↔ GeorgettePointwise f) :=
  ⟨⟨georgette_power p,fun h => georgette_polynomial p (georgette_pointwise h)⟩,
   ⟨georgette_pointwise,fun h => georgette_power p (georgette_polynomial p h)⟩⟩

/-- Take the same height K(n) in each statement. If it eventually
dominates every ordinary exponential, all exponential savings in n
are equivalent on the two sides. K(n) = 2^(2^n) gives the all-log
version. No monotonicity of K is necessary. -/
theorem georgette_every (p : DensityList f) (H : ℕ → ℕ)
    (l : ∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop, 3*2^(d*n)+1 ≤ H n) :
    (∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop, GeorgetteBound (2^(d*n)) (H n)) ↔
      (∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop, GeorgetteTail f (H n) (1/2^(d*n))) := by
  constructor
  · intro h d g
    filter_upwards [(georgette_shift g).eventually (georgette_transfer p),
      h (40*d) (by positivity)] with n a b
    rw [Nat.mul_assoc] at b
    exact (a (H n)).1 b
  intro h d g
  filter_upwards [(georgette_shift g).eventually (georgette_small p),l d g,
    h (3*d) (by positivity)] with n a b c
  rw [Nat.mul_assoc] at c
  exact a (H n) b fun _ t => georgette_single c t

end CollatzConjecture.Ceiling.FirstContactHeight

namespace CollatzConjecture.Ceiling.FirstContactHeight
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CommonOrbitTwentieth CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover MovingOddLevels LocalBalanceSupport IntegerEntryTrace
open RayAccounting (visit_along visit_nonneg)
open MaximalOccupation (from_double arrive_ordinary_odd)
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

/-- Shortcut first common site with no shared predecessor. Reaching
any shared cycle gives the corresponding cyclic predecessor, so the
site here is noncyclic. -/
def GeorgetteMeet (x y z : ℕ) :=
  Arrive z x ∧ Arrive z y ∧ ∀ u, Arrive u x → Arrive u y → T u ≠ z

def GeorgetteShort (R K : ℕ) :=
  ∀ x ≤ R, ∀ y ≤ R, ∀ z, GeorgetteMeet x y z → z ≤ K

lemma georgette_ordinary (h : Arrive z x) : reachesTarget z x := by
  obtain ⟨i,rfl⟩ := h
  exact exists_collatzIterate_eq_shortcutIterate i x

lemma georgette_double (l : x < z) (h : Arrive z x) : reachesTarget (2*z) x := by
  obtain ⟨i,q⟩ := h
  cases i with
  | zero =>
    rw [Function.iterate_zero_apply] at q
    exact (l.ne q).elim
  | succ i =>
    rw [Function.iterate_succ_apply'] at q
    have r := georgette_ordinary (x:=x) (z:=T^[i] x) ⟨i,rfl⟩
    rw [← q]
    rcases Nat.even_or_odd (T^[i] x) with ⟨u,t⟩|o
    · rw [← two_mul] at t
      rw [t,T_even]
      rwa [t] at r
    rw [T_odd o]
    refine follows r ⟨1,?_⟩
    change collatzStep (T^[i] x) = _
    rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr o)]

lemma georgette_feeder (l : x < z) (k : y < z) :
    (feeders (Common x y) (2*z)).Nonempty ↔
      ∃ u, Arrive u x ∧ Arrive u y ∧ T u = z := by
  constructor
  · rintro ⟨u,h⟩
    obtain ⟨⟨a,b⟩,q⟩ := feeder_iff.mp h
    rcases Nat.even_or_odd u with ⟨v,rfl⟩|o
    · rw [← two_mul] at a b q
      rw [show collatzStep (2*v) = v by simp [collatzStep]] at q
      subst v
      exact ⟨_,from_double a,from_double b,T_even _⟩
    rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr o)] at q
    exact ⟨u,arrive_ordinary_odd o a,arrive_ordinary_odd o b,by have := T_odd o; omega⟩
  rintro ⟨u,a,b,q⟩
  rcases Nat.even_or_odd u with ⟨v,rfl⟩|o
  · rw [← two_mul,T_even] at q
    subst v
    rw [← two_mul] at a b
    have j : 2*(2*z) ∈ Common x y :=
      ⟨georgette_double (by omega) a,georgette_double (by omega) b⟩
    exact ⟨_,feeder_iff.mpr ⟨j,by simp [collatzStep]⟩⟩
  refine ⟨u,feeder_iff.mpr ⟨⟨georgette_ordinary a,georgette_ordinary b⟩,?_⟩⟩
  rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr o),← T_odd o,q]

end CollatzConjecture.Ceiling.FirstContactHeight

namespace CollatzConjecture.Ceiling.FirstContactHeight
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CommonOrbitTwentieth CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover MovingOddLevels LocalBalanceSupport IntegerEntryTrace
open RayAccounting (visit_along visit_nonneg)
open MaximalOccupation (from_double arrive_ordinary_odd)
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

lemma georgette_equiv (l : x < z) (k : y < z) :
    0 < delta (Common x y) (2*z) ↔ GeorgetteMeet x y z := by
  constructor
  · intro h
    have m : 2*z ∈ Common x y := by
      by_contra v
      exact h.ne' (delta_absent v)
    exact ⟨from_double m.1,from_double m.2,fun u a b q =>
       h.not_ge (delta_nonpos_of_feeder ((georgette_feeder l k).mpr ⟨u,a,b,q⟩))⟩
  rintro ⟨a,b,c⟩
  have m : 2*z ∈ Common x y := ⟨georgette_double l a,georgette_double k b⟩
  have v : feeders (Common x y) (2*z) = ∅ := by
    refine not_nonempty_iff_eq_empty.mp (fun h => ?_)
    obtain ⟨u,d,e,q⟩ := (georgette_feeder l k).mp h
    exact c u d e q
  rw [delta_card,flag_yes m,v,card_empty,Nat.cast_zero,sub_zero]
  exact zero_lt_one

lemma georgette_prev (h : x < z) (r : reachesTarget z x) :
    ∃ u, reachesTarget u x ∧ collatzStep u = z := by
  obtain ⟨i,q⟩ := r
  cases i with
  | zero =>
    rw [Function.iterate_zero_apply] at q
    omega
  | succ i =>
    rw [Function.iterate_succ_apply'] at q
    exact ⟨_,⟨i,rfl⟩,q⟩

lemma georgette_even (a : x ≤ R) (b : y ≤ R) (k : R < z)
    (h : 0 < delta (Common x y) z) : Even z := by
  have m : z ∈ Common x y := by
    by_contra v
    exact h.ne' (delta_absent v)
  obtain ⟨u,r,q⟩ := georgette_prev (a.trans_lt k) m.1
  obtain ⟨v,s,t⟩ := georgette_prev (b.trans_lt k) m.2
  have d : u ≠ v := by
    rintro rfl
    exact h.not_ge (delta_nonpos_of_feeder ⟨u,feeder_iff.mpr ⟨⟨r,s⟩,q⟩⟩)
  have := georgette_cross q t d
  simp only [Nat.odd_iff,Nat.even_iff] at this ⊢
  omega

/-- Above the start range the ordinary first meeting occurs
exactly at twice the shortcut one. This includes the case of
orbits which later enter a cycle. -/
theorem georgette_match (g : R ≤ K) :
    GeorgetteShort R K ↔ GeorgetteBound R (2*K) := by
  constructor
  · intro e x a y b w h
    by_contra! p
    obtain ⟨z,rfl⟩ := georgette_even a b (by omega) h
    rw [← two_mul] at h
    have c := e x a y b z ((georgette_equiv (by omega) (by omega)).mp h)
    omega
  intro e x a y b z h
  by_contra! p
  have c := e x a y b (2*z) ((georgette_equiv (by omega) (by omega)).mpr h)
  omega

end CollatzConjecture.Ceiling.FirstContactHeight

namespace CollatzConjecture.Ceiling.FirstContactHeight
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CommonOrbitTwentieth CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover MovingOddLevels LocalBalanceSupport IntegerEntryTrace
open RayAccounting (visit_along visit_nonneg)
open MaximalOccupation (from_double arrive_ordinary_odd)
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

def GeorgetteShortPolynomial :=
  ∃ d : ℕ, ∀ᶠ n : ℕ in atTop, GeorgetteShort (2^n) (2^(d*n))

lemma georgette_enlarge (a : 1 ≤ n) (d : ℕ) :
    (2:ℕ)^n ≤ 2^((d+2)*n) ∧ 2*2^(d*n) ≤ 2^((d+2)*n) := by
  rw [Nat.add_mul]
  constructor
  · exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [show (2:ℕ)*2^(d*n) = 2^(d*n+1) by rw [pow_succ,Nat.mul_comm]]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem georgette_bridge : GeorgetteShortPolynomial ↔ GeorgettePolynomial := by
  constructor
  · rintro ⟨d,h⟩
    refine ⟨d+2,?_⟩
    filter_upwards [h,eventually_ge_atTop 1] with n b a
    have e : GeorgetteBound (2^n) (2*max (2^n) (2^(d*n))) :=
      (georgette_match (le_max_left ..)).mp
        fun x v y w z m => (b x v y w z m).trans (le_max_right ..)
    rw [mul_max_of_nonneg _ _ (by decide : (0:ℕ) ≤ 2)] at e
    refine georgette_larger e (max_le ?_ (georgette_enlarge a d).2)
    rw [show (2:ℕ)*2^n = 2^(n+1) by rw [pow_succ,Nat.mul_comm]]
    exact Nat.pow_le_pow_right (by decide) (by rw [Nat.add_mul]; omega)
  rintro ⟨d,h⟩
  refine ⟨d+2,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with n b a
  obtain ⟨i,j⟩ := georgette_enlarge a d
  exact (georgette_match i).mpr (georgette_larger b (by omega))

theorem georgette_shortcut (p : DensityList f) :
    (GeorgetteShortPolynomial ↔ GeorgettePower f) ∧
      (GeorgetteShortPolynomial ↔ GeorgettePointwise f) :=
  ⟨georgette_bridge.trans (georgette_rates p).1,
   georgette_bridge.trans ((georgette_rates p).1.trans (georgette_rates p).2)⟩

end CollatzConjecture.Ceiling.FirstContactHeight

namespace CollatzConjecture.Ceiling.FirstContactHeight
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CommonOrbitTwentieth CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest OddFirstHitCover MovingOddLevels LocalBalanceSupport IntegerEntryTrace
open RayAccounting (visit_along visit_nonneg)
open MaximalOccupation (from_double arrive_ordinary_odd)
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

/-- No loss in the height variable except the factor two from
the shortcut convention. H may be nonmonotone. -/
theorem georgette_scale (p : DensityList f) (H : ℕ → ℕ)
    (l : ∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop, 3*2^(d*n)+1 ≤ H n) :
    (∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop, GeorgetteShort (2^(d*n)) (H n)) ↔
      (∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop, GeorgetteTail f (2*H n) (1/2^(d*n))) := by
  refine Iff.trans ?_ (georgette_every p (fun n => 2*H n)
    (fun d g => (l d g).mono fun n h => by omega))
  constructor
  · intro h d g
    filter_upwards [h d g,l d g] with n a b
    exact (georgette_match (by omega)).mp a
  intro h d g
  filter_upwards [h d g,l d g] with n a b
  exact (georgette_match (by omega)).mpr a

lemma georgette_quad (a : 4 ≤ n) : n^2 ≤ 2^n := by
  induction n, a using Nat.le_induction with
  | base => decide
  | succ i a ih =>
    rw [pow_succ 2]
    nlinarith

/-- At height 2^(2^n), every inverse power of the logarithm
of height is tested by exponential inputs 2^(d*n), d arbitrary. -/
theorem georgette_log (p : DensityList f) :
    (∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop, GeorgetteShort (2^(d*n)) (2^2^n)) ↔
      (∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop, GeorgetteTail f (2*2^2^n) (1/2^(d*n))) := by
  refine georgette_scale p (fun n => 2^2^n) ?_
  intro d g
  filter_upwards [eventually_ge_atTop (3*d+4)] with n a
  exact (georgette_large (show 1 ≤ d*n by exact Nat.mul_pos g (by omega))).trans
    (Nat.pow_le_pow_right (by decide)
      ((show 3*(d*n) ≤ n^2 by nlinarith).trans (georgette_quad (by omega))))

end CollatzConjecture.Ceiling.FirstContactHeight
