import Collatz.Community.Ledger.LocalBalanceSupport
import Collatz.Community.Ledger.MaximalClassFrequencies
import Collatz.Community.Ledger.ParentBalancePowers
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
# A positive bilinear test at x and 6x+2

From n-759f500af9, following LocalVisitTests, CommonOrbitPower,
LocalBalanceSupport and the component and door counts. For x odd,
coprime to three and greater than one take 2*b(x)*b(6*x+2).
Use zero otherwise. The b are natural densities of ordinary visits
including the initial vertex. No test for membership in a cycle is
needed to define a row.

* gambier_test. An upper bound b(8)^2 for the sum over every finite
  set is equivalent to the full Collatz conclusion. At a transient
  successor 3*x+1 use the positive parent balance. On a cycle this
  product dominates the absolute balance, and only the site four
  can belong to the home cycle in the active residues.
* gambier_power. These products have summable 19/20 powers.
  Use ParentBalancePowers at transient sites. On a cycle use
  MaximalClassFrequencies for the incoming off-cycle edges.
* gambier_sign and gambier_dominates. The whole sum less b(8)^2
  dominates the obstruction in CommonOrbitPower and is nonpositive
  exactly when both open steps hold.

This proves the test and absolute control. The required upper bound
and the expanded accounting identity are separate questions.
-/

namespace CollatzConjecture.Ceiling.BilinearVisitTest
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier RayAccounting InwardBalance LocalBalanceSupport MaximalClassFrequencies ParentBalancePowers CommonOrbitPower InverseSquareAgreement
open RetainedRecordBounds (burlap_track)
open CertifiedTargetMargin (normal_vertex)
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


/-- The non-home active sites are exactly the successors of these
odd parents. The competing even parent is 6*x+2. -/
def GambierOdd (x : ℕ) := Odd x ∧ ¬3 ∣ x ∧ x ≠ 1

noncomputable def gambierPair (f w : ℕ → ℝ) (x : ℕ) : ℝ :=
  if GambierOdd x then 2 * f x * w (entrance x) else 0

lemma gambier_active (u : GambierOdd x) : 4 < 3*x+1 := by
  obtain ⟨o,_,g⟩ := u
  have := o.pos
  omega

lemma gambier_branch (o : Odd x) : collatzStep x = 3*x+1 ∧ collatzStep (entrance x) = 3*x+1 :=
  ⟨by rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr o)],denim_double _⟩

lemma gambier_door (o : Odd x) (q : Cyclic (3*x+1)) : Door x ∨ Door (entrance x) := by
  obtain ⟨u,v⟩ := gambier_branch o
  by_cases c : Cyclic x
  · have g : ¬Cyclic (entrance x) := fun h =>
      (show x ≠ entrance x by unfold entrance;omega) (c.injective h (u.trans v.symm))
    exact Or.inr ⟨g,by rw [v]; exact q⟩
  exact Or.inl ⟨c,by rw [u]; exact q⟩

lemma gambier_nn (p : DensityList f) (x : ℕ) : 0 ≤ gambierPair f f x := by
  unfold gambierPair
  split
  · exact mul_nonneg (mul_nonneg (by norm_num) (visit_nonneg p _)) (visit_nonneg p _)
  exact le_rfl

lemma gambier_unit (p : DensityList f) (u : ℕ) : f u ≤ 1 :=
  le_of_tendsto' (p u) (fun n => (cameline_fraction _ n).2)

lemma gambier_upper (p : DensityList f) (u : GambierOdd x) :
    |targetBalance f (3*x+1)| ≤ gambierPair f f x := by
  rw [gambierPair,ite_eq_left u]
  have o := u.1
  by_cases a : Cyclic (3*x+1)
  · obtain ⟨b,c⟩ := gambier_branch o
    have d := visit_along p (show reachesTarget (3*x+1) x from ⟨1,b⟩)
    have e := visit_along p (show reachesTarget (3*x+1) (entrance x) from ⟨1,c⟩)
    rw [canvas_value f o]
    rcases canvas_parent p o a with ⟨_,h⟩|⟨_,h⟩
    · rw [h] at e ⊢
      rw [abs_le]
      constructor <;> linarith only [mul_le_mul_of_nonneg_right e (visit_nonneg p (entrance x)),
        sq_nonneg (f (entrance x))]
    rw [h] at d ⊢
    rw [abs_le]
    constructor <;> linarith only [mul_le_mul_of_nonneg_right d (visit_nonneg p x),sq_nonneg (f x)]
  rw [canvas_product p o a,abs_of_nonneg]
  exact mul_nonneg (mul_nonneg (by norm_num) (visit_nonneg p _)) (visit_nonneg p _)

lemma gambier_exact (p : DensityList f) (u : GambierOdd x)
    (a : ∀ n : ℕ, 0 < n → ∃ j, collatzStep^[j] n = 1) :
    gambierPair f f x = |targetBalance f (3*x+1)| := by
  have h := gambier_active u
  have t : ¬Cyclic (3*x+1) := by
    intro g
    have d := normal_vertex g (a _ (by omega))
    omega
  rw [canvas_product p u.1 t,abs_of_nonneg,gambierPair,ite_eq_left u]
  exact mul_nonneg (mul_nonneg (by norm_num) (visit_nonneg p _)) (visit_nonneg p _)

end CollatzConjecture.Ceiling.BilinearVisitTest

namespace CollatzConjecture.Ceiling.BilinearVisitTest
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier RayAccounting InwardBalance LocalBalanceSupport MaximalClassFrequencies ParentBalancePowers CommonOrbitPower InverseSquareAgreement
open RetainedRecordBounds (burlap_track)
open CertifiedTargetMargin (normal_vertex)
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


lemma gambier_finite (p : DensityList f) (K : ℕ) :
    (∑ z ∈ (range (K+1)).erase 4, |targetBalance f z|) ≤
      ∑ x ∈ range (K+1), gambierPair f f x := by
  let S := ((range (K+1)).erase 4).filter (fun z => z % 18 = 4 ∨ z % 18 = 16)
  have e : ∑ z ∈ (range (K+1)).erase 4, |targetBalance f z| =
      ∑ z ∈ S, |targetBalance f z| := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro z b h
    have g : ¬(z % 18 = 4 ∨ z % 18 = 16) := fun j => h (mem_filter.mpr ⟨b,j⟩)
    rw [canvas_outside p g,abs_zero]
  have v (z : ℕ) (b : z ∈ S) : GambierOdd (z/3) ∧ 3*(z/3)+1 = z ∧ z/3 ∈ range (K+1) := by
    obtain ⟨g,i⟩ := mem_filter.mp b
    obtain ⟨l,r⟩ := mem_erase.mp g
    obtain ⟨x,o,q,t⟩ := (canvas_residues _).mp i
    rw [mem_range] at r ⊢
    rw [show z/3 = x by omega]
    exact ⟨⟨o,q,by omega⟩,t,by omega⟩
  have g : Set.InjOn (fun z => z/3) S := by
    intro z b y d a
    have i := (v z b).2.1
    have j := (v y d).2.1
    change z/3 = y/3 at a
    omega
  have l : S.image (fun z => z/3) ⊆ range (K+1) := by
    intro y c
    obtain ⟨z,b,rfl⟩ := mem_image.mp c
    exact (v z b).2.2
  rw [e]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg l (fun x _ _ => gambier_nn p x))
  rw [sum_image g]
  refine sum_le_sum fun z b => ?_
  have h := gambier_upper p (v z b).1
  rwa [(v z b).2.1] at h

lemma gambier_reverse (p : DensityList f) (S : Finset ℕ)
    (a : ∀ n : ℕ, 0 < n → ∃ j, collatzStep^[j] n = 1) :
    ∑ x ∈ S, gambierPair f f x ≤ f 8 ^ 2 := by
  let A := S.filter GambierOdd
  have e : ∑ x ∈ S, gambierPair f f x = ∑ x ∈ A, gambierPair f f x := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro x h v
    exact ite_eq_right (fun g => v (mem_filter.mpr ⟨h,g⟩))
  let K := 3 * S.sup id + 1
  have v : A.image (fun x => 3*x+1) ⊆ (range (K+1)).erase 4 := by
    intro z h
    obtain ⟨x,b,rfl⟩ := mem_image.mp h
    obtain ⟨t,u⟩ := mem_filter.mp b
    have r := gambier_active u
    have l : x ≤ S.sup id := le_sup (f:=id) t
    unfold K
    exact mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩
  have g : Set.InjOn (fun x : ℕ => 3*x+1) A := by
    intro x _ y _ b
    change 3*x+1 = 3*y+1 at b
    omega
  rw [e]
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg v
    (fun z _ _ => abs_nonneg (targetBalance f z))).trans ((target_test p).mpr a K))
  rw [sum_image g]
  exact sum_le_sum fun x b => (gambier_exact p (mem_filter.mp b).2 a).le

/-- Only the products of visits to x and 6x+2 occur on the left.
No cycle classification on a row enters the criterion. -/
theorem gambier_test (p : DensityList f) :
    (∀ S : Finset ℕ, ∑ x ∈ S, gambierPair f f x ≤ f 8 ^ 2) ↔
      ∀ n : ℕ, 0 < n → ∃ j, collatzStep^[j] n = 1 := by
  refine ⟨fun h => (target_test p).mp (fun K => ?_),fun h S => gambier_reverse p S h⟩
  exact (gambier_finite p K).trans (h _)

end CollatzConjecture.Ceiling.BilinearVisitTest

namespace CollatzConjecture.Ceiling.BilinearVisitTest
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier RayAccounting InwardBalance LocalBalanceSupport MaximalClassFrequencies ParentBalancePowers CommonOrbitPower InverseSquareAgreement
open RetainedRecordBounds (burlap_track)
open CertifiedTargetMargin (normal_vertex)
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


def GambierGate (z x : ℕ) := Door z ∧ reachesTarget z x

lemma gambier_family (I : Finset ℕ) : CamelineFamily I GambierGate := by
  refine ⟨?_,fun i _ j _ _ _ a b => door_unique a.1 b.1 a.2 b.2⟩
  intro i _ x _ h
  exact ⟨fun c => h.1.1 (c.forward h.2),fun t q =>
    ⟨h.1,cameline_door_after h.1 h.2 (burlap_track x t) q⟩⟩

noncomputable def gambierPeak (z : ℕ) := camelinePeak (GambierGate z)

lemma gambier_gate (p : DensityList f) (g : Door z) : f z ≤ gambierPeak z := by
  have e : GambierGate z = reachesTarget z := by
    funext x
    exact propext ⟨And.right,fun t => ⟨g,t⟩⟩
  unfold gambierPeak
  rw [e]
  exact le_of_tendsto' (p z) (cameline_le _)

lemma gambier_price (p : DensityList f) (o : GambierOdd x) (q : Cyclic (3*x+1)) :
    gambierPair f f x ≤ 2*gambierPeak x ∨
    gambierPair f f x ≤ 2*gambierPeak (entrance x) := by
  rw [gambierPair,ite_eq_left o]
  rcases gambier_door o.1 q with h|h
  · have u := mul_le_mul_of_nonneg_left (gambier_unit p (entrance x)) (visit_nonneg p x)
    left
    linarith only [u,gambier_gate p h]
  have u := mul_le_mul_of_nonneg_right (gambier_unit p x) (visit_nonneg p (entrance x))
  right
  linarith only [u,gambier_gate p h]

noncomputable def gambierCover (f : ℕ → ℝ) (s : ℝ) (x : ℕ) : ℝ :=
  |targetBalance f (3*x+1)|^s +
    (2:ℝ)^s * (gambierPeak x^s + gambierPeak (entrance x)^s)

lemma gambier_bound (p : DensityList f) (e : 0 < ρ) (x : ℕ) :
    gambierPair f f x ^ ρ ≤ gambierCover f ρ x := by
  unfold gambierCover
  have n (z : ℕ) : 0 ≤ gambierPeak z := cameline_nn_peak _
  have g : 0 ≤ gambierPeak x^ρ := Real.rpow_nonneg (n _) _
  have h : 0 ≤ gambierPeak (entrance x)^ρ := Real.rpow_nonneg (n _) _
  have t : 0 ≤ |targetBalance f (3*x+1)|^ρ := Real.rpow_nonneg (abs_nonneg _) _
  by_cases a : GambierOdd x
  · by_cases c : Cyclic (3*x+1)
    · apply le_trans _ (le_add_of_nonneg_left t)
      rcases gambier_price p a c with b|b
      · have d := Real.rpow_le_rpow (gambier_nn p _) b e.le
        rw [Real.mul_rpow (by norm_num) (n x)] at d
        exact d.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h) (by positivity))
      have d := Real.rpow_le_rpow (gambier_nn p _) b e.le
      rw [Real.mul_rpow (by norm_num) (n _)] at d
      exact d.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left g) (by positivity))
    apply le_trans _ (le_add_of_nonneg_right (by positivity))
    apply Real.rpow_le_rpow (gambier_nn p _) _ e.le
    rw [gambierPair,ite_eq_left a,canvas_product p a.1 c]
    exact le_abs_self _
  rw [gambierPair,ite_eq_right a,Real.zero_rpow e.ne']
  positivity

end CollatzConjecture.Ceiling.BilinearVisitTest

namespace CollatzConjecture.Ceiling.BilinearVisitTest
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier RayAccounting InwardBalance LocalBalanceSupport MaximalClassFrequencies ParentBalancePowers CommonOrbitPower InverseSquareAgreement
open RetainedRecordBounds (burlap_track)
open CertifiedTargetMargin (normal_vertex)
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


theorem gambier_power (p : DensityList f) :
    Summable fun x => gambierPair f f x ^ (19/20:ℝ) := by
  have a : Function.Injective (fun x : ℕ => 3*x+1) := by
    intro x y g
    change 3*x+1=3*y+1 at g
    omega
  have b : Function.Injective entrance := by
    intro x y g
    unfold entrance at g
    omega
  have v : Summable fun z => gambierPeak z ^ (19/20:ℝ) :=
    cameline_summable gambier_family
  exact Summable.of_nonneg_of_le (fun x => Real.rpow_nonneg (gambier_nn p _) _)
    (gambier_bound p (by norm_num : (0:ℝ) < 19/20))
    (((poplar_power p).comp_injective a).add
      ((v.add (v.comp_injective b)).mul_left ((2:ℝ)^(19/20:ℝ))))

lemma gambier_two (p : DensityList f) (x : ℕ) : gambierPair f f x ≤ 2 := by
  unfold gambierPair
  split
  · have g := mul_le_mul (gambier_unit p x) (gambier_unit p (entrance x))
      (visit_nonneg p _) (by norm_num)
    linarith only [g]
  exact zero_le_two

lemma gambier_sum (p : DensityList f) : Summable (gambierPair f f) := by
  refine Summable.of_nonneg_of_le (gambier_nn p) (fun x => ?_) ((gambier_power p).mul_left 2)
  have a := gambier_nn p x
  by_cases b : gambierPair f f x ≤ 1
  · have t := Real.self_le_rpow_of_le_one a b (by norm_num : (19/20:ℝ) ≤ 1)
    exact t.trans (le_mul_of_one_le_left (a.trans t) (by norm_num))
  exact (gambier_two p x).trans (le_mul_of_one_le_right
    (by norm_num) (Real.one_le_rpow (le_of_not_ge b) (by norm_num)))

noncomputable def gambierScore (f : ℕ → ℝ) :=
  (∑' x, gambierPair f f x) - f 8 ^ 2

theorem gambier_sign (p : DensityList f) :
    gambierScore f ≤ 0 ↔ ∀ n : ℕ, 0 < n → ∃ j, collatzStep^[j] n = 1 := by
  rw [gambierScore,sub_nonpos,← gambier_test p]
  exact ⟨fun a S => ((gambier_sum p).sum_le_tsum S (fun x _ => gambier_nn p x)).trans a,
    fun g => (gambier_sum p).tsum_le_of_sum_le g⟩

theorem gambier_dominates {μ : (Set ℕ → Prop) → ℝ} (p : DensityList f) (q : CommonLaw μ) :
    obstruction μ ≤ gambierScore f := by
  refine le_of_tendsto' (excess_limit p q) (fun K => ?_)
  exact sub_le_sub ((gambier_finite p K).trans
    ((gambier_sum p).sum_le_tsum _ (fun x _ => gambier_nn p x))) le_rfl

end CollatzConjecture.Ceiling.BilinearVisitTest
