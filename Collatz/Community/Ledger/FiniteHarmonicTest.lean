import Collatz.Community.Ledger.OrientedHarmonicMass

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
# One-sided finite comparison test

Use the community reduction, the reach-one result in AffineCriterionBasin,
and OrientedHarmonicMass. Compare certificates for P and Q. In [J,N)
charge 1/n if P(n) has reached 1 by source time u while Q(n) has not
reached 1 by target time v(n). All clocks here count ordinary steps.

* borage_lower. Under failure of either open step the charge eventually
  exceeds every fixed B, uniformly over all target times and all large
  source times and sample endpoints.
* borage_test. A bounded cofinal sequence of finite tests is equivalent
  to both open steps for any normalized-distinct pair, on a positive
  target tail.
* borage_nine. Specialization to n versus 9n-1 with u=N.

Obtaining the bounded sequence is open.
-/

namespace CollatzConjecture.Ceiling.FiniteHarmonicTest
open Finset Filter Topology OrientedHarmonicMass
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

open CollatzConjecture.AffineCriterion

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J : ℕ}

/-- A finite certificate at time u on the ordinary Collatz clock. -/
def BorageDone (x u : ℕ) := ∃ i ∈ range (u+1), collatzStep^[i] x = 1

lemma borage_true (x : ℕ) : reachesOneBool x = true ↔ ReachesOne x := by
  unfold reachesOneBool
  by_cases h : ReachesOne x <;> simp [h]

lemma borage_eventually (p : ReachesOne x) :
    ∀ᶠ u in atTop, BorageDone x u := by
  obtain ⟨i,e⟩ := p
  filter_upwards [eventually_ge_atTop i] with u h
  exact ⟨i,mem_range.mpr (by omega),e⟩

lemma borage_sound (p : BorageDone x u) : ReachesOne x := by
  obtain ⟨i,_,e⟩ := p
  exact ⟨i,e⟩

/-- Only bill an n for which the first start has a certificate by
u and the second start still lacks one by v. -/
noncomputable def borageDue (P Q : AffineForm) (u v n : ℕ) : ℝ :=
  if BorageDone (P.evalNat n) u ∧ ¬BorageDone (Q.evalNat n) v then 1/(n:ℝ) else 0

lemma borage_nonneg (P Q : AffineForm) (u v n : ℕ) :
    0 ≤ borageDue P Q u v n := by unfold borageDue;split <;> positivity

lemma borage_one (P Q : AffineForm) (n : ℕ) :
    ∀ᶠ u in atTop, ∀ v, marjPay reachesOneBool P Q n ≤ borageDue P Q u v n := by
  unfold marjPay
  split
  · next h =>
      have t : ¬ReachesOne (Q.evalNat n) := fun w =>
        Bool.false_ne_true (h.2.symm.trans ((borage_true _).mpr w))
      filter_upwards [borage_eventually ((borage_true _).mp h.1)] with u g v
      rw [borageDue,ite_eq_left (show BorageDone (P.evalNat n) u ∧
        ¬BorageDone (Q.evalNat n) v from ⟨g,fun e => t (borage_sound e)⟩)]
  exact Eventually.of_forall fun _ _ => borage_nonneg ..

end CollatzConjecture.Ceiling.FiniteHarmonicTest

namespace CollatzConjecture.Ceiling.FiniteHarmonicTest
open Finset Filter Topology OrientedHarmonicMass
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

open CollatzConjecture.AffineCriterion

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J : ℕ}

noncomputable def borageTotal (P Q : AffineForm) (J N u : ℕ) (v : ℕ → ℕ) :=
  ∑ n ∈ Ico J N, borageDue P Q u (v n) n

/-- Under failure of either open step, any fixed budget is exceeded
uniformly for sufficiently large sample endpoints and source times.
Each target gets a completely arbitrary finite time allowance. -/
theorem borage_lower (h : P₁.norm ≠ Q₁.norm)
    (bad : ¬(NoNontrivialCycle ∧ NoDivergentOrbit)) (J : ℕ) (B : ℝ) :
    ∃ K ≥ J, ∀ N ≥ K, ∀ u ≥ K, ∀ v : ℕ → ℕ, B < borageTotal P₁ Q₁ J N u v := by
  obtain ⟨p,q⟩ := reachesOneBool_both_pos_upper_density_of_not_collatz bad
  obtain ⟨R,t⟩ := ((marj_tail reachesOneBool_finDefect h p q J).eventually
    (eventually_gt_atTop B)).exists
  have v : ∀ᶠ u in atTop, ∀ n ∈ Ico J R, ∀ l,
      marjPay reachesOneBool P₁ Q₁ n ≤ borageDue P₁ Q₁ u l n :=
    (eventually_all_finset _).mpr fun n _ => borage_one _ _ n
  obtain ⟨M,w⟩ := eventually_atTop.mp v
  refine ⟨J+R+M,by omega,?_⟩
  intro N hN u hu f
  refine lt_of_lt_of_le t (le_trans
    (sum_le_sum (s:=Ico J R) (fun n hn => w u (by omega) n hn (f n))) ?_)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => borage_nonneg ..)
  intro x e
  exact mem_Ico.mpr ⟨(mem_Ico.mp e).1,by have := (mem_Ico.mp e).2;omega⟩

end CollatzConjecture.Ceiling.FiniteHarmonicTest

namespace CollatzConjecture.Ceiling.FiniteHarmonicTest
open Finset Filter Topology OrientedHarmonicMass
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

open CollatzConjecture.AffineCriterion

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J : ℕ}

/-- A positive answer would make the finite comparison cost zero
for every sample, once a common sufficient target time is chosen. -/
theorem borage_zero (good : NoNontrivialCycle ∧ NoDivergentOrbit)
    (P Q : AffineForm) (J : ℕ) (p : ∀ n ≥ J, 0 < Q.evalNat n) (N : ℕ) :
    ∃ V ≥ N, ∀ u, ∀ v : ℕ → ℕ, (∀ n ∈ Ico J N, V ≤ v n) → borageTotal P Q J N u v = 0 := by
  have t : ∀ᶠ l in atTop, ∀ n ∈ Ico J N, BorageDone (Q.evalNat n) l :=
    (eventually_all_finset _).mpr fun n e => borage_eventually
      (collatz_of_open_steps good.1 good.2 _ (p n (mem_Ico.mp e).1))
  obtain ⟨V,z⟩ := eventually_atTop.mp t
  refine ⟨V+N,by omega,?_⟩
  intro u v h
  refine sum_eq_zero fun n e => ?_
  have w := z (v n) (by have := h n e;omega) n e
  simp [borageDue,w]

/-- A single affine pair, a single orientation, and a single bounded
budget on a cofinal set of finite tests are sufficient. -/
theorem borage_test (h : P₁.norm ≠ Q₁.norm) (J : ℕ) (p : ∀ n ≥ J, 0 < Q₁.evalNat n) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∃ B : ℝ, ∀ K : ℕ, ∃ N ≥ K, ∃ u ≥ K, ∃ v : ℕ → ℕ, borageTotal P₁ Q₁ J N u v ≤ B := by
  constructor
  · intro g
    refine ⟨0,fun K => ?_⟩
    obtain ⟨V,_,t⟩ := borage_zero g P₁ Q₁ J p K
    exact ⟨K,le_rfl,K,le_rfl,fun _ => V,(t K _ (fun _ _ => le_rfl)).le⟩
  rintro ⟨B,t⟩
  by_contra f
  obtain ⟨K,_,q⟩ := borage_lower h f J B
  obtain ⟨N,l,u,w,v,b⟩ := t K
  exact (q N l u w v).not_ge b

end CollatzConjecture.Ceiling.FiniteHarmonicTest

namespace CollatzConjecture.Ceiling.FiniteHarmonicTest
open Finset Filter Topology OrientedHarmonicMass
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

open CollatzConjecture.AffineCriterion

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J : ℕ}

/-- The project caller n → 9n-1. Set the sample size and source
deadline both equal to K. Every target can get its own deadline.
A bounded subsequence suffices. -/
theorem borage_nine (J : ℕ) (j : 1 ≤ J) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∃ B : ℝ, ∀ T : ℕ, ∃ K ≥ T, ∃ v : ℕ → ℕ,
        (∑ n ∈ Ico J K, if BorageDone n K ∧ ¬BorageDone (9*n-1) (v n)
          then 1/(n:ℝ) else 0) ≤ B := by
  let P := marjLeft 1 0 (by decide)
  let Q := marjRight 1 0 (by decide)
  have f (n : ℕ) : P.evalNat n = n := by
    change ((1:ℤ)*n+0).toNat = n
    simp
  have g (n : ℕ) : Q.evalNat n = 9*n-1 := by
    change ((9:ℤ)*n+(-1)).toNat = 9*n-1
    omega
  have p (n : ℕ) (v : J ≤ n) : 0 < Q.evalNat n := by rw [g];omega
  have w : P.norm ≠ Q.norm := marj_odd_pair 1 0 (by decide) (by decide)
  have z (K : ℕ) (v : ℕ → ℕ) : borageTotal P Q J K K v =
      (∑ n ∈ Ico J K, if BorageDone n K ∧ ¬BorageDone (9*n-1) (v n)
        then 1/(n:ℝ) else 0) := by
    simp only [borageTotal,borageDue,f,g]
  constructor
  · intro d
    refine ⟨0,fun K => ?_⟩
    obtain ⟨V,_,t⟩ := borage_zero d P Q J p K
    exact ⟨K,le_rfl,fun _ => V,by rw [← z];exact (t K _ (fun _ _ => le_rfl)).le⟩
  rintro ⟨B,h⟩
  refine (borage_test w J p).mpr ⟨B,fun T => ?_⟩
  obtain ⟨K,u,v,e⟩ := h T
  exact ⟨K,u,K,u,v,(z K v).le.trans e⟩

end CollatzConjecture.Ceiling.FiniteHarmonicTest
