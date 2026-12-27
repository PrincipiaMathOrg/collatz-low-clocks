import Collatz.Community.Ledger.SharedArrowGates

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
# A lower-shell bound on the joint collision square

For any finite family of disjoint labels preserved by recorded
arrows at or above H=2^(20*j), write X for the Euclidean norm of
their frequencies on [N,2N), and Y for that of their counts on
[H/2,H) divided by H. Use one table throughout.

* flint_free and flint_root. One excess event for the whole family
  gives [X-B/2^j]_+^(p+1) <= C Y^p, independently of its cardinality,
  for large j, H <= N, 2*N <= H*2^n, 33*j <= n.
* flint_both applies this to all first missing high sources and
  all verified low entrances into other cycles simultaneously.
* flint_limit. The original square with gate cutoff M tends to
  the positive parent obstruction uniformly for M < 2N <= 5*2^n
  as M tends to infinity.

This is a finite comparison. It does not prove decay of the shell
square. Uses SharedArrowGates, SharedArrowShell, MissingArrowSquare
and the project's common-orbit law.
-/

namespace CollatzConjecture.Ceiling.SharedArrowEnergy
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast SharedArrowThreshold SharedArrowTransfer InwardBalance PositiveParentTest SharedArrowShell SharedArrowGates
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

variable {Q : ℕ → ℕ → Prop} {v : ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}

/-- A single event estimate controls the whole square. Only the set
of indices with a positive excess needs the additive allowance. -/
lemma flint_excess (a : ∀ i, 0 ≤ f i) (t : 0 ≤ C) (b : 0 ≤ ε)
    (h : ∀ A ⊆ S, (∑ y ∈ A, f y) ≤ C*(∑ y ∈ A, v y)+ε) :
    Real.sqrt (∑ y ∈ S, f y^2) ≤ 2*C*Real.sqrt (∑ y ∈ S, v y^2)+2*ε := by
  let d := fun y => max (f y-C*v y) 0
  let A := S.filter fun y => C*v y < f y
  have e : (∑ y ∈ S, d y) ≤ ε := by
    have r := sub_le_iff_le_add'.mpr (h A (filter_subset ..))
    rw [mul_sum,← sum_sub_distrib] at r
    have g : (∑ y ∈ S, d y) = ∑ y ∈ A, (f y-C*v y) := by
      unfold A
      rw [sum_filter]
      refine sum_congr rfl fun y _ => ?_
      unfold d
      by_cases p : C*v y < f y
      · rw [ite_eq_left p,max_eq_left (sub_nonneg.mpr p.le)]
      rw [ite_eq_right p,max_eq_right (sub_nonpos.mpr (le_of_not_gt p))]
    exact g.le.trans r
  have p (y : ℕ) : 0 ≤ d y := le_max_right ..
  have r := (sum_sq_le_sq_sum_of_nonneg (s:=S) fun y _ => p y).trans
    (pow_le_pow_left₀ (sum_nonneg fun y _ => p y) e 2)
  have g : (∑ y ∈ S, f y^2) ≤ ∑ y ∈ S, (2*C^2*v y^2+2*d y^2) := by
    refine sum_le_sum fun y _ => ?_
    have q : f y ≤ C*v y+d y := sub_le_iff_le_add'.mp (le_max_left ..)
    have l := pow_le_pow_left₀ (a y) q 2
    nlinarith only [l,sq_nonneg (C*v y-d y)]
  rw [sum_add_distrib,← mul_sum,← mul_sum] at g
  have z : 0 ≤ ∑ y ∈ S, v y^2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [add_sq,mul_pow,mul_pow,Real.sq_sqrt z]
  linarith only [g,r,sq_nonneg ε,show 0 ≤ C^2*(∑ y ∈ S, v y^2) by positivity,
    show 0 ≤ 2*(2*C*Real.sqrt (∑ y ∈ S, v y^2))*(2*ε) by positivity]

end CollatzConjecture.Ceiling.SharedArrowEnergy

namespace CollatzConjecture.Ceiling.SharedArrowEnergy
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast SharedArrowThreshold SharedArrowTransfer InwardBalance PositiveParentTest SharedArrowShell SharedArrowGates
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

variable {Q : ℕ → ℕ → Prop} {v : ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}

/-- Labels are partial. Some vertices may carry none. Distinct indices
cannot hold simultaneously at one input. -/
def FlintLabels (N n j : ℕ) (S : Finset ℕ) (Q : ℕ → ℕ → Prop) :=
  (∀ a ∈ S, AgateRule N n j (Q a)) ∧
  ∀ a ∈ S, ∀ b ∈ S, ∀ x, Q a x → Q b x → a = b

def FlintUnion (Q : ℕ → ℕ → Prop) (A : Finset ℕ) (x : ℕ) := ∃ a ∈ A, Q a x

lemma flint_rule (g : FlintLabels N n j S Q) (w : A ⊆ S) :
    AgateRule N n j (FlintUnion Q A) := by
  intro x p u
  constructor
  · rintro ⟨a,y,t⟩
    exact ⟨a,y,(g.1 a (w y) x p u).mp t⟩
  rintro ⟨a,y,t⟩
  exact ⟨a,y,(g.1 a (w y) x p u).mpr t⟩

lemma flint_flag (g : FlintLabels N n j S Q) (w : A ⊆ S) (x : ℕ) :
    flag (FlintUnion Q A x) = ∑ a ∈ A, flag (Q a x) := by
  by_cases h : FlintUnion Q A x
  · rw [flag_yes h]
    obtain ⟨a,y,t⟩ := h
    rw [sum_eq_single_of_mem a y,flag_yes t]
    exact fun b k e => flag_no fun r => e (g.2 b (w k) a (w y) x r t)
  rw [flag_no h]
  exact (sum_eq_zero fun a y => flag_no (fun t => h ⟨a,y,t⟩)).symm

end CollatzConjecture.Ceiling.SharedArrowEnergy

namespace CollatzConjecture.Ceiling.SharedArrowEnergy
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast SharedArrowThreshold SharedArrowTransfer InwardBalance PositiveParentTest SharedArrowShell SharedArrowGates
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

variable {Q : ℕ → ℕ → Prop} {v : ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}

noncomputable def flintShell (j : ℕ) (P : ℕ → Prop) := (lapisCount j P:ℝ)/cragH j
noncomputable def flintRoot (m : (ℕ → Prop) → ℝ) (S : Finset ℕ) (Q : ℕ → ℕ → Prop) :=
  Real.sqrt (∑ a ∈ S, m (Q a)^2)

lemma flint_mass (g : FlintLabels N n j S Q) (w : A ⊆ S) :
    onyxMean N (FlintUnion Q A) = (∑ a ∈ A, onyxMean N (Q a)) ∧
    flintShell j (FlintUnion Q A) = (∑ a ∈ A, flintShell j (Q a)) := by
  constructor
  · simp only [onyxMean,flint_flag g w,← sum_div]
    rw [sum_comm]
  have z (P : ℕ → Prop) : flintShell j P =
      (∑ x ∈ Ico (cragH j/2) (cragH j), flag (P x))/(cragH j:ℝ) := by
    simp only [flintShell,lapisCount,flag,sum_boole]
  simp only [z,flint_flag g w,← sum_div]
  rw [sum_comm]

lemma flint_le (g : FlintLabels N n j S Q) :
    flintRoot (flintShell j) S Q ≤ 1 := by
  have v := sum_sq_le_sq_sum_of_nonneg (s:=S) (f:=fun a => flintShell j (Q a))
    (fun a _ => by unfold flintShell;positivity)
  have f : flintShell j (FlintUnion Q S) ≤ 1 := by
    rw [flintShell,div_le_iff₀ (by exact_mod_cast crag_pos j),one_mul]
    exact_mod_cast (show lapisCount j (FlintUnion Q S) ≤ cragH j from
      (card_filter_le ..).trans (by rw [Nat.card_Ico];omega))
  rw [flintRoot,Real.sqrt_le_iff]
  refine ⟨zero_le_one,v.trans ?_⟩
  rw [← (flint_mass g (Subset.refl _)).2]
  exact pow_le_pow_left₀ (by unfold flintShell;positivity) f 2

end CollatzConjecture.Ceiling.SharedArrowEnergy

namespace CollatzConjecture.Ceiling.SharedArrowEnergy
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast SharedArrowThreshold SharedArrowTransfer InwardBalance PositiveParentTest SharedArrowShell SharedArrowGates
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

variable {Q : ℕ → ℕ → Prop} {v : ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}

/-- The window length q is chosen once for the entire array. -/
theorem flint_free (a : ℕ) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ᶠ j : ℕ in atTop, ∀ N n : ℕ,
    cragH j ≤ N → 2*N ≤ cragH j*2^n → 33*j ≤ n →
    ∀ S Q, FlintLabels N n j S Q → ∀ q : ℕ, 1 ≤ q →
      flintRoot (onyxMean N) S Q ≤ B/2^j +
        4*(10^26*(q:ℝ)^5*(flintRoot (flintShell j) S Q+cragRate j) + C/(q:ℝ)^a) := by
  obtain ⟨B,h,w⟩ := beryl_mass
  obtain ⟨C,c,f⟩ := lapis_free a
  refine ⟨2*B,C,by positivity,c,?_⟩
  filter_upwards [w,eventually_ge_atTop 1] with j t b N n l p y S Q g q r
  have x : 16 < cragH j :=
    lt_of_lt_of_le (by decide : 16 < 2^5)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ 20*j))
  have z := t N n (x.trans_le l) p y
  let L : ℝ := 2*10^26*(q:ℝ)^5
  let E := B/2^j + L*cragRate j + 2*(C/(q:ℝ)^a)
  have e : 0 ≤ L := by unfold L;positivity
  have i : 0 ≤ E := by have := cragRate_pos j;unfold E;positivity
  have v (A : Finset ℕ) (u : A ⊆ S) :
      (∑ k ∈ A, onyxMean N (Q k)) ≤ L*(∑ k ∈ A, flintShell j (Q k))+E := by
    obtain ⟨m,d⟩ := flint_mass g u
    rw [← m,← d]
    have s := f q j (2*N) r b (by omega) _
      (beryl_stable (cragH j) (LapisHalf j (FlintUnion Q A)))
    rw [lapis_half_count b] at s
    unfold E L flintShell
    linarith only [s,z,lapis_read l (flint_rule g u)]
  have m := flint_excess (f:=fun k => onyxMean N (Q k)) (v:=fun k => flintShell j (Q k))
    (fun _ => (agate_nn _ _).1) e i v
  unfold E L at m
  unfold flintRoot
  rw [mul_div_assoc (2:ℝ) B]
  linarith only [m]

end CollatzConjecture.Ceiling.SharedArrowEnergy

namespace CollatzConjecture.Ceiling.SharedArrowEnergy
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast SharedArrowThreshold SharedArrowTransfer InwardBalance PositiveParentTest SharedArrowShell SharedArrowGates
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

variable {Q : ℕ → ℕ → Prop} {v : ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}

lemma flint_tiny :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ j : ℕ in atTop, ∀ N n : ℕ,
    cragH j ≤ N → 2*N ≤ cragH j*2^n → 33*j ≤ n →
    ∀ S Q, FlintLabels N n j S Q → flintRoot (flintShell j) S Q ≤ cragRate j →
      flintRoot (onyxMean N) S Q ≤ B/2^j := by
  obtain ⟨a,t⟩ := crag_growth 0
  obtain ⟨B,C,h,c,w⟩ := flint_free a
  refine ⟨B+4*(2*10^26*32+C),by positivity,?_⟩
  filter_upwards [t 1,w] with j g f N n l p y S Q r b
  obtain ⟨q,u,_,m,d⟩ := g
  rw [pow_zero,mul_one] at d
  have v := f N n l p y S Q r q u
  have z : C/(q:ℝ)^a ≤ C/2^j :=
    div_le_div_of_nonneg_left c.le (by positivity) m
  have e : (q:ℝ)^5*cragRate j ≤ 32/2^j := (le_div_iff₀ (by positivity)).mpr d
  rw [add_div,mul_div_assoc (4:ℝ),add_div,mul_div_assoc (2*10^26:ℝ)]
  linarith only [v,e,z,mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (q:ℝ)^5)]

end CollatzConjecture.Ceiling.SharedArrowEnergy

namespace CollatzConjecture.Ceiling.SharedArrowEnergy
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast SharedArrowThreshold SharedArrowTransfer InwardBalance PositiveParentTest SharedArrowShell SharedArrowGates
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

variable {Q : ℕ → ℕ → Prop} {v : ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}

/-- Simultaneous control of arbitrary disjoint labels. The error is
on the root of the total collision square, independent of the number
of labels. The shell uses denominator H. -/
theorem flint_root (p : ℕ) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ᶠ j : ℕ in atTop, ∀ N n : ℕ,
    cragH j ≤ N → 2*N ≤ cragH j*2^n → 33*j ≤ n →
    ∀ S Q, FlintLabels N n j S Q →
      (max (flintRoot (onyxMean N) S Q - B/2^j) 0)^(p+1) ≤
        C*(flintRoot (flintShell j) S Q)^p := by
  obtain ⟨E,i,f⟩ := flint_tiny
  obtain ⟨B,C,h,c,w⟩ := flint_free (5*p)
  refine ⟨B+E,4^(p+1)*((2*10^26+C)^(p+1)*2^(5*(p+1))),by positivity,by positivity,?_⟩
  filter_upwards [f,w] with j t k N n l b y S Q g
  let X := flintRoot (flintShell j) S Q
  let Y := max (flintRoot (onyxMean N) S Q-(B+E)/2^j) 0
  have x : 0 ≤ X := Real.sqrt_nonneg _
  have u : 0 ≤ Y := le_max_right ..
  rcases le_or_gt X (cragRate j) with r|r
  · have z := (t N n l b y S Q g r).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left h.le) (by positivity))
    rw [max_eq_right (sub_nonpos.mpr z),zero_pow (by omega)]
    change 0 ≤ _*X^p
    positivity
  have a : ∀ q : ℕ, 1 ≤ q →
      Y/4 ≤ 2*10^26*(q:ℝ)^5*X+C/(q:ℝ)^(5*p) := by
    intro q o
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<4)]
    refine max_le ?_ (by positivity)
    have v := k N n l b y S Q g q o
    rw [add_div]
    unfold X at *
    linarith only [v,mul_le_mul_of_nonneg_left r.le
      (show 0 ≤ (q:ℝ)^5 by positivity),show 0 ≤ E/2^j by positivity]
  have z := lapis_balance p ((cragRate_pos _).trans r) (flint_le g) c (by positivity) a
  refine le_trans (b:=4^(p+1)*(Y/4)^(p+1)) ?_ ?_
  · rw [← mul_pow,mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left z (by positivity)

end CollatzConjecture.Ceiling.SharedArrowEnergy

namespace CollatzConjecture.Ceiling.SharedArrowEnergy
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast SharedArrowThreshold SharedArrowTransfer InwardBalance PositiveParentTest SharedArrowShell SharedArrowGates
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

variable {Q : ℕ → ℕ → Prop} {v : ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}

/-- The gate test is cut off at H so the predicate is preserved on
each recorded edge whose source is at least H. -/
def FlintGate (N n a x : ℕ) :=
  if 2*N ≤ a then RubyStop (onyxSources N n) x a else RubyWalk (onyxSources N n) x a

lemma flint_stop (N n j a : ℕ) : AgateRule N n j (fun x => RubyStop (onyxSources N n) x a) := by
  have g : (fun x => RubyStop (onyxSources N n) x a) =
      (fun x => ∃ z, z = a ∧ RubyStop (onyxSources N n) x z) := by
    funext x
    simp
  rw [g]
  exact agate_stop N n j (· = a)

lemma flint_gate (_l : cragH j < 2*N) (p : a ∈ garnetBins N n (cragH j)) :
    AgateRule N n j (FlintGate N n a) := by
  by_cases b : 2*N ≤ a
  · unfold FlintGate
    simp only [ite_eq_left b]
    exact flint_stop N n j a
  unfold FlintGate
  simp only [ite_eq_right b]
  rcases mem_union.mp p with h|h
  · exact (b (mem_filter.mp h).2.1).elim
  exact garnet_rule (mem_range.mp (mem_filter.mp h).1)

end CollatzConjecture.Ceiling.SharedArrowEnergy

namespace CollatzConjecture.Ceiling.SharedArrowEnergy
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast SharedArrowThreshold SharedArrowTransfer InwardBalance PositiveParentTest SharedArrowShell SharedArrowGates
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

variable {Q : ℕ → ℕ → Prop} {v : ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}

lemma flint_kind (l : cragH j < 2*N) (p : a ∈ garnetBins N n (cragH j))
    (t : FlintGate N n a x) :
    RubyStop (onyxSources N n) x a ∨
    a ∈ garnetDoors (onyxSources N n) (cragH j) ∧ RubyWalk (onyxSources N n) x a := by
  rcases mem_union.mp p with h|h
  · rw [FlintGate,ite_eq_left (mem_filter.mp h).2.1] at t
    exact Or.inl t
  rw [FlintGate,ite_eq_right (garnet_low l h).1.not_ge] at t
  exact Or.inr ⟨h,t⟩

lemma flint_labels (l : cragH j < 2*N) (n : ℕ) :
    FlintLabels N n j (garnetBins N n (cragH j)) (FlintGate N n) := by
  refine ⟨fun _ h => flint_gate l h,?_⟩
  intro a p z q x u v
  rcases flint_kind l p u with b|⟨d,b⟩ <;> rcases flint_kind l q v with c|⟨e,c⟩
  · exact b.unique c
  · exact (garnet_separate e c b).elim
  · exact (garnet_separate d b c).elim
  exact door_unique (shown_spec (garnet_known d)).1 (shown_spec (garnet_known e)).1
    b.reach c.reach

theorem flint_both (p : ℕ) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ᶠ j : ℕ in atTop, ∀ N n : ℕ,
    cragH j ≤ N → 2*N ≤ cragH j*2^n → 33*j ≤ n →
    let S := garnetBins N n (cragH j)
    let Q := FlintGate N n
    (max (flintRoot (onyxMean N) S Q - B/2^j) 0)^(p+1) ≤ C*(flintRoot (flintShell j) S Q)^p := by
  obtain ⟨B,C,h,c,w⟩ := flint_root p
  refine ⟨B,C,h,c,?_⟩
  filter_upwards [w] with j t N n l b y
  have x := crag_pos j
  exact t N n l b y _ _ (flint_labels (by omega) n)

end CollatzConjecture.Ceiling.SharedArrowEnergy

namespace CollatzConjecture.Ceiling.SharedArrowEnergy
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast SharedArrowThreshold SharedArrowTransfer InwardBalance PositiveParentTest SharedArrowShell SharedArrowGates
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

variable {Q : ℕ → ℕ → Prop} {v : ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}

noncomputable def flintPrice (N n M : ℕ) :=
  ∑ a ∈ garnetBins N n M, onyxMean N (FlintGate N n a)^2

lemma flint_price (l : M < 2*N) (n : ℕ) :
    flintPrice N n M = rubyRate N (RubyMeet N n) +
      ∑ a ∈ garnetDoors (onyxSources N n) M,
        onyxMean N (fun x => RubyWalk (onyxSources N n) x a)^2 := by
  have b : Disjoint (rubyBins N n) (garnetDoors (onyxSources N n) M) :=
    disjoint_left.mpr fun a v g => ((garnet_low l g).1.not_ge ((mem_filter.mp v).2.1))
  rw [flintPrice,garnetBins,sum_union b,ruby_square]
  congr 1
  · rw [rubySquare,Nat.cast_sum,sum_div]
    refine sum_congr rfl fun a u => ?_
    have e : FlintGate N n a = AgateGroup N n (· = a) := by
      funext x
      simp [FlintGate,AgateGroup,(mem_filter.mp u).2.1]
    rw [e,agate_bin u,div_pow,Nat.cast_pow]
  refine sum_congr rfl fun a u => ?_
  unfold FlintGate
  simp only [ite_eq_right (garnet_low l u).1.not_ge]

lemma flint_known (N K : ℕ) :
    rubyRate N (fun x y => KnownFork K (Common x y)) =
    ∑ a ∈ shown K, onyxMean N (reachesTarget a)^2 := by
  let I := Ico N (2*N)
  have f (x y : ℕ) : flag (KnownFork K (Common x y)) =
      ∑ a ∈ shown K, flag (reachesTarget a x)*flag (reachesTarget a y) := by
    rw [known_sum]
    refine sum_congr rfl fun a _ => ?_
    change flag (reachesTarget a x ∧ reachesTarget a y) = _
    by_cases v : reachesTarget a x <;> simp [flag,v]
  have v (y : ℕ) : (∑ x ∈ I, flag (KnownFork K (Common x y))) =
      ∑ a ∈ shown K, (∑ x ∈ I, flag (reachesTarget a x))*flag (reachesTarget a y) := by
    simp only [f]
    rw [sum_comm]
    simp only [← sum_mul]
  change (∑ y ∈ I, ∑ x ∈ I, flag (KnownFork K (Common x y)))/(N:ℝ)^2 = _
  simp only [v]
  rw [sum_comm]
  simp only [← mul_sum,onyxMean,I,div_pow,← sum_div]
  simp only [sq]

end CollatzConjecture.Ceiling.SharedArrowEnergy

namespace CollatzConjecture.Ceiling.SharedArrowEnergy
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast SharedArrowThreshold SharedArrowTransfer InwardBalance PositiveParentTest SharedArrowShell SharedArrowGates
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

variable {Q : ℕ → ℕ → Prop} {v : ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}

lemma flint_rate_le (l : 0 < N) (P : ℕ → Prop) : onyxMean N P ≤ 1 := by
  refine (onyx_order (Q:=fun _ => True) (fun _ _ _ => trivial)).trans ?_
  simp only [onyxMean,flag_yes trivial,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico,
    show 2*N-N=N by omega,div_self (by positivity : (N:ℝ) ≠ 0),le_refl]

lemma flint_door (k : a ∈ shown K) (l : 0 < N) (q : 2*N ≤ 5*2^n)
    (b : onyxMean N (RubyLoss K N n) ≤ ε) :
    onyxMean N (reachesTarget a)^2 ≤ onyxMean N
      (fun x => RubyWalk (onyxSources N n) x a)^2 + 2*ε := by
  let P := reachesTarget a
  let R := fun x => RubyWalk (onyxSources N n) x a
  have u : onyxMean N R ≤ onyxMean N P := onyx_order fun _ _ g => RubyWalk.reach g
  have r : onyxMean N P ≤ onyxMean N R + onyxMean N (GarnetLoss N n a) :=
    onyx_combine fun x _ w => or_iff_not_imp_left.mpr fun t => ⟨w,t⟩
  have y : onyxMean N P - onyxMean N R ≤ ε :=
    (sub_le_iff_le_add'.mpr r).trans ((garnet_charge k l q).trans b)
  have e := mul_le_mul y (show onyxMean N P + onyxMean N R ≤ 2 by
    linarith only [flint_rate_le l P,flint_rate_le l R])
    (add_nonneg (agate_nn _ _).1 (agate_nn _ _).1) ((sub_nonneg.mpr u).trans y)
  change onyxMean N P ^ 2 ≤ onyxMean N R ^ 2 + 2*ε
  linarith only [e]

end CollatzConjecture.Ceiling.SharedArrowEnergy

namespace CollatzConjecture.Ceiling.SharedArrowEnergy
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast SharedArrowThreshold SharedArrowTransfer InwardBalance PositiveParentTest SharedArrowShell SharedArrowGates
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

variable {Q : ℕ → ℕ → Prop} {v : ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}

lemma flint_above (l : M < 2*N) (n : ℕ) :
    flintPrice N n M ≤ rubyRate N (RubyMeet N n) +
      rubyRate N (fun x y => KnownFork M (Common x y)) := by
  rw [flint_price l,flint_known]
  refine add_le_add le_rfl ?_
  refine (sum_le_sum (g:=fun a => onyxMean N (reachesTarget a)^2) (fun a _ => pow_le_pow_left₀
    (agate_nn _ _).1 (onyx_order (fun _ _ h => RubyWalk.reach h)) 2)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (fun _ h => garnet_known h) (fun _ _ _ => sq_nonneg _)

lemma flint_below (K : ℕ) (u : 0 < ε) :
    ∃ B, ∀ M ≥ B, ∀ N n : ℕ, M < 2*N → 2*N ≤ 5*2^n →
      rubyRate N (RubyMeet N n) + rubyRate N (fun x y => KnownFork K (Common x y))
        ≤ flintPrice N n M + ε := by
  let d := ε/(2*(shown K).card+1)
  have f : 0 < d := by unfold d;positivity
  obtain ⟨B,h⟩ := eventually_atTop.1 (ruby_loss K 5 f)
  obtain ⟨A,t⟩ := garnet_show K
  refine ⟨2*B+A,?_⟩
  intro M v N n l b
  rw [flint_known,flint_price l,add_assoc]
  refine add_le_add le_rfl ?_
  refine (sum_le_sum (g:=fun a =>
    onyxMean N (fun x => RubyWalk (onyxSources N n) x a)^2+2*d)
    (fun a z => flint_door z (by omega) b (h N (by omega) n b))).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  refine add_le_add (sum_le_sum_of_subset_of_nonneg (t M (by omega) N n l b)
    (fun _ _ _ => sq_nonneg _)) ?_
  have e : d*(2*(shown K).card+1) = ε := div_mul_cancel₀ _ (by positivity)
  linarith only [e,f]

end CollatzConjecture.Ceiling.SharedArrowEnergy

namespace CollatzConjecture.Ceiling.SharedArrowEnergy
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast SharedArrowThreshold SharedArrowTransfer InwardBalance PositiveParentTest SharedArrowShell SharedArrowGates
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

variable {Q : ℕ → ℕ → Prop} {v : ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}

/-- The gate cutoff M can grow arbitrarily slowly. The price on the
original interval still recovers the full positive-part obstruction. -/
theorem flint_limit (p : CommonLaw μ) (e : 0 < ε) :
    ∃ B, ∀ M ≥ B, ∀ N n : ℕ, M < 2*N → 2*N ≤ 5*2^n →
      |flintPrice N n M - opalValue μ| ≤ ε := by
  have f : 0 < ε/4 := by positivity
  obtain ⟨A,t⟩ := eventually_atTop.1 ((ruby_sample p f).and (ruby_rate p f))
  obtain ⟨K,v⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.mp (known_limit p)) _ f)
  obtain ⟨B,h⟩ := flint_below K f
  refine ⟨2*A+K+B,?_⟩
  intro M u N n l b
  have g (i : ℕ) (r : K ≤ i) :
      |μ (KnownFork i)-μ OtherFork| < ε/4 := by simpa only [Real.dist_eq] using v i r
  obtain ⟨w,z⟩ := t N (by omega)
  have x := h M (by omega) N n l b
  have y := flint_above l n
  rw [opalValue,abs_le]
  constructor
  · linarith only [x,(abs_lt.mp (g K le_rfl)).1,(abs_le.mp (w (KnownFork K))).1,
      (abs_le.mp (z n b)).1]
  linarith only [y,(abs_lt.mp (g M (by omega))).2,(abs_le.mp (w (KnownFork M))).2,
    (abs_le.mp (z n b)).2,e]

end CollatzConjecture.Ceiling.SharedArrowEnergy
