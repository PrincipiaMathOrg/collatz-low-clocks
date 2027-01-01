import Collatz.Community.Ledger.PermanentComponentFees
import Collatz.Community.Ledger.ClippedComponentMass
import Collatz.Community.Ledger.PositiveParentLower
import Collatz.Community.Ledger.ComponentContrast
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
# Fee, missed density, and the agreement excess at 4

For the unshifted n versus 9n-1 induction of Anton, Findings
n-9dee0c0f3f and n-2f8cc9159b. Write D for caperLimit, the limiting
charge of PermanentComponentFees, d for the density reaching 1, and
eta for the limiting agreement excess obstruction.

* chicory_upper. D <= A*(1-d). At each actual minimum a>1 use
  maximal_population at N=a, then sum over components.
* chicory_cut, chicory_lower. Either 1-d <= B/2^j or D >= 4/2^(20*j)
  for each j>0. Apply ridge_tail and choose the first dyadic cutoff
  that separates the two. This gives (1-d)^20 <= C*D.
* chicory_agreement. D^21 <= B*eta and eta^10 <= C*D. Use the
  positive parent power bound for the former and the diagonal bound
  for the latter. Both other cycles and escapes are included.
* chicory_test. Vanishing of the diagonal fees is equivalent to the
  full target. Neither inequality forces vanishing by itself.
-/

namespace CollatzConjecture.Ceiling.FeeAgreementBounds
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees CallerMinimumCharge ClippedComponentMass PositiveParentLower PositiveParentTest ComponentContrast BulkComponentLaw CommonOrbitPower
open Fork Frontier FirstExitPredecessors
open CertifiedTargetMargin (same_density mass_bounds diagonal_bound diagonal_pos)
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

lemma chicory_root (h : 0 < x) : 0 < ridgeRoot x := by
  obtain ⟨j,e⟩ := (caper_stable x).exists
  rw [← e]
  exact (cardamom_pos (cardamom_true j x)).mp h

lemma chicory_one : ridgeRoot 1 = 1 :=
  le_antisymm (ridge_le (Same.refl _)) (chicory_root (by decide : 0 < 1))

lemma chicory_central (x : ℕ) : ridgeRoot x = 1 ↔ reachesTarget 1 x := by
  have t : ridgeRoot x = 1 ↔ Same x 1 := by
    simpa only [chicory_one] using (ridge_equal (x:=x) (y:=1))
  rw [t]
  constructor
  · rintro ⟨_,q⟩
    exact (One.through q).mpr ⟨0,rfl⟩
  exact same_ancestor

lemma chicory_mass (p : DensityList f) : ridgeMass 1 = f 1 := by
  have r : (fun x => ridgeRoot x = 1) = reachesTarget 1 :=
    funext fun x => propext (chicory_central x)
  have g := coriander_density 1
  rw [r] at g
  exact tendsto_nhds_unique g (p 1)

lemma chicory_zero (h : a = 0 ∨ ridgeRoot a ≠ a) : ridgeMass a = 0 := by
  have t : ∀ x : ℕ, ridgeRoot (x+1) ≠ a := by
    intro x g
    have e := chicory_root (Nat.succ_pos x)
    have v := ridge_same (ridge_true (x+1))
    rw [g] at e v
    omega
  have u := coriander_density a
  apply tendsto_nhds_unique u
  apply (tendsto_const_nhds (x:=(0:ℝ))).congr
  intro N
  simp [positiveStartsFraction,t]

lemma chicory_miss (p : DensityList f) : 0 ≤ 1 - f 1 ∧ 1 - f 1 ≤ 1 := by
  rw [← chicory_mass p]
  have g := ridge_mass 1
  constructor <;> linarith

lemma chicory_weight (L : ℕ) (p : DensityList f) :
    ∑ a ∈ caperRoots L, ridgeMass a ≤ 1 - f 1 := by
  have e : 1 ∉ caperRoots L := fun v => lt_irrefl _ (caper_spec.mp v).1
  have h := ridge_le_one (insert 1 (caperRoots L))
  rw [sum_insert e,chicory_mass p] at h
  linarith

end CollatzConjecture.Ceiling.FeeAgreementBounds

namespace CollatzConjecture.Ceiling.FeeAgreementBounds
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees CallerMinimumCharge ClippedComponentMass PositiveParentLower PositiveParentTest ComponentContrast BulkComponentLaw CommonOrbitPower
open Fork Frontier FirstExitPredecessors
open CertifiedTargetMargin (same_density mass_bounds diagonal_bound diagonal_pos)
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

/-- A permanent caller pays no more than a constant times the
natural density of its component. -/
theorem chicory_point :
    ∃ B : ℝ, 0 < B ∧ ∀ a : ℕ, 1 < a → ridgeRoot a = a →
      cardamomFee a ≤ B*ridgeMass a := by
  obtain ⟨B,h,v⟩ := maximal_population
  refine ⟨4*B,by positivity,?_⟩
  intro a l p
  let P := fun x => ridgeRoot x = a
  have t := v P (ridge_stable a).short _ (coriander_density a) a
  have m : ∀ Q : ℕ → Prop, Q a → a ∈ population Q a := by
    intro Q q
    rw [population,mem_filter,mem_Icc]
    exact ⟨⟨by omega,le_rfl⟩,q⟩
  have u := m P p
  have g : (1:ℝ) ≤ ((population P a).card:ℝ) := by
    exact_mod_cast (show 1 ≤ (population P a).card from card_pos.mpr ⟨a,u⟩)
  rw [cardamomFee,div_le_iff₀ (by positivity)]
  have w := mul_nonneg h.le (ridge_mass a).1
  linarith

theorem chicory_upper :
    ∃ B : ℝ, 0 < B ∧ ∀ f : ℕ → ℝ, DensityList f → caperLimit ≤ B*(1-f 1) := by
  obtain ⟨B,h,v⟩ := chicory_point
  refine ⟨B,h,?_⟩
  intro f p
  apply le_of_tendsto caper_limit
  filter_upwards with L
  refine le_trans (b:=B*∑ a ∈ caperRoots L, ridgeMass a) ?_
    (mul_le_mul_of_nonneg_left (chicory_weight L p) h.le)
  rw [mul_sum]
  exact sum_le_sum fun a m => v a (caper_spec.mp m).1 (caper_spec.mp m).2.1

/-- If all true minima below H are central, the only nonzero density
in the finite list of labels belongs to the component of 1. -/
lemma chicory_prefix (h : 1 < H)
    (w : ∀ a < H, 1 < a → ridgeRoot a ≠ a) :
    ∑ a ∈ range H, ridgeMass a = ridgeMass 1 := by
  apply sum_eq_single_of_mem 1 (mem_range.mpr h)
  intro a m l
  apply chicory_zero
  by_cases q : a=0
  · exact Or.inl q
  exact Or.inr (w a (mem_range.mp m) (by omega))

theorem chicory_cut :
    ∃ B : ℝ, 0 < B ∧ ∀ f : ℕ → ℝ, DensityList f → ∀ j : ℕ, 1 ≤ j →
      1-f 1 ≤ B/2^j ∨ 4/2^(20*j) ≤ caperLimit := by
  obtain ⟨B,h,v⟩ := ridge_tail
  refine ⟨B,h,?_⟩
  intro f p j u
  by_cases q : ∀ a < 2^(20*j), 1 < a → ridgeRoot a ≠ a
  · have l : 1 < 2^(20*j) := one_lt_pow₀ (by decide : (1:ℕ) < 2) (by omega)
    have t := v j u
    rw [chicory_prefix l q,chicory_mass p] at t
    left
    linarith
  push Not at q
  obtain ⟨a,b,l,m⟩ := q
  right
  refine le_trans ?_ (caper_atom l m)
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (by exact_mod_cast (show a+1 ≤ 2^(20*j) from b))

end CollatzConjecture.Ceiling.FeeAgreementBounds

namespace CollatzConjecture.Ceiling.FeeAgreementBounds
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees CallerMinimumCharge ClippedComponentMass PositiveParentLower PositiveParentTest ComponentContrast BulkComponentLaw CommonOrbitPower
open Fork Frontier FirstExitPredecessors
open CertifiedTargetMargin (same_density mass_bounds diagonal_bound diagonal_pos)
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

lemma chicory_pick (h : 0 < X) (v : X ≤ 1) (p : 0 < B) :
    ∃ j : ℕ, 1 ≤ j ∧ B < X*2^j ∧ X*2^j ≤ 2*(B+1) := by
  have t : ∃ j : ℕ, B+1 < X*2^j := by
    obtain ⟨j,u⟩ := pow_unbounded_of_one_lt ((B+1)/X) (by norm_num : (1:ℝ) < 2)
    exact ⟨j,(div_lt_iff₀' h).mp u⟩
  let j := Nat.find t
  have g : B+1 < X*2^j := Nat.find_spec t
  have w : 1 ≤ j := by
    by_contra! e
    rw [show j=0 by omega,pow_zero] at g
    linarith
  have r : X*2^(j-1) ≤ B+1 := le_of_not_gt (Nat.find_min t (show j-1 < j by omega))
  refine ⟨j,w,by linarith,?_⟩
  rw [show (2:ℝ)^j = 2^(j-1)*2 by rw [← pow_succ,Nat.sub_add_cancel w]]
  linarith

theorem chicory_lower :
    ∃ B : ℝ, 0 < B ∧ ∀ f : ℕ → ℝ, DensityList f → (1-f 1)^20 ≤ B*caperLimit := by
  obtain ⟨B,h,v⟩ := chicory_cut
  refine ⟨(2*(B+1))^20,by positivity,?_⟩
  intro f p
  obtain ⟨l,u⟩ := chicory_miss p
  rcases l.eq_or_lt with g|g
  · rw [← g,zero_pow (by decide : 20 ≠ 0)]
    exact mul_nonneg (by positivity) caper_positive
  obtain ⟨j,b,t,w⟩ := chicory_pick g u h
  have c := (v f p j b).resolve_left (not_le_of_gt ((div_lt_iff₀ (by positivity)).mpr t))
  have a : 1 ≤ (2^j:ℝ)^20*caperLimit := by
    have d := (div_le_iff₀' (by positivity : 0 < (2:ℝ)^(20*j))).mp c
    rw [mul_comm 20,pow_mul] at d
    linarith
  calc
    _ ≤ (1-f 1)^20*((2^j:ℝ)^20*caperLimit) :=
      le_mul_of_one_le_right (pow_nonneg l _) a
    _ = ((1-f 1)*2^j)^20*caperLimit := by rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg l (by positivity)) w 20) caper_positive

theorem chicory_defect (p : DensityList f) {μ : (Set ℕ → Prop) → ℝ} (g : CommonLaw μ) :
    obstruction μ ≤ 2*(1-f 1)^2 := by
  obtain ⟨w,c⟩ := has_cell_law
  apply le_of_tendsto (excess_limit p g)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with R h
  have d := diagonal_bound (K:=R) p c h (by omega)
  have e := (mass_bounds p c h).2
  have t := mul_nonneg (sub_nonneg.mpr e) (chicory_miss p).1
  linarith [diagonal_pos p c h]

end CollatzConjecture.Ceiling.FeeAgreementBounds

namespace CollatzConjecture.Ceiling.FeeAgreementBounds
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees CallerMinimumCharge ClippedComponentMass PositiveParentLower PositiveParentTest ComponentContrast BulkComponentLaw CommonOrbitPower
open Fork Frontier FirstExitPredecessors
open CertifiedTargetMargin (same_density mass_bounds diagonal_bound diagonal_pos)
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

/-- The upper agreement bound does not require the auxiliary lower
estimate on missed starts. -/
theorem chicory_right :
    ∃ B : ℝ, 0 < B ∧ ∀ μ : (Set ℕ → Prop) → ℝ, CommonLaw μ →
      obstruction μ ^ 10 ≤ B * caperLimit := by
  obtain ⟨B,h,v⟩ := chicory_lower
  obtain ⟨f,p⟩ := density_list
  refine ⟨2^10*B,by positivity,?_⟩
  intro μ g
  have t := pow_le_pow_left₀ (obstruction_nonneg g) (chicory_defect p g) 10
  rw [mul_pow,← pow_mul,show 2*10=20 by decide] at t
  rw [mul_assoc]
  exact t.trans (mul_le_mul_of_nonneg_left (v f p) (by positivity))

lemma chicory_left_aux (p : DensityList f) {μ : (Set ℕ → Prop) → ℝ} (g : CommonLaw μ)
    (v : caperLimit ≤ B*(1-f 1)) (h : (1-f 8)^21 ≤ C*opalValue μ)
    (u : 0 < C) (w : 0 ≤ B) :
    caperLimit^21 ≤ (B^21*C)*obstruction μ := by
  have r : opalValue μ ≤ obstruction μ := by
    unfold opalValue obstruction
    linarith [event_nonneg g OtherFork]
  rw [same_density p] at h
  have t := pow_le_pow_left₀ caper_positive v 21
  rw [mul_pow] at t
  rw [mul_assoc]
  exact t.trans (mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left r u.le)) (pow_nonneg w 21))

end CollatzConjecture.Ceiling.FeeAgreementBounds

namespace CollatzConjecture.Ceiling.FeeAgreementBounds
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees CallerMinimumCharge ClippedComponentMass PositiveParentLower PositiveParentTest ComponentContrast BulkComponentLaw CommonOrbitPower
open Fork Frontier FirstExitPredecessors
open CertifiedTargetMargin (same_density mass_bounds diagonal_bound diagonal_pos)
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

/-- Quantitative comparison in both directions. No assumption about
absence of escaping or periodic positive components. -/
theorem chicory_agreement :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ μ : (Set ℕ → Prop) → ℝ, CommonLaw μ →
      caperLimit^21 ≤ B*obstruction μ ∧ obstruction μ ^ 10 ≤ C*caperLimit := by
  obtain ⟨A,a,e⟩ := chicory_upper
  obtain ⟨C,c,h⟩ := chicory_right
  obtain ⟨B,b,v⟩ := lime_three
  obtain ⟨f,p⟩ := density_list
  exact ⟨A^21*B,C,by positivity,c,fun μ g =>
    ⟨chicory_left_aux p g (e f p) (v f μ p g).2.2 b a.le,h μ g⟩⟩

theorem chicory_iff {μ : (Set ℕ → Prop) → ℝ} (g : CommonLaw μ) :
    caperLimit = 0 ↔ obstruction μ = 0 := by
  obtain ⟨_,_,_,_,t⟩ := chicory_agreement
  obtain ⟨h,v⟩ := t μ g
  constructor
  · intro l
    by_contra e
    have p := pow_pos (lt_of_le_of_ne (obstruction_nonneg g) (Ne.symm e)) 10
    rw [l,mul_zero] at v
    exact p.not_ge v
  intro l
  by_contra e
  have p := pow_pos (lt_of_le_of_ne caper_positive (Ne.symm e)) 21
  rw [l,mul_zero] at h
  exact p.not_ge h

theorem chicory_test :
    Tendsto (fun k => cardamomC k k) atTop (𝓝 0) ↔
      ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  obtain ⟨μ,g⟩ := common_law
  rw [← obstruction_zero_iff g,← chicory_iff g]
  exact ⟨fun h => tendsto_nhds_unique caper_diagonal h,fun h => h ▸ caper_diagonal⟩

end CollatzConjecture.Ceiling.FeeAgreementBounds
