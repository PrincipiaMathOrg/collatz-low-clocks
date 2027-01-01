import Collatz.Community.Ledger.PositiveParentLower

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
# An error-free finite comparison with a fivefold sample

For any ordinary invariant predicate P and any nonnegative common-set
payoff Q that pays at least one whenever two selected starts share a
nonperiodic site, the 21st power of the fraction selected up to N is
at most C times the average payoff for two independent starts up to
5*N. The constant works for all predicates, payoffs and N >= 1.

Write x = 2^k u with u odd. Send x to 2^k (4u+1), raising its odd
part as in CertifiedTargetMargin. This is injective and preserves
the component. On every periodic point it gives a nonperiodic
witness no higher than five times the point.

Thus each missing start has a diagonal witness either in the
original sample or in its lift. The exact finite comparison removes
the diagonal error of PositiveParentLower. Events still use the
full forward orbits, with no finite time cutoff.
-/

namespace CollatzConjecture.Ceiling.FiniteParentLower
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveParentTest PositiveParentLower
open CertifiedTargetMargin (Miss total_norm miss_sample total raised raised_odd raised_path)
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {Q : Set ℕ → ℝ}

/-- Raise the odd part and keep its exact power of two. -/
def ShaleLift (x y : ℕ) :=
  ∃ k u : ℕ, Odd u ∧ x = 2^k*u ∧ y = 2^k*raised u

noncomputable def shaleLift (x : ℕ) :=
  if g : ∃ y, ShaleLift x y then g.choose else 0

lemma shale_lift (a : 0 < x) : ShaleLift x (shaleLift x) := by
  obtain ⟨k,u,o,h⟩ := Nat.exists_eq_two_pow_mul_odd a.ne'
  have g : ∃ y, ShaleLift x y := ⟨_,k,u,o,h,rfl⟩
  rw [shaleLift,dite_eq_left g]
  exact g.choose_spec

lemma shale_bounds (a : 0 < x) : 0 < shaleLift x ∧ shaleLift x ≤ 5*x := by
  obtain ⟨k,u,o,h,t⟩ := shale_lift a
  rw [t,h]
  have z : 1 ≤ u := by obtain ⟨m,e⟩ := o;omega
  have b : raised u ≤ 5*u := by unfold raised;omega
  exact ⟨Nat.mul_pos (Nat.two_pow_pos _) (by unfold raised;omega),
    (Nat.mul_le_mul_left _ b).trans_eq (by ring)⟩

lemma shale_inj (a : 0 < x) (b : 0 < y) (d : shaleLift x = shaleLift y) : x = y := by
  obtain ⟨k,u,_,h,t⟩ := shale_lift a
  obtain ⟨j,v,_,f,z⟩ := shale_lift b
  rw [t,z] at d
  obtain ⟨i,p⟩ := Erdos1135.Tao.two_pow_mul_odd_cancel (raised_odd u) (raised_odd v) d
  have q : u = v := by unfold raised at p;omega
  rw [h,f,i,q]

end CollatzConjecture.Ceiling.FiniteParentLower

namespace CollatzConjecture.Ceiling.FiniteParentLower
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveParentTest PositiveParentLower
open CertifiedTargetMargin (Miss total_norm miss_sample total raised raised_odd raised_path)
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {Q : Set ℕ → ℝ}

lemma shale_halves (k u : ℕ) : collatzStep^[k] (2^k*u) = u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,Function.iterate_succ_apply]
    simpa [collatzStep] using ih

lemma shale_stable (a : 0 < x) (q : Stable P) : P x ↔ P (shaleLift x) := by
  obtain ⟨k,u,o,h,t⟩ := shale_lift a
  rw [t,h,q.iter _ k,q.iter (2^k*raised u) k,shale_halves,shale_halves,
    q u,q.iter (raised u) 2,raised_path,q (entrance u),entrance_step o]

lemma shale_clean (a : 0 < x) (p : Cyclic x) : ¬Cyclic (shaleLift x) := by
  obtain ⟨k,u,o,h,t⟩ := shale_lift a
  rw [h] at p
  rw [t]
  have v := p.forward (z:=u) ⟨k,shale_halves k u⟩
  intro r
  have g := r.forward (z:=raised u) ⟨k,shale_halves ..⟩
  exact (v.door o).1 (g.forward ⟨2,raised_path u⟩)

lemma shale_self (q : Stable P) (c : LimeCharge P Q) (a : 0 < x) :
    flag (P x) ≤ Q (Common x x) + Q (Common (shaleLift x) (shaleLift x)) := by
  by_cases f : P x
  · rw [flag_yes f]
    by_cases v : Cyclic x
    · have h := (shale_stable a q).mp f
      exact le_add_of_nonneg_of_le (c.1 ..)
        (c.2 _ _ _ h h (shale_clean a v) ⟨⟨0,rfl⟩,⟨0,rfl⟩⟩)
    exact le_add_of_le_of_nonneg (c.2 _ _ _ f f v ⟨⟨0,rfl⟩,⟨0,rfl⟩⟩) (c.1 ..)
  rw [flag_no f]
  exact add_nonneg (c.1 ..) (c.1 ..)

end CollatzConjecture.Ceiling.FiniteParentLower

namespace CollatzConjecture.Ceiling.FiniteParentLower
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveParentTest PositiveParentLower
open CertifiedTargetMargin (Miss total_norm miss_sample total raised raised_odd raised_path)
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {Q : Set ℕ → ℝ}

noncomputable def shaleSum (N : ℕ) (Q : Set ℕ → ℝ) :=
  ∑ t ∈ square N, Q (Common t.1 t.2)

lemma shale_sum {g : ℕ → ℕ} (c : LimeCharge P Q) (N : ℕ)
    (w : ∀ x ∈ Icc 1 N, g x ∈ Icc 1 (5*N))
    (v : ∀ x y, 0 < x → 0 < y → g x = g y → x = y) :
    (∑ x ∈ Icc 1 N, Q (Common (g x) (g x))) ≤ shaleSum (5*N) Q := by
  refine sum_le_sum_of_injOn (fun x => (g x,g x)) ?_ ?_ (fun _ _ => le_rfl) (fun _ _ _ => c.1 ..)
  · intro x a y b d
    exact v _ _ (mem_Icc.mp a).1 (mem_Icc.mp b).1 (congrArg Prod.fst d)
  intro z h
  obtain ⟨x,p,rfl⟩ := mem_image.mp h
  exact mem_product.mpr ⟨w x p,w x p⟩

lemma shale_diag (q : Stable P) (c : LimeCharge P Q) (N : ℕ) :
    total N P ≤ 2*shaleSum (5*N) Q := by
  have b : (∑ x ∈ Icc 1 N, Q (Common x x)) ≤ shaleSum (5*N) Q := by
    refine shale_sum (g:=id) c N ?_ (fun _ _ _ _ d => d)
    intro x h
    obtain ⟨v,u⟩ := mem_Icc.mp h
    exact mem_Icc.mpr ⟨v,u.trans (by omega)⟩
  have f := shale_sum (g:=shaleLift) c N (by
    intro x h
    obtain ⟨v,u⟩ := mem_Icc.mp h
    obtain ⟨z,t⟩ := shale_bounds v
    exact mem_Icc.mpr ⟨z,t.trans (Nat.mul_le_mul_left _ u)⟩) (fun _ _ => shale_inj)
  have w := sum_le_sum (s:=Icc 1 N) fun x p => shale_self q c (mem_Icc.mp p).1
  rw [sum_add_distrib] at w
  rw [two_mul]
  exact w.trans (add_le_add b f)

lemma shale_sub (c : LimeCharge P Q) (N : ℕ) :
    shaleSum N Q ≤ shaleSum (5*N) Q := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => c.1 ..)
  intro z h
  simp only [square,mem_product,mem_Icc] at h ⊢
  omega

end CollatzConjecture.Ceiling.FiniteParentLower

namespace CollatzConjecture.Ceiling.FiniteParentLower
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveParentTest PositiveParentLower
open CertifiedTargetMargin (Miss total_norm miss_sample total raised raised_odd raised_path)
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {Q : Set ℕ → ℝ}

lemma shale_norm (N : ℕ) (Q : Set ℕ → ℝ) :
    shaleSum (5*N) Q / (N:ℝ)^2 = 25 * mean (5*N) Q := by
  change _ = 25 * (shaleSum (5*N) Q / ((↑(5*N):ℝ)^2))
  push_cast
  rw [mul_pow,← div_div,← mul_div_assoc]
  norm_num
  ring

lemma shale_stretch (q : Stable P) (c : LimeCharge P Q) (N : ℕ) :
    max (mean N Q) (positiveStartsFraction P N / N) ≤ 50 * mean (5*N) Q := by
  have v : shaleSum (5*N) Q / (N:ℝ)^2 = 25 * mean (5*N) Q := shale_norm N Q
  have z : 0 ≤ shaleSum (5*N) Q := sum_nonneg fun _ _ => c.1 ..
  have r : shaleSum N Q ≤ 2*shaleSum (5*N) Q :=
    (shale_sub c N).trans (by linarith only [z])
  have t : 2*shaleSum (5*N) Q/(N:ℝ)^2 = 50*mean (5*N) Q := by
    rw [mul_div_assoc,v]
    ring
  refine max_le ((div_le_div_of_nonneg_right r (sq_nonneg _)).trans_eq t) ?_
  rw [← total_norm,div_div,← sq]
  exact (div_le_div_of_nonneg_right (shale_diag q c N) (sq_nonneg _)).trans_eq t

end CollatzConjecture.Ceiling.FiniteParentLower

namespace CollatzConjecture.Ceiling.FiniteParentLower
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveParentTest PositiveParentLower
open CertifiedTargetMargin (Miss total_norm miss_sample total raised raised_odd raised_path)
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {Q : Set ℕ → ℝ}

/-- No additive error and no cutoff condition. The payoff and the
invariant predicate can depend on the size N. -/
theorem shale_finite :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : ℕ → Prop) (Q : Set ℕ → ℝ),
      Stable P → LimeCharge P Q → ∀ N > 0,
        (positiveStartsFraction P N)^21 ≤ C*mean (5*N) Q := by
  obtain ⟨C,h,f⟩ := lime_power
  refine ⟨C*50,by positivity,?_⟩
  intro P Q q c N n
  rw [mul_assoc]
  exact (f P Q c N n).trans (mul_le_mul_of_nonneg_left (shale_stretch q c N) h.le)

theorem shale_misses :
    ∃ C : ℝ, 0 < C ∧ ∀ N > 0,
      (1 - densitiesAt N 1)^21 ≤
        C*(observation (5*N) Set.Infinite + observation (5*N) OtherFork) := by
  obtain ⟨C,g,f⟩ := shale_finite
  refine ⟨C,g,?_⟩
  intro N n
  rw [← miss_sample n,total_norm,← lime_total]
  exact f _ _ (fun x => not_congr (one_stable x)) lime_miss N n

theorem shale_cycles :
    ∃ C : ℝ, 0 < C ∧ ∀ N > 0,
      (positiveStartsFraction Other N)^21 ≤ C*observation (5*N) OtherFork := by
  obtain ⟨C,g,f⟩ := shale_finite
  refine ⟨C,g,?_⟩
  intro N n
  rw [← mean_event]
  exact f _ _ (fun x => and_congr (ancestor_bounded (show reachesTarget (collatzStep x) x
    from ⟨1,rfl⟩)) (not_congr (one_stable x))) lime_other N n

end CollatzConjecture.Ceiling.FiniteParentLower
