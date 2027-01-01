import Collatz.Community.Ledger.ParentBalanceRate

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
# A monotone finite bracket for the target inequality

Use the positive probability law of PositiveFluxSampler at length L,
depth t. Mark a start if it hits 8 by ordinary date n. Write G for
the mass marked, g(z) for the mass both marked and visiting z through
date n+3. Keep the original weights throughout.

* pearl_bracket, pearl_finite. For L>=2 and K>=4, T_K=targetExcess K,
  p the vector of full visit probabilities, one has
      T_K(g) - (1-G^2) <= T_K(p) <= T_K(g) + 2(1-G)^2.
  The two endpoints tighten monotonically in n (pearl_nested).
* pearl_magnet. By ParentBalanceRate, enlarging the interval on each
  side by O_a(t^(-a)) encloses the natural-density T_K as well. This
  holds for every fixed positive integer a, all sufficiently large t,
  L>=2^(401t), and all K>=4 and dates n simultaneously.
* pearl_iff. The uninflated upper endpoint is nonpositive for
  arbitrarily large t,K (some L>=2^(401t), some n) iff every positive
  start reaches 1. No effective constants needed in this finite test.

Use the project's full common orbit and local parent criterion. The
positive part of the unobserved score needs TWO unmarked starts.
A marked arm forces either empty intersection or a common visit to
8. In the latter case the fork at 4 already spends one unit of the
two-unit bound from CommonOrbitPower. This argument uses no hypothesis
on any unobserved path. The eventual sign itself is still open.
-/

namespace CollatzConjecture.Ceiling.CertifiedPrefixBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate
open CertifiedTargetMargin (at_eight)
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

/-- Two independent samples from the finite probability law. -/
noncomputable def pearlPair (L t : ℕ) (g : ℕ → ℕ → ℝ) :=
  sprayMean L t (fun y => sprayMean L t (fun x => g x y))

lemma pearl_sub (L t : ℕ) (g h : ℕ → ℕ → ℝ) :
    pearlPair L t (fun x y => g x y-h x y) = pearlPair L t g - pearlPair L t h := by
  simp only [pearlPair,spray_minus]

lemma pearl_scale (L t : ℕ) (C : ℝ) (g : ℕ → ℕ → ℝ) :
    pearlPair L t (fun x y => C*g x y) = C*pearlPair L t g := by
  simp only [pearlPair,spray_scale]

lemma pearl_product (L t : ℕ) (f g : ℕ → ℝ) :
    pearlPair L t (fun x y => f x*g y) = sprayMean L t f*sprayMean L t g := by
  have e (y : ℕ) : sprayMean L t (fun x => f x*g y) = sprayMean L t f*g y := by
    simp only [mul_comm _ (g y),spray_scale]
  simp only [pearlPair,e,spray_scale]

lemma pearl_sum (L t : ℕ) (S : Finset ℕ) (g : ℕ → ℕ → ℕ → ℝ) :
    pearlPair L t (fun x y => ∑ z ∈ S, g z x y) = ∑ z ∈ S, pearlPair L t (g z) := by
  have v (y : ℕ) := spray_sum_all L t (fun z x => g z x y) S
  unfold pearlPair
  simp only [v]
  exact spray_sum_all L t (fun z y => sprayMean L t (fun x => g z x y)) S

lemma pearl_order (L t : ℕ) {g h : ℕ → ℕ → ℝ}
    (p : ∀ x y, 4*L ≤ x → 4*L ≤ y → g x y ≤ h x y) :
    pearlPair L t g ≤ pearlPair L t h := by
  unfold pearlPair
  rw [spray_atoms,spray_atoms L t (fun y => sprayMean L t (fun x => h x y))]
  refine sum_le_sum fun y hy => mul_le_mul_of_nonneg_left ?_ (spray_atom_nn L t y)
  rw [spray_atoms,spray_atoms L t (fun x => h x y)]
  exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
    (p x y (mem_Ico.mp hx).1 (mem_Ico.mp hy).1) (spray_atom_nn L t x)

lemma pearl_zero (L t : ℕ) : pearlPair L t (fun _ _ => 0) = 0 := by
  simp only [pearlPair,sprayMean,spray_zero,zero_div]

end CollatzConjecture.Ceiling.CertifiedPrefixBalance

namespace CollatzConjecture.Ceiling.CertifiedPrefixBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate
open CertifiedTargetMargin (at_eight)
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

/-- Unnormalised visits from just the marked starts. -/
noncomputable def pearlVisits (L t : ℕ) (P : ℕ → Prop) (z : ℕ) :=
  sprayMean L t (fun x => flag (P x)*flag (reachesTarget z x))

noncomputable def pearlTest (L t : ℕ) (P : ℕ → Prop) (g : Set ℕ → ℝ) :=
  pearlPair L t (fun x y => (flag (P x)*flag (P y))*g (Common x y))

lemma pearl_full (L t : ℕ) :
    pearlVisits L t (fun _ => True) = foamVisits L t := by
  ext z
  simp only [pearlVisits,flag_yes True.intro,one_mul,foamVisits,foamRead]

lemma pearl_difference (L t : ℕ) (P : ℕ → Prop) (g h : Set ℕ → ℝ) :
    pearlTest L t P (fun s => g s-h s) = pearlTest L t P g - pearlTest L t P h := by
  simp only [pearlTest,mul_sub,pearl_sub]

lemma pearl_multiple (L t : ℕ) (P : ℕ → Prop) (C : ℝ) (g : Set ℕ → ℝ) :
    pearlTest L t P (fun s => C*g s) = C*pearlTest L t P g := by
  unfold pearlTest
  simp only [mul_left_comm _ C,pearl_scale]

lemma pearl_series (L t : ℕ) (P : ℕ → Prop) (S : Finset ℕ) (g : ℕ → Set ℕ → ℝ) :
    pearlTest L t P (fun s => ∑ z ∈ S, g z s) = ∑ z ∈ S, pearlTest L t P (g z) := by
  unfold pearlTest
  simp only [mul_sum]
  exact pearl_sum L t S (fun z x y => (flag (P x)*flag (P y))*g z (Common x y))

lemma pearl_square (L t : ℕ) (P : ℕ → Prop) (z : ℕ) :
    pearlTest L t P (fun s => flag (z ∈ s)) = pearlVisits L t P z ^ 2 := by
  let f (x : ℕ) := flag (P x)*flag (reachesTarget z x)
  have w (x y : ℕ) : flag (P x)*flag (P y)*flag (z ∈ Common x y) = f x*f y := by
    change _ * flag (reachesTarget z x ∧ reachesTarget z y) = _
    by_cases h : reachesTarget z y <;> by_cases q : reachesTarget z x <;> simp [h,q,f,flag]
  simp only [pearlTest,w,pearl_product,sq]
  rfl

lemma pearl_parent (L t : ℕ) (P : ℕ → Prop) (z : ℕ) :
    pearlTest L t P (fun s => delta s z) = targetBalance (pearlVisits L t P) z := by
  unfold delta
  rw [pearl_difference,pearl_square,pearl_series L t P _ (fun u s => flag (u ∈ s))]
  simp only [pearl_square,targetBalance]

end CollatzConjecture.Ceiling.CertifiedPrefixBalance

namespace CollatzConjecture.Ceiling.CertifiedPrefixBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate
open CertifiedTargetMargin (at_eight)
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

lemma pearl_neg (L t : ℕ) (P : ℕ → Prop) (g : Set ℕ → ℝ) :
    pearlTest L t P (fun s => -g s) = -pearlTest L t P g := by
  simpa only [neg_one_mul] using pearl_multiple L t P (-1) g

lemma pearl_absolute (L t : ℕ) (P : ℕ → Prop) (z : ℕ) :
    pearlTest L t P (fun s => |delta s z|) = |targetBalance (pearlVisits L t P) z| := by
  rw [← pearl_parent]
  have nn (x y : ℕ) := mul_nonneg (flag_bounds (P x)).1 (flag_bounds (P y)).1
  by_cases p : Cyclic z
  · have h : pearlTest L t P (fun s => delta s z) ≤ 0 := by
      rw [← pearl_zero L t]
      exact pearl_order L t fun x y _ _ => mul_nonpos_of_nonneg_of_nonpos (nn x y)
        (delta_periodic p x y)
    rw [abs_of_nonpos h,← pearl_neg]
    simp only [pearlTest,abs_of_nonpos (delta_periodic p _ _)]
  have h : 0 ≤ pearlTest L t P (fun s => delta s z) := by
    rw [← pearl_zero L t]
    exact pearl_order L t fun x y _ _ => mul_nonneg (nn x y) (delta_transient p x y)
  rw [abs_of_nonneg h]
  simp only [pearlTest,abs_of_nonneg (delta_transient p _ _)]

lemma pearl_reference (L t : ℕ) (P : ℕ → Prop) :
    targetBalance (pearlVisits L t P) 4 = -(pearlVisits L t P 8 ^ 2) := by
  rw [← pearl_parent,← pearl_square,← pearl_neg]
  simp only [pearlTest,delta_four]

lemma pearl_head (k : 4 ≤ K) (L t : ℕ) (P : ℕ → Prop) :
    pearlTest L t P (headSum K) = targetExcess K (pearlVisits L t P) + 2*pearlVisits L t P 8 ^ 2 := by
  have m : 4 ∈ range (K+1) := mem_range.mpr (by omega)
  unfold headSum
  rw [pearl_series L t P _ (fun z s => |delta s z|)]
  simp only [pearl_absolute]
  rw [← add_sum_erase _ _ m,pearl_reference,abs_neg,abs_of_nonneg (sq_nonneg _),targetExcess]
  ring

noncomputable def pearlScore (K : ℕ) (s : Set ℕ) :=
  headSum K s - 2*flag (8 ∈ s)

lemma pearl_score (k : 4 ≤ K) (L t : ℕ) (P : ℕ → Prop) :
    pearlTest L t P (pearlScore K) = targetExcess K (pearlVisits L t P) := by
  unfold pearlScore
  rw [pearl_difference,pearl_multiple,pearl_square,pearl_head k,add_sub_cancel_right]

end CollatzConjecture.Ceiling.CertifiedPrefixBalance

namespace CollatzConjecture.Ceiling.CertifiedPrefixBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate
open CertifiedTargetMargin (at_eight)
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

lemma pearl_floor (k : 4 ≤ K) (x y : ℕ) :
    -1 ≤ pearlScore K (Common x y) := by
  have v : |delta (Common x y) 4| ≤ headSum K (Common x y) :=
    single_le_sum (f:=fun z => |delta (Common x y) z|) (fun _ _ => abs_nonneg _)
      (mem_range.mpr (by omega : 4 < K+1))
  rw [delta_four,abs_neg,abs_of_nonneg (flag_bounds _).1] at v
  unfold pearlScore
  linarith only [v,(flag_bounds (8 ∈ Common x y)).2]

lemma pearl_ceiling (K x y : ℕ) : pearlScore K (Common x y) ≤ 2 := by
  unfold pearlScore
  linarith only [score_bound K x y,points_upper x y,(flag_bounds (8 ∈ Common x y)).1]

lemma pearl_home (K : ℕ) (u : 4 < x) (v : 4 < y) (p : One x ∨ One y) :
    pearlScore K (Common x y) ≤ 0 := by
  by_cases h : (Common x y).Nonempty
  · have a := same_one (common_nonempty.mp h)
    have b : One x := p.elim id a.mpr
    have d : 8 ∈ Common x y := ⟨at_eight u b,at_eight v (a.mp b)⟩
    rw [pearlScore,flag_yes d]
    linarith only [score_bound K x y,points_upper x y]
  have e (z : ℕ) : z ∉ Common x y := fun q => h ⟨_,q⟩
  have f (z : ℕ) := delta_absent (e z)
  simp only [pearlScore,headSum,f,abs_zero,sum_const_zero,flag_no (e 8),mul_zero,sub_zero,le_refl]

lemma pearl_flag_le {Q : ℕ → Prop} (p : ∀ i, P i → Q i) (x y : ℕ) :
    flag (P x)*flag (P y) ≤ flag (Q x)*flag (Q y) := by
  have a (i : ℕ) : flag (P i) ≤ flag (Q i) := by
    by_cases h : P i
    · rw [flag_yes h,flag_yes (p _ h)]
    rw [flag_no h]
    exact (flag_bounds _).1
  exact mul_le_mul (a x) (a y) (flag_bounds _).1 (flag_bounds _).1

lemma pearl_increase (k : 4 ≤ K) {Q : ℕ → Prop} (p : ∀ i, P i → Q i) (x y : ℕ) :
    flag (P x)*flag (P y)-flag (Q x)*flag (Q y) ≤
      flag (Q x)*flag (Q y)*pearlScore K (Common x y)-
      flag (P x)*flag (P y)*pearlScore K (Common x y) := by
  have v := pearl_flag_le p x y
  rw [← sub_mul]
  linarith only [mul_le_mul_of_nonneg_left (pearl_floor k x y) (sub_nonneg.mpr v)]

end CollatzConjecture.Ceiling.CertifiedPrefixBalance

namespace CollatzConjecture.Ceiling.CertifiedPrefixBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate
open CertifiedTargetMargin (at_eight)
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

lemma pearl_more (K : ℕ) {Q : ℕ → Prop} (p : ∀ i, P i → Q i)
    (q : ∀ i, Q i → One i) (u : 4 < x) (v : 4 < y) :
    flag (Q x)*flag (Q y)*pearlScore K (Common x y) ≤
      flag (P x)*flag (P y)*pearlScore K (Common x y) := by
  by_cases a : Q x
  · exact mul_le_mul_of_nonpos_right (pearl_flag_le p x y) (pearl_home K u v (Or.inl (q _ a)))
  simp only [flag_no a,flag_no (mt (p _) a),zero_mul,le_refl]

/-- A positive contribution to the error can only come from a pair
    with both starts unmarked. -/
lemma pearl_mixed (K : ℕ) (p : ∀ i, P i → One i) (u : 4 < x) (v : 4 < y) :
    flag True*flag True*pearlScore K (Common x y)-
      flag (P x)*flag (P y)*pearlScore K (Common x y) ≤
      2*((1-flag (P x))*(1-flag (P y))) := by
  by_cases a : P x ∨ P y
  · rw [← sub_mul]
    have b := pearl_home K u v (a.imp (p x) (p y))
    have c := pearl_flag_le (Q:=fun _ => True) (fun _ _ => True.intro) (P:=P) x y
    exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr c) b).trans
      (mul_nonneg (by norm_num) (mul_nonneg (sub_nonneg.mpr (flag_bounds _).2)
        (sub_nonneg.mpr (flag_bounds _).2)))
  obtain ⟨a,b⟩ := not_or.mp a
  simpa only [flag_yes True.intro,flag_no a,flag_no b,zero_mul,one_mul,mul_one,sub_zero]
    using pearl_ceiling K x y

end CollatzConjecture.Ceiling.CertifiedPrefixBalance

namespace CollatzConjecture.Ceiling.CertifiedPrefixBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate
open CertifiedTargetMargin (at_eight)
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

lemma pearl_lower (k : 4 ≤ K) {Q : ℕ → Prop} (p : ∀ i, P i → Q i) (L t : ℕ) :
    foamRead L t P ^ 2 - foamRead L t Q ^ 2 ≤
      targetExcess K (pearlVisits L t Q)-targetExcess K (pearlVisits L t P) := by
  rw [← pearl_score k,← pearl_score k,foamRead,foamRead,sq,sq,← pearl_product,
    ← pearl_product,← pearl_sub,pearlTest,pearlTest,← pearl_sub]
  exact pearl_order L t fun x y _ _ => pearl_increase k p x y

lemma pearl_improve (k : 4 ≤ K) {Q : ℕ → Prop} (p : ∀ i, P i → Q i)
    (q : ∀ i, Q i → One i) (l : 2 ≤ L) (t : ℕ) :
    targetExcess K (pearlVisits L t Q) ≤ targetExcess K (pearlVisits L t P) := by
  rw [← pearl_score k,← pearl_score k]
  exact pearl_order L t fun x y hx hy => pearl_more K p q (by omega) (by omega)

lemma pearl_upper (k : 4 ≤ K) (p : ∀ i, P i → One i) (l : 2 ≤ L) (t : ℕ) :
    targetExcess K (foamVisits L t)-targetExcess K (pearlVisits L t P) ≤
      2*(1-foamRead L t P)^2 := by
  have v : 1-foamRead L t P = sprayMean L t (fun x => 1-flag (P x)) := by
    rw [spray_minus,spray_one (by omega : 0 < L),foamRead]
  rw [← pearl_full,← pearl_score k,← pearl_score k,pearlTest,pearlTest,← pearl_sub,
    v,sq,← pearl_product,← pearl_scale]
  exact pearl_order L t fun x y hx hy => pearl_mixed K p (by omega) (by omega)

/-- Deterministic sandwich. The loss on the upper side is quadratic
    in the total weight of the still unmarked starts. -/
theorem pearl_bracket (k : 4 ≤ K) (p : ∀ i, P i → One i) (l : 2 ≤ L) (t : ℕ) :
    targetExcess K (pearlVisits L t P) - (1-foamRead L t P ^ 2) ≤ targetExcess K (foamVisits L t) ∧
    targetExcess K (foamVisits L t) ≤ targetExcess K (pearlVisits L t P) + 2*(1-foamRead L t P)^2 := by
  have b := pearl_lower k (P:=P) (Q:=fun _ => True) (fun _ _ => True.intro) L t
  have e : foamRead L t (fun _ => True) = 1 := by
    simpa only [foamRead,flag_yes True.intro] using spray_one (by omega : 0 < L) t
  rw [e,pearl_full] at b
  constructor
  · linarith only [b]
  linarith only [pearl_upper k p l t]

end CollatzConjecture.Ceiling.CertifiedPrefixBalance

namespace CollatzConjecture.Ceiling.CertifiedPrefixBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate
open CertifiedTargetMargin (at_eight)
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

/-- The date and every iteration in this test use the ordinary map. -/
def PearlHit (n x : ℕ) := ∃ i ∈ range (n+1), collatzStep^[i] x = 8

def PearlSeen (n z x : ℕ) := ∃ i ∈ range (n+4), collatzStep^[i] x = z

lemma pearl_hit_mono (h : n ≤ m) (x : ℕ) (p : PearlHit n x) : PearlHit m x := by
  obtain ⟨i,u,v⟩ := p
  exact ⟨i,mem_range.mpr (by have := mem_range.mp u; omega),v⟩

lemma pearl_home_from (i : ℕ) (p : collatzStep^[i] x = 8) :
    collatzStep^[3+i] x = 1 := by
  rw [Function.iterate_add_apply,p]
  decide

lemma pearl_known (n x : ℕ) (p : PearlHit n x) : One x := by
  obtain ⟨i,_,v⟩ := p
  exact ⟨_,pearl_home_from i v⟩

lemma pearl_seen (p : PearlHit n x) (z : ℕ) :
    PearlSeen n z x ↔ reachesTarget z x := by
  constructor
  · rintro ⟨i,_,v⟩
    exact ⟨i,v⟩
  rintro ⟨j,rfl⟩
  by_cases a : j < n+4
  · exact ⟨j,mem_range.mpr a,rfl⟩
  obtain ⟨i,u,v⟩ := p
  have b := mem_range.mp u
  have e : collatzStep^[j] x = collatzStep^[j-(3+i)] 1 := by
    conv => lhs; rw [show j=j-(3+i)+(3+i) by omega,Function.iterate_add_apply,pearl_home_from i v]
  rw [e]
  rcases iterate_one_mem (j-(3+i)) with q|q|q
  · exact ⟨3+i,mem_range.mpr (by omega),(pearl_home_from i v).trans q.symm⟩
  · refine ⟨2+i,mem_range.mpr (by omega),?_⟩
    rw [Function.iterate_add_apply,v,q]
    decide
  refine ⟨1+i,mem_range.mpr (by omega),?_⟩
  rw [Function.iterate_add_apply,v,q]
  decide

/-- All visits of the starts settled by date n. Only dates 0,...,n+3
    are inspected, including visits after the first hit of 8. -/
noncomputable def pearlPrefix (L t n z : ℕ) :=
  sprayMean L t (fun x => flag (PearlHit n x)*flag (PearlSeen n z x))

lemma pearl_prefix (L t n : ℕ) :
    pearlPrefix L t n = pearlVisits L t (PearlHit n) := by
  ext z
  have v (x : ℕ) : flag (PearlHit n x)*flag (PearlSeen n z x) =
      flag (PearlHit n x)*flag (reachesTarget z x) := by
    by_cases h : PearlHit n x
    · rw [pearl_seen h]
    simp only [flag_no h,zero_mul]
  simp only [pearlPrefix,v,pearlVisits]

end CollatzConjecture.Ceiling.CertifiedPrefixBalance

namespace CollatzConjecture.Ceiling.CertifiedPrefixBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate
open CertifiedTargetMargin (at_eight)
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

noncomputable def pearlLo (L t n K : ℕ) :=
  targetExcess K (pearlPrefix L t n) - (1-foamRead L t (PearlHit n)^2)

noncomputable def pearlHi (L t n K : ℕ) :=
  targetExcess K (pearlPrefix L t n) + 2*(1-foamRead L t (PearlHit n))^2

lemma pearl_prob (l : 0 < L) (t n : ℕ) : foamRead L t (PearlHit n) ≤ 1 := by
  rw [← spray_one l t]
  exact spray_order (fun _ => (flag_bounds _).2) L t

lemma pearl_mass_mono (L t : ℕ) (h : n ≤ m) :
    foamRead L t (PearlHit n) ≤ foamRead L t (PearlHit m) := by
  apply spray_order _ L t
  intro i
  by_cases a : PearlHit n i
  · rw [flag_yes a,flag_yes (pearl_hit_mono h i a)]
  rw [flag_no a]
  exact (flag_bounds _).1

/-- Extending the computation can only tighten the interval on both sides. -/
theorem pearl_nested (k : 4 ≤ K) (l : 2 ≤ L) (t : ℕ) (h : n ≤ m) :
    pearlLo L t n K ≤ pearlLo L t m K ∧ pearlHi L t m K ≤ pearlHi L t n K := by
  unfold pearlLo pearlHi
  rw [pearl_prefix,pearl_prefix]
  constructor
  · linarith only [pearl_lower k (pearl_hit_mono h) L t]
  exact add_le_add (pearl_improve k (pearl_hit_mono h) (pearl_known m) l t)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (sub_nonneg.mpr (pearl_prob (by omega : 0 < L) t m))
      (sub_le_sub_left (pearl_mass_mono L t h) 1) 2) (by norm_num))

theorem pearl_finite (k : 4 ≤ K) (l : 2 ≤ L) (t n : ℕ) :
    pearlLo L t n K ≤ targetExcess K (foamVisits L t) ∧
    targetExcess K (foamVisits L t) ≤ pearlHi L t n K := by
  rw [pearlLo,pearlHi,pearl_prefix]
  exact pearl_bracket k (pearl_known n) l t

/-- A simultaneous finite observation bound for the limiting target
inequality at every height and every ordinary deadline. -/
theorem pearl_magnet (b : DensityList f) (a : ℕ) (u : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℕ in atTop, ∀ L ≥ 2^(401*t), ∀ K ≥ 4, ∀ n : ℕ,
      pearlLo L t n K - B/(t:ℝ)^a ≤ targetExcess K f ∧
      targetExcess K f ≤ pearlHi L t n K + B/(t:ℝ)^a := by
  obtain ⟨B,h,v⟩ := foam_magnet b a u
  refine ⟨B,h,?_⟩
  filter_upwards [v,eventually_ge_atTop 1] with t w p L l K k n
  have g : 2 ≤ L := le_trans (Nat.le_self_pow (by omega : 401*t ≠ 0) 2) l
  obtain ⟨i,j⟩ := pearl_finite k g t n
  obtain ⟨q,r⟩ := abs_le.mp (w L l K)
  constructor <;> linarith only [i,j,q,r]

end CollatzConjecture.Ceiling.CertifiedPrefixBalance

namespace CollatzConjecture.Ceiling.CertifiedPrefixBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate
open CertifiedTargetMargin (at_eight)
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

lemma pearl_credit (k : 4 ≤ K) (l : 2 ≤ L) (t n : ℕ) :
    targetExcess K (pearlPrefix L t n) ≤ 0 := by
  have v := pearl_improve k (P:=fun _ => False) (fun _ q => q.elim)
    (pearl_known n) l t
  rw [pearl_prefix]
  refine v.trans ?_
  rw [← pearl_score k]
  simp only [pearlTest,flag_no not_false,zero_mul,pearl_zero,le_refl]

lemma pearl_settled (l : 2 ≤ L) (t : ℕ)
    (h : ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) :
    ∀ᶠ n : ℕ in atTop, foamRead L t (PearlHit n) = 1 := by
  let S := Ico (4*L) (sprayStop L t)
  have v : ∀ᶠ n : ℕ in atTop, ∀ x ∈ S, PearlHit n x := by
    refine (eventually_all_finset S).mpr fun x p => ?_
    have a := (mem_Ico.mp p).1
    obtain ⟨i,u⟩ := at_eight (by omega : 4 < x) (h x (by omega))
    filter_upwards [eventually_ge_atTop i] with n q
    exact ⟨i,mem_range.mpr (by omega),u⟩
  filter_upwards [v] with n w
  have u : sprayWeight L t (fun x => flag (PearlHit n x)) = sprayWeight L t (fun _ => 1) :=
    spray_local fun x a b => flag_yes (w x (mem_Ico.mpr ⟨a,b⟩))
  rw [foamRead,sprayMean,u,div_self (spray_pos (by omega : 0 < L) t).ne']

/-- If all positive starts reach 1, each finite sample eventually
    satisfies the sign test for all heights at once. -/
theorem pearl_true (h : ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1)
    (l : 2 ≤ L) (t : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ K ≥ 4, pearlHi L t n K ≤ 0 := by
  filter_upwards [pearl_settled l t h] with n p K k
  simpa only [pearlHi,p,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
    using pearl_credit k l t n

end CollatzConjecture.Ceiling.CertifiedPrefixBalance

namespace CollatzConjecture.Ceiling.CertifiedPrefixBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate
open CertifiedTargetMargin (at_eight)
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

/-- Failure would force a fixed positive gap at every date,
    uniformly over all sufficiently high cutoffs and sample scales. -/
theorem pearl_false (h : ¬∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) :
    ∃ K : ℕ, 4 ≤ K ∧ ∃ c : ℝ, 0 < c ∧
      ∀ᶠ t : ℕ in atTop, ∀ L ≥ 2^(401*t), ∀ J ≥ K, ∀ n : ℕ, c ≤ pearlHi L t n J := by
  obtain ⟨b,p⟩ := density_list
  rw [← target_test p] at h
  obtain ⟨J,g⟩ := not_forall.mp h
  have v : 0 < targetExcess J b := sub_pos.mpr (lt_of_not_ge g)
  obtain ⟨B,_,w⟩ := pearl_magnet p 1 (by decide)
  have e : Tendsto (fun t : ℕ => B/(t:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ⟨max 4 J,le_max_left ..,targetExcess J b/2,by positivity,?_⟩
  filter_upwards [w,e.eventually (gt_mem_nhds (half_pos v))] with t q u L l K k n
  have a : targetExcess J b ≤ targetExcess K b := excess_mono_list b ((le_max_right ..).trans k)
  have d := (q L l K ((le_max_left ..).trans k) n).2
  rw [pow_one] at d
  change B/(t:ℝ) < targetExcess J b/2 at u
  linarith only [a,d,u]

/-- A finite rational sign on any cofinal sequence suffices. No analytic
    constant or unknown orbit label appears in the test. -/
theorem pearl_iff :
    (∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) ↔
    ∀ A : ℕ, ∃ t ≥ A, ∃ L ≥ 2^(401*t), ∃ K ≥ A, ∃ n : ℕ, pearlHi L t n K ≤ 0 := by
  constructor
  · intro h A
    let L := max 2 (2^(401*A))
    obtain ⟨n,v⟩ := (pearl_true h (show 2 ≤ L from le_max_left ..) A).exists
    exact ⟨A,le_rfl,L,le_max_right ..,max 4 A,le_max_right ..,n,v _ (le_max_left ..)⟩
  intro b
  by_contra h
  obtain ⟨K,_,c,p,r⟩ := pearl_false h
  obtain ⟨N,v⟩ := eventually_atTop.1 r
  obtain ⟨t,a,L,l,J,k,n,u⟩ := b (max K N)
  have e := v _ ((le_max_right ..).trans a) L l J ((le_max_left ..).trans k) n
  exact p.not_ge (e.trans u)

end CollatzConjecture.Ceiling.CertifiedPrefixBalance
