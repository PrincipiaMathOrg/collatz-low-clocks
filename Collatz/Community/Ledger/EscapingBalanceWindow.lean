import Collatz.Community.Ledger.VisitThresholdIndex
import Collatz.Community.Ledger.LocalBalanceSupport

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
# A balance forced in every sufficiently high band by an escaping orbit

Core graph calculation in n-85f94fbdc8. This does not use or
formalize the separate trit asymptotic there. Write f for the
ordinary natural visit densities, C for any constant in the
odd-unit bound of MovingOddLevels, and R(K)=floor(3K/2)+1.

* flannelette_floor gives 5 < 21*C*z*f(2z) at a noncyclic z
  congruent to 1 modulo 3 by taking three successive inverse lifts.
* flannelette_spike. From an unbounded a of positive visit mass,
  every K >= 3*a+1 has a site K < z <= R(K) on that path satisfying
  10*f(a) < 21*C*z*targetBalance f z.
* flannelette_list adds the lower bounds from disjoint escaping
  paths in the difference of the two finite tests. flannelette_count
  uses VisitThresholdIndex to price their net outward count at any
  fixed positive threshold.
* flannelette_test gives a sufficient criterion for NoDivergentOrbit
  using the largest positive balance in the band, allowing different
  heights at each precision. No upper estimate or cycle result is
  asserted.

Uses RayAccounting, LocalBalanceSupport and VisitThresholdIndex.
-/

namespace CollatzConjecture.Ceiling.EscapingBalanceWindow
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance MovingOddLevels LocalBalanceSupport OddThresholdGain VisitThresholdIndex
open RayAccounting (visit_nonneg visit_along visit_twice visit_parents double_off)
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


lemma flannelette_lift (p : DensityList f)
    (v : ¬Cyclic z) (q : 4*z = 3*x+1) :
    f (2*(4*z)) + f x ≤ f (2*z) := by
  have g : 4*z = 2*(2*z) := by omega
  rw [g] at q ⊢
  exact (visit_parents p (double_off (double_off v)) q).trans
    (visit_along p (visit_twice _))

lemma flannelette_lifts (p : DensityList f) (v : ¬Cyclic z) (q : 4*z = 3*x+1) :
    f (2*(64*z)) + f x + f (4*x+1) + f (16*x+5) ≤ f (2*z) := by
  have a := flannelette_lift p v q
  have e : ¬Cyclic (4*z) := by
    rw [show 4*z = 2*(2*z) by omega]
    exact double_off (double_off v)
  have d : ¬Cyclic (4*(4*z)) := by
    rw [show 4*(4*z) = 2*(2*(4*z)) by omega]
    exact double_off (double_off e)
  have b := flannelette_lift (x:=4*x+1) p e (by omega)
  have c := flannelette_lift (x:=16*x+5) p d (by omega)
  rw [show 4*(4*(4*z)) = 64*z by omega] at c
  linarith only [a,b,c]

lemma flannelette_unit (c : DahliaFloor C) (p : DensityList f)
    (o : Odd x) (q : ¬3 ∣ x) (u : n*x < 64*z) :
    (n:ℝ) < 64*C*z*f x := by
  have h := c.2 _ p x o q
  have y : (0:ℝ) < x := by exact_mod_cast o.pos
  have l : (n:ℝ)*(x:ℝ) < 64*z := by exact_mod_cast u
  rw [div_le_iff₀ y] at h
  have t := pos_of_mul_pos_left (zero_lt_one.trans_le h) y.le
  calc
    _ ≤ n*(C*f x*x) := by simpa only [mul_one] using mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) n)
    _ = n*x*(C*f x) := by ring
    _ < 64*z*(C*f x) := mul_lt_mul_of_pos_right l t
    _ = _ := by ring

end CollatzConjecture.Ceiling.EscapingBalanceWindow

namespace CollatzConjecture.Ceiling.EscapingBalanceWindow
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance MovingOddLevels LocalBalanceSupport OddThresholdGain VisitThresholdIndex
open RayAccounting (visit_nonneg visit_along visit_twice visit_parents double_off)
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


/-- Three successive odd inverse choices. If the first is lost,
both the second and the third are units. -/
lemma flannelette_three (c : DahliaFloor C) (p : DensityList f)
    (q : 4*z = 3*x+1) :
    15 < 64*C*z * (f x + f (4*x+1) + f (16*x+5)) := by
  have v := c.1
  have a := visit_nonneg p x
  have b := visit_nonneg p (4*x+1)
  have d := visit_nonneg p (16*x+5)
  rw [mul_add,mul_add]
  by_cases m : 3 ∣ x
  · have u := flannelette_unit (x:=4*x+1) (z:=z) (n:=12) c p
      (Nat.odd_iff.mpr (by omega)) (by omega) (by omega)
    have w := flannelette_unit (x:=16*x+5) (z:=z) (n:=3) c p
      (Nat.odd_iff.mpr (by omega)) (by omega) (by omega)
    norm_num only [Nat.cast_ofNat] at u w
    linarith only [u,w,show 0 ≤ 64*C*z*f x by positivity]
  have u := flannelette_unit (x:=x) (z:=z) (n:=48) c p
    (Nat.odd_iff.mpr (by omega)) m (by omega)
  norm_num only [Nat.cast_ofNat] at u
  linarith only [u,show 0 ≤ 64*C*z*f (4*x+1) by positivity,
    show 0 ≤ 64*C*z*f (16*x+5) by positivity]

noncomputable def flanneletteGap (C : ℝ) (f : ℕ → ℝ) (z : ℕ) :=
  5 - 21*C*z*f (2*z)

lemma flannelette_grows (c : DahliaFloor C) (p : DensityList f)
    (v : ¬Cyclic z) (u : z%3 = 1) :
    64 * flanneletteGap C f z < flanneletteGap C f (64*z) := by
  have q : 4*z = 3*(4*z/3)+1 := by omega
  have l := c.1
  have h := mul_le_mul_of_nonneg_left (flannelette_lifts p v q)
    (show 0 ≤ 64*C*z by positivity)
  have a := flannelette_three c p q
  rw [flanneletteGap,flanneletteGap,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [a,h]

lemma flannelette_off (v : ¬Cyclic z) : ¬Cyclic (64*z) := by
  rw [show 64*z = 2*(2*(2*(2*(2*(2*z))))) by omega]
  exact double_off (double_off (double_off (double_off (double_off (double_off v)))))

lemma flannelette_bound (c : DahliaFloor C) (p : DensityList f)
    (v : ¬Cyclic z) (u : z%3 = 1) (n : ℕ) :
    64^n * flanneletteGap C f z ≤ 5 := by
  induction n generalizing z with
  | zero =>
    have a := c.1
    have d := visit_nonneg p (2*z)
    rw [pow_zero,one_mul,flanneletteGap]
    exact sub_le_self _ (by positivity)
  | succ n ih =>
    rw [pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (flannelette_grows c p v u).le (by positivity)).trans
      (ih (flannelette_off v) (by omega))

end CollatzConjecture.Ceiling.EscapingBalanceWindow

namespace CollatzConjecture.Ceiling.EscapingBalanceWindow
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance MovingOddLevels LocalBalanceSupport OddThresholdGain VisitThresholdIndex
open RayAccounting (visit_nonneg visit_along visit_twice visit_parents double_off)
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


lemma flannelette_nonpos (c : DahliaFloor C) (p : DensityList f)
    (v : ¬Cyclic z) (u : z%3 = 1) :
    flanneletteGap C f z ≤ 0 := by
  by_contra! h
  obtain ⟨n,d⟩ := pow_unbounded_of_one_lt (5 / flanneletteGap C f z)
    (show (1:ℝ) < 64 by norm_num)
  exact (flannelette_bound c p v u n).not_gt ((div_lt_iff₀ h).mp d)

/-- A strict lower bound on the doubling parent at a noncyclic
site congruent to 1 mod 3. -/
theorem flannelette_floor (c : DahliaFloor C) (p : DensityList f)
    (v : ¬Cyclic z) (u : z%3 = 1) :
    5 < 21*C*z*f (2*z) := by
  have e := (flannelette_grows c p v u).trans_le
    (flannelette_nonpos c p (flannelette_off v) (by omega))
  unfold flanneletteGap at e
  linarith only [e]

lemma flannelette_price (c : DahliaFloor C) (p : DensityList f)
    (o : Odd x) (v : ¬Cyclic (3*x+1)) (h : 0 < f x) :
    10*f x < 21*C*((3*x+1:ℕ):ℝ)*targetBalance f (3*x+1) := by
  have w := flannelette_floor c p v (by omega)
  have l := c.1
  have b := canvas_fork p o v
  unfold entrance at b
  calc
    _ = 5*(2*f x) := by ring
    _ < 21*C*((3*x+1:ℕ):ℝ)*f (2*(3*x+1))*(2*f x) :=
      mul_lt_mul_of_pos_right w (by positivity)
    _ = 21*C*((3*x+1:ℕ):ℝ)*(2*f x*f (2*(3*x+1))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left b (by positivity)

end CollatzConjecture.Ceiling.EscapingBalanceWindow

namespace CollatzConjecture.Ceiling.EscapingBalanceWindow
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance MovingOddLevels LocalBalanceSupport OddThresholdGain VisitThresholdIndex
open RayAccounting (visit_nonneg visit_along visit_twice visit_parents double_off)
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


/-- The window after a height K ends at the largest possible first
crossing from a start whose first step is still below the cut. -/
def flanneletteTop (K : ℕ) := 3*K/2+1

lemma flannelette_cross (h : ¬Bounded a) (l : 3*a+1 ≤ K) :
    ∃ x : ℕ, reachesTarget x a ∧ Odd x ∧ K < 3*x+1 ∧ 3*x+1 ≤ flanneletteTop K := by
  have e : ∃ n : ℕ, K < collatzStep^[n] a := by
    by_contra! p
    exact h ⟨K,p⟩
  have t := Nat.find_spec e
  have b (n : ℕ) (g : n < Nat.find e) : collatzStep^[n] a ≤ K :=
    le_of_not_gt (Nat.find_min e g)
  cases q : Nat.find e with
  | zero =>
    rw [q,Function.iterate_zero_apply] at t
    omega
  | succ n =>
    rw [q,Function.iterate_succ_apply'] at t
    have j := b n (by omega)
    have m : collatzStep^[n] a ∈ surtoutOut K :=
      mem_filter.mpr ⟨mem_range.mpr (by omega),t⟩
    obtain ⟨_,o,d⟩ := surtout_odd.mp m
    refine ⟨_,⟨n,rfl⟩,o,d,?_⟩
    cases n with
    | zero =>
      rw [Function.iterate_zero_apply] at d
      omega
    | succ i =>
      have u := b i (by omega)
      rw [Function.iterate_succ_apply'] at o ⊢
      have y := Nat.odd_iff.mp o
      unfold flanneletteTop
      simp only [collatzStep,Nat.even_iff] at y ⊢
      split at y <;> split <;> omega

/-- Each sufficiently high cut has a positive balance of order
at least 1/K if a positive-density orbit escapes. -/
theorem flannelette_spike (c : DahliaFloor C) (p : DensityList f)
    (h : ¬Bounded a) (q : 0 < f a) (l : 3*a+1 ≤ K) :
    ∃ z, K < z ∧ z ≤ flanneletteTop K ∧ reachesTarget z a ∧
      10*f a < 21*C*z*targetBalance f z := by
  obtain ⟨x,r,o,b,d⟩ := flannelette_cross h l
  have w : reachesTarget (3*x+1) a := follows r ⟨1,by
    change collatzStep x = _
    rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr o)]⟩
  have u : ¬Cyclic (3*x+1) := fun s => h ((ancestor_bounded w).mpr s.bounded)
  have v := visit_along p r
  exact ⟨_,b,d,w,(mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 10)).trans_lt
    (flannelette_price c p o u (q.trans_le v))⟩

end CollatzConjecture.Ceiling.EscapingBalanceWindow

namespace CollatzConjecture.Ceiling.EscapingBalanceWindow
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance MovingOddLevels LocalBalanceSupport OddThresholdGain VisitThresholdIndex
open RayAccounting (visit_nonneg visit_along visit_twice visit_parents double_off)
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


lemma flannelette_sum (f : ℕ → ℝ) (k : 4 ≤ K) :
    ∑ z ∈ Ioc K (flanneletteTop K), |targetBalance f z| =
    targetExcess (flanneletteTop K) f - targetExcess K f := by
  let S := (range (K+1)).erase 4
  let B := Ioc K (flanneletteTop K)
  have w : K ≤ flanneletteTop K := by unfold flanneletteTop;omega
  have g : (range (flanneletteTop K + 1)).erase 4 = S ∪ B := by
    ext z
    simp only [S,B,mem_erase,mem_range,mem_union,mem_Ioc]
    omega
  have d : Disjoint S B := disjoint_left.mpr fun z a b => by
    have := mem_range.mp (mem_erase.mp a).2
    have := (mem_Ioc.mp b).1
    omega
  rw [targetExcess,targetExcess,g,sum_union d]
  unfold S B
  ring

/-- A different large positive balance in the band for every orbit
in a finite disjoint list. The total price is additive. -/
theorem flannelette_list (c : DahliaFloor C) (p : DensityList f)
    (k : 4 ≤ K) (h : ∀ a ∈ A, ¬Bounded a) (q : ∀ a ∈ A, 0 < f a)
    (l : ∀ a ∈ A, 3*a+1 ≤ K)
    (d : ∀ a ∈ A, ∀ b ∈ A, ∀ z, reachesTarget z a → reachesTarget z b → a=b) :
    10*(∑ a ∈ A, f a) ≤ 21*C*(flanneletteTop K:ℝ)*
      (targetExcess (flanneletteTop K) f - targetExcess K f) := by
  have v := c.1
  have b (a : ℕ) (u : a ∈ A) := flannelette_spike c p (h a u) (q a u) (l a u)
  choose! Z g using b
  have i : Set.InjOn Z (↑A : Set ℕ) := by
    intro x hx y hy e
    exact d x hx y hy (Z y) (e ▸ (g x hx).2.2.1) (g y hy).2.2.1
  have s : A.image Z ⊆ Ioc K (flanneletteTop K) := by
    intro z m
    obtain ⟨x,u,rfl⟩ := mem_image.mp m
    exact mem_Ioc.mpr ⟨(g x u).1,(g x u).2.1⟩
  rw [← flannelette_sum _ k,mul_sum]
  calc
    _ ≤ ∑ a ∈ A, 21*C*(flanneletteTop K:ℝ)*|targetBalance f (Z a)| := by
      refine sum_le_sum fun a u => ?_
      obtain ⟨_,r,_,t⟩ := g a u
      refine t.le.trans ?_
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr r) (by positivity)) (abs_nonneg _))
    _ = 21*C*(flanneletteTop K:ℝ)*
        ∑ z ∈ A.image Z, |targetBalance f z| := by rw [sum_image i,mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg s fun _ _ _ => abs_nonneg _) (by positivity)

end CollatzConjecture.Ceiling.EscapingBalanceWindow

namespace CollatzConjecture.Ceiling.EscapingBalanceWindow
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance MovingOddLevels LocalBalanceSupport OddThresholdGain VisitThresholdIndex
open RayAccounting (visit_nonneg visit_along visit_twice visit_parents double_off)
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


/-- Smallness of just the largest positive balance in a moving
window would prove the boundedness step. -/
theorem flannelette_test (p : DensityList f)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ K : ℕ in atTop, ∀ z, K < z →
       z ≤ flanneletteTop K → K * targetBalance f z ≤ ε) :
    NoDivergentOrbit := by
  intro n g
  change Bounded n
  by_contra v
  obtain ⟨a,r,q⟩ := surtout_seen p g
  have b : ¬Bounded a := fun h => v ((ancestor_bounded r).mpr h)
  obtain ⟨C,c⟩ := dahlia_floor
  have j := c.1
  obtain ⟨K,d,k⟩ := ((w (10*f a/(42*C)) (by positivity)).and_eventually
    (eventually_ge_atTop (3*a+1))).exists
  obtain ⟨z,l,u,_,h⟩ := flannelette_spike c p b q k
  have t := (le_div_iff₀ (by positivity : 0 < 42*C)).mp (d z l u)
  have e : 0 < targetBalance f z :=
    pos_of_mul_pos_right ((by positivity : 0 < 10*f a).trans h) (by positivity)
  have y : (z:ℝ) ≤ 2*K := by
    exact_mod_cast (show z ≤ 2*K by unfold flanneletteTop at u;omega)
  apply (h.trans_le _).false
  calc
    _ ≤ 21*C*(2*K)*targetBalance f z := by gcongr
    _ = K * targetBalance f z * (42*C) := by ring
    _ ≤ _ := t

/-- A fixed positive threshold extracts finitely many disjoint
witnesses, with a price per unit of net outward count. -/
theorem flannelette_count (c : DahliaFloor C) (p : DensityList f) (e : 0 < ε) :
    ∀ᶠ K : ℕ in atTop,
      10*ε*(surtoutCount (surtoutOut K) f ε - surtoutCount (surtoutIn K) f ε) ≤
      21*C*(flanneletteTop K:ℝ)*(targetExcess (flanneletteTop K) f - targetExcess K f) := by
  obtain ⟨S,A,d,h,w⟩ := surtout_stable p e
  have q (a : ℕ) (u : a ∈ A) : ε < f a :=
    (d a).mpr ⟨a,h.1 u,0,rfl⟩
  have a : ∀ᶠ K : ℕ in atTop, ∀ x ∈ A, 3*x+1 ≤ K :=
    (Finset.eventually_all _).mpr fun x _ => eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop 4,a,w] with K k l b
  rw [b]
  apply le_trans _ (flannelette_list c p k h.2.1 (fun x u => e.trans (q x u)) l h.2.2.1)
  have s := sum_le_sum (s:=A) (f:=fun _ => ε) (g:=f) fun x u => (q x u).le
  rw [sum_const,nsmul_eq_mul] at s
  rw [mul_assoc,mul_comm ε]
  exact mul_le_mul_of_nonneg_left s (by norm_num)

end CollatzConjecture.Ceiling.EscapingBalanceWindow
