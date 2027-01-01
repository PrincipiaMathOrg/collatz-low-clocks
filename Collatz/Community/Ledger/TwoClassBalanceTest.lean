import Collatz.Community.Ledger.EscapingBalanceWindow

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
# Two residue classes of positive balances and the signs of the other gates

This is the maximum test in n-f18832cd3e, with limit stated directly
in terms of natural visiting densities on unbounded paths. No trit
asymptotic, image theorem or numerical computation enters the proof.

Let f be the ordinary visiting densities and b(z) their parent balance.
At K retain K < z <= floor(3*K/2)+1 with z = 22 or 34 modulo 36
and b(z) > z^(-43/22). Take the maximum of b(z)/(2*f(2*z)) on
the retained list, including a zero. The denominator is positive
at these sites.

* finette_path uses the first odd site above K/2. Its previous odd
  input is in the lower half and the two intervening ordinary steps
  must be one odd step followed by exactly one halving.
* finette_stable prices each fixed positive threshold. It holds
  for any further lower cut on z*b(z) tending to zero. finette_joint
  needs the other signs only through K.
* finette_compare, finette_limit and finette_zero. The strict comparison
  at every fixed positive threshold is eventually correct, including
  at equality. The maximum tends to the supremum of visiting masses
  at unbounded sites with zero included. Vanishing is equivalent to
  NoDivergentOrbit.
* finette_magnet uses the absence of a negative balance outside 4
  for NoNontrivialCycle. Both conditions remain open.

Uses the growth bound of EscapingBalanceWindow, uniform cover of
VisitThresholdIndex, LocalBalanceSupport for odd multiples of three,
and the gate decomposition of OddEndpointTest.
-/

namespace CollatzConjecture.Ceiling.TwoClassBalanceTest
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance MovingOddLevels LocalBalanceSupport OddThresholdGain VisitThresholdIndex OddEndpointTest EscapingBalanceWindow
open RayAccounting (visit_nonneg visit_along density_ceiling)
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


/-- The nonpositive comparisons in the sign leave these two classes. -/
def FinetteClass (z : ℕ) := z%36 = 22 ∨ z%36 = 34

def FinetteHigh (K x : ℕ) := Odd x ∧ K < 2*x

lemma finette_bound (l : 3*a+1 ≤ K) (n : ℕ)
    (e : ∀ i < n, ¬ FinetteHigh K (collatzStep^[i] a)) :
    collatzStep^[n] a ≤ flanneletteTop K := by
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply]
    unfold flanneletteTop
    omega
  | succ n ih =>
    have u := ih (fun i h => e _ (by omega : i < n+1))
    have q := e n (by omega)
    rw [Function.iterate_succ_apply']
    simp only [FinetteHigh,Nat.odd_iff,collatzStep,Nat.even_iff,flanneletteTop] at u q ⊢
    split <;> omega

/-- Look for the first odd vertex above half the cut. Before this
point the full trajectory stays below the top of the short band. -/
lemma finette_find (v : ¬Bounded a) (l : 3*a+1 ≤ K) :
    ∃ i : ℕ, FinetteHigh K (collatzStep^[i+2] a) ∧
      ∀ j ≤ i+1, collatzStep^[j] a ≤ flanneletteTop K := by
  have g : ∃ n : ℕ, FinetteHigh K (collatzStep^[n] a) := by
    by_contra! h
    exact v ⟨flanneletteTop K,fun n => finette_bound l n (fun i _ => h i)⟩
  have b := Nat.find_spec g
  have r (j : ℕ) (u : j ≤ Nat.find g) : collatzStep^[j] a ≤ flanneletteTop K :=
    finette_bound l j (fun _ q => Nat.find_min g (q.trans_le u))
  have s : 2 ≤ Nat.find g := by
    by_contra! d
    rcases (show Nat.find g = 0 ∨ Nat.find g = 1 by omega) with e|e
    · rw [e,Function.iterate_zero_apply] at b
      exact b.2.not_ge (by omega)
    rw [e,Function.iterate_one] at b
    simp only [FinetteHigh,Nat.odd_iff,collatzStep,Nat.even_iff] at b
    split at b <;> omega
  refine ⟨Nat.find g-2,?_,fun j h => r j (by omega)⟩
  rwa [Nat.sub_add_cancel s]

lemma finette_prev (g : FinetteHigh K (collatzStep (collatzStep x)))
    (e : x ≤ flanneletteTop K) (m : collatzStep x ≤ flanneletteTop K) :
    Odd x ∧ K < 3*x+1 ∧ 3*x+1 ≤ flanneletteTop K ∧ x%4 = 3 := by
  have r : 2 * collatzStep (collatzStep x) = collatzStep x := by
    have d := Nat.odd_iff.mp g.1
    generalize collatzStep x = y at d ⊢
    simp only [collatzStep,Nat.even_iff] at d ⊢
    split <;> split at d <;> omega
  obtain ⟨o,b⟩ := g
  have d := Nat.odd_iff.mp o
  have h : Odd x := by
    rw [Nat.odd_iff]
    by_contra! s
    have t : collatzStep x = x/2 := by rw [collatzStep,ite_eq_left (Nat.even_iff.mpr (by omega))]
    unfold flanneletteTop at e
    omega
  have t : collatzStep x = 3*x+1 := by rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr h)]
  exact ⟨h,by omega,by omega,by omega⟩

end CollatzConjecture.Ceiling.TwoClassBalanceTest

namespace CollatzConjecture.Ceiling.TwoClassBalanceTest
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance MovingOddLevels LocalBalanceSupport OddThresholdGain VisitThresholdIndex OddEndpointTest EscapingBalanceWindow
open RayAccounting (visit_nonneg visit_along density_ceiling)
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


lemma finette_equal (p : DensityList f) (o : Odd x) (q : ¬Cyclic (3*x+1)) :
    f (3*x+1) = f x + f (2*(3*x+1)) ∧
    targetBalance f (3*x+1) = 2 * f x * f (2*(3*x+1)) := by
  have b := warp_fees p (3*x+1)
  rw [(felt_off p q).1,canvas_parents o,
    sum_pair (show x ≠ entrance x by unfold entrance;omega),sub_eq_zero] at b
  refine ⟨b.symm,?_⟩
  rw [canvas_value _ o,b.symm,entrance]
  ring

lemma finette_class (g : FinetteClass z) :
    ∃ x : ℕ, Odd x ∧ ¬3 ∣ x ∧ z = 3*x+1 := by
  unfold FinetteClass at g
  exact ⟨z/3,Nat.odd_iff.mpr (by omega),by omega,by omega⟩

lemma finette_path (p : DensityList f) (v : ¬Bounded a) (l : 3*a+1 ≤ K) (q : 0 < f a) :
    ∃ x, Odd x ∧ FinetteClass (3*x+1) ∧ K < 3*x+1 ∧ 3*x+1 ≤ flanneletteTop K ∧
      ¬ Cyclic (3*x+1) ∧ f a ≤ f x := by
  obtain ⟨i,g,b⟩ := finette_find v l
  let x := collatzStep^[i] a
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at g
  have h : collatzStep x ≤ flanneletteTop K := by
    have e := b (i+1) le_rfl
    rwa [Function.iterate_succ_apply'] at e
  obtain ⟨o,k,u,d⟩ := finette_prev g (b i (by omega)) h
  have r : reachesTarget x a := ⟨i,rfl⟩
  have j := visit_along p r
  have m : ¬3 ∣ x := fun t => (q.trans_le j).ne' (canvas_multiple p o t)
  have w : reachesTarget (3*x+1) a := follows r ⟨1,by
    change collatzStep x = _
    rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr o)]⟩
  have s : ¬Cyclic (3*x+1) := fun c => v ((ancestor_bounded w).mpr c.bounded)
  exact ⟨x,o,by unfold FinetteClass;omega,k,u,s,j⟩

end CollatzConjecture.Ceiling.TwoClassBalanceTest

namespace CollatzConjecture.Ceiling.TwoClassBalanceTest
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance MovingOddLevels LocalBalanceSupport OddThresholdGain VisitThresholdIndex OddEndpointTest EscapingBalanceWindow
open RayAccounting (visit_nonneg visit_along density_ceiling)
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


/-- The extra cut is on z times the positive balance. -/
def FinettePeak (f g : ℕ → ℝ) (ε : ℝ) (K : ℕ) :=
  ∃ z, K < z ∧ z ≤ flanneletteTop K ∧ FinetteClass z ∧
    g z < z * targetBalance f z ∧ 2*ε*f (2*z) < targetBalance f z

lemma finette_read (p : DensityList f) (e : 0 ≤ ε) (g : FinetteClass z)
    (b : 2*ε*f (2*z) < targetBalance f z) :
    ∃ x, z = 3*x+1 ∧ ε < f x := by
  have t := visit_nonneg p (2*z)
  have v : ¬Cyclic z := by
    intro a
    rw [felt_cycle p a] at b
    exact (not_lt_of_ge ((neg_nonpos.mpr (sq_nonneg _)).trans (by positivity))) b
  obtain ⟨x,o,_,rfl⟩ := finette_class g
  rw [(finette_equal p o v).2] at b
  refine ⟨x,rfl,?_⟩
  exact lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_right b t) (by norm_num)

lemma finette_force (p : DensityList f) (v : ¬Bounded a) (e : 0 ≤ ε)
    (b : ε < f a) (h : Tendsto w atTop (𝓝 0)) :
    ∀ᶠ K : ℕ in atTop, FinettePeak f w ε K := by
  obtain ⟨C,c⟩ := dahlia_floor
  have j := c.1
  have r := e.trans_lt b
  obtain ⟨L,u⟩ := eventually_atTop.mp (h.eventually
    (gt_mem_nhds (show (0:ℝ) < 10*f a/(21*C) by positivity)))
  filter_upwards [eventually_ge_atTop (3*a+1),eventually_ge_atTop L] with K l k
  obtain ⟨x,o,g,m,t,d,n⟩ := finette_path p v l r
  let z := 3*x+1
  have y : 0 < f (2*z) := by
    have q := flannelette_floor c p d (by omega)
    exact pos_of_mul_pos_right (lt_trans (by norm_num : (0:ℝ) < 5) q) (by positivity)
  refine ⟨z,m,t,g,?_,?_⟩
  · have s := flannelette_price c p o d (r.trans_le n)
    have a₀ := (lt_div_iff₀ (by positivity : 0 < 21*C)).mp (u z (k.trans m.le))
    apply lt_of_mul_lt_mul_right _ (le_of_lt (by positivity : 0 < 21*C))
    exact (a₀.trans_le (mul_le_mul_of_nonneg_left n (by norm_num))).trans
      (s.trans_eq (by unfold z;ring))
  rw [(finette_equal p o d).2]
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (b.trans_le n) (by norm_num)) y

end CollatzConjecture.Ceiling.TwoClassBalanceTest

namespace CollatzConjecture.Ceiling.TwoClassBalanceTest
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance MovingOddLevels LocalBalanceSupport OddThresholdGain VisitThresholdIndex OddEndpointTest EscapingBalanceWindow
open RayAccounting (visit_nonneg visit_along density_ceiling)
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


lemma finette_empty (p : DensityList f) (w : ℕ → ℝ) (e : 0 < ε)
    (b : ∀ x, ε < f x → Bounded x) :
    ∀ᶠ K : ℕ in atTop, ¬ FinettePeak f w ε K := by
  obtain ⟨S,h⟩ := surtout_cover p e
  have t : ∀ᶠ K : ℕ in atTop,
      ∀ a ∈ S, ∀ n : ℕ, 3 * collatzStep^[n] a + 1 ≤ K := by
    refine (Finset.eventually_all _).mpr ?_
    intro a u
    obtain ⟨H,d⟩ := b a ((h _).mpr ⟨a,u,0,rfl⟩)
    filter_upwards [eventually_ge_atTop (3*H+1)] with K k n
    have := d n
    omega
  filter_upwards [t] with K l
  rintro ⟨z,k,_,g,_,d⟩
  obtain ⟨x,rfl,q⟩ := finette_read p e.le g d
  obtain ⟨a,u,n,rfl⟩ := (h x).mp q
  exact k.not_ge (l a u n)

/-- At every fixed threshold, presence of the two-class witness
eventually agrees with existence of an unbounded heavy vertex.
The growing-height discard is arbitrary as long as it tends to
zero on the scale of z times a balance. -/
theorem finette_stable (p : DensityList f) (e : 0 < ε) (h : Tendsto w atTop (𝓝 0)) :
    ∀ᶠ K : ℕ in atTop, FinettePeak f w ε K ↔ ∃ a : ℕ, ε < f a ∧ ¬Bounded a := by
  by_cases b : ∃ a : ℕ, ε < f a ∧ ¬Bounded a
  · obtain ⟨a,u,d⟩ := b
    filter_upwards [finette_force p d e.le u h] with K k
    exact iff_of_true k ⟨a,u,d⟩
  have t : ∀ a, ε < f a → Bounded a := by
    intro a g
    by_contra v
    exact b ⟨a,g,v⟩
  filter_upwards [finette_empty p w e t] with K k
  exact iff_of_false k b

theorem finette_bounded (p : DensityList f) (h : Tendsto w atTop (𝓝 0)) :
    (∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧
        ∃ᶠ K : ℕ in atTop, ¬ FinettePeak f w ε K) ↔ NoDivergentOrbit := by
  constructor
  · intro l x o
    obtain ⟨a,r,q⟩ := surtout_seen p o
    apply (ancestor_bounded r).mpr
    by_contra b
    obtain ⟨ε,e,u,g⟩ := l (f a) q
    obtain ⟨K,t,d⟩ := (g.and_eventually (finette_force p b e.le u h)).exists
    exact t d
  intro b δ d
  have t : ∀ x, δ/2 < f x → Bounded x := by
    intro x _
    by_cases q : x = 0
    · subst x
      exact Cyclic.bounded ⟨1,by decide,by decide⟩
    exact b x (Nat.pos_of_ne_zero q)
  exact ⟨_,half_pos d,half_lt_self d,(finette_empty p w (half_pos d) t).frequently⟩

end CollatzConjecture.Ceiling.TwoClassBalanceTest

namespace CollatzConjecture.Ceiling.TwoClassBalanceTest
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance MovingOddLevels LocalBalanceSupport OddThresholdGain VisitThresholdIndex OddEndpointTest EscapingBalanceWindow
open RayAccounting (visit_nonneg visit_along density_ceiling)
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


lemma finette_gate (p : DensityList f) (g : z ≠ 4) :
    0 ≤ targetBalance f z ↔ feltGate f z = 0 := by
  rw [feltGate,ite_eq_right g]
  have b := felt_balance p z
  constructor
  · intro l
    rw [abs_of_nonneg l] at b
    nlinarith only [b]
  intro d
  rw [d] at b
  exact abs_eq_self.mp (by linarith only [b])

theorem finette_cycles (p : DensityList f) :
    (∀ z, z ≠ 4 → 0 ≤ targetBalance f z) ↔ NoNontrivialCycle := by
  rw [← felt_cycle_iff p,← (felt_sum p).2]
  constructor
  · intro l
    have d : feltGate f = fun _ => 0 := by
      ext z
      by_cases q : z = 4
      · rw [feltGate,ite_eq_left q]
      exact (finette_gate p q).mp (l z q)
    rw [d,tsum_zero]
  intro h z q
  apply (finette_gate p q).mpr
  exact le_antisymm (((felt_sum p).1.le_tsum z (fun i _ => felt_nn p i)).trans_eq h)
    (felt_nn p _)

/-- Test both open steps with the two residue classes of the moving
window and the signs of balances away from the home gate. -/
theorem finette_test (p : DensityList f) (h : Tendsto w atTop (𝓝 0)) :
    (∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧
        ∃ᶠ K : ℕ in atTop, ¬ FinettePeak f w ε K) ∧
      (∀ z, z ≠ 4 → 0 ≤ targetBalance f z) ↔
      NoDivergentOrbit ∧ NoNontrivialCycle := by
  rw [finette_bounded p h,finette_cycles p]

/-- Equivalently, test the other signs only through the current K. -/
theorem finette_joint (p : DensityList f) (h : Tendsto w atTop (𝓝 0)) :
    (∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧
        ∃ᶠ K : ℕ in atTop, ¬ FinettePeak f w ε K ∧
          ∀ z ≤ K, z ≠ 4 → 0 ≤ targetBalance f z) ↔
      NoDivergentOrbit ∧ NoNontrivialCycle := by
  rw [← finette_test p h]
  constructor
  · intro g
    constructor
    · intro δ d
      obtain ⟨ε,e,l,t⟩ := g δ d
      exact ⟨ε,e,l,t.mono fun _ u => u.1⟩
    intro z q
    obtain ⟨ε,_,_,t⟩ := g 1 zero_lt_one
    obtain ⟨K,b,l⟩ := (t.and_eventually (eventually_ge_atTop z)).exists
    exact b.2 z l q
  rintro ⟨b,g⟩ δ d
  obtain ⟨ε,e,l,t⟩ := b δ d
  exact ⟨ε,e,l,t.mono fun _ u => ⟨u,fun z _ q => g z q⟩⟩

end CollatzConjecture.Ceiling.TwoClassBalanceTest

namespace CollatzConjecture.Ceiling.TwoClassBalanceTest
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance MovingOddLevels LocalBalanceSupport OddThresholdGain VisitThresholdIndex OddEndpointTest EscapingBalanceWindow
open RayAccounting (visit_nonneg visit_along density_ceiling)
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


noncomputable def finetteCut (z : ℕ) := (z:ℝ) ^ (-(21/22:ℝ))

theorem finette_cut : Tendsto finetteCut atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 21/22)).comp
    tendsto_natCast_atTop_atTop

lemma finette_cut_iff (z : ℕ) (u : 0 < z) (m : ℝ) :
    finetteCut z < z*m ↔ (z:ℝ) ^ (-(43/22:ℝ)) < m := by
  have h : (0:ℝ) < z := by exact_mod_cast u
  rw [finetteCut,show -(21/22:ℝ) = 1+ -(43/22:ℝ) by norm_num,
    Real.rpow_add h,Real.rpow_one,mul_lt_mul_iff_right₀ h]

noncomputable def finetteReading (f : ℕ → ℝ) (K z : ℕ) :=
  if K < z ∧ FinetteClass z ∧ (z:ℝ)^(-(43/22:ℝ)) < targetBalance f z
  then targetBalance f z / (2*f (2*z)) else 0

/-- Maximum of the positive marked ratios, or zero. -/
noncomputable def finetteMax (f : ℕ → ℝ) (K : ℕ) :=
  (range (flanneletteTop K+1)).sup' ⟨0,mem_range.mpr (by omega)⟩ (finetteReading f K)

lemma finette_nonneg (f : ℕ → ℝ) (K : ℕ) : 0 ≤ finetteMax f K := by
  refine le_sup'_of_le _ (mem_range.mpr (by omega : 0 < flanneletteTop K+1)) ?_
  simp [finetteReading]

lemma finette_pos (p : DensityList f) (g : FinetteClass z) (a : 0 < targetBalance f z) :
    0 < 2*f (2*z) := by
  have v : ¬Cyclic z := by
    intro b
    rw [felt_cycle p b] at a
    exact a.not_ge (neg_nonpos.mpr (sq_nonneg _))
  obtain ⟨x,o,_,rfl⟩ := finette_class g
  rw [(finette_equal p o v).2,mul_assoc,mul_left_comm] at a
  exact pos_of_mul_pos_right a (visit_nonneg p _)

theorem finette_max_iff (p : DensityList f) (e : 0 ≤ ε) (K : ℕ) :
    ε < finetteMax f K ↔ FinettePeak f finetteCut ε K := by
  have j₀ : (range (flanneletteTop K+1)).Nonempty :=
    ⟨0,mem_range.mpr (by omega)⟩
  refine (Finset.lt_sup'_iff (f:=finetteReading f K) (a:=ε) j₀).trans ?_
  constructor
  · rintro ⟨z,m,g⟩
    unfold finetteReading at g
    split at g
    · next a =>
      obtain ⟨l,u,b⟩ := a
      have j : 0 < z := by omega
      have d := finette_pos p u ((by positivity : 0 < (z:ℝ)^(-(43/22:ℝ))).trans b)
      refine ⟨z,l,Nat.le_of_lt_succ (mem_range.mp m),u,
        (finette_cut_iff _ j _).mpr b,?_⟩
      rw [mul_assoc,mul_left_comm]
      exact (lt_div_iff₀ d).mp g
    exact (e.not_gt g).elim
  rintro ⟨z,l,m,u,b,d⟩
  have j : 0 < z := by omega
  have a := (finette_cut_iff _ j _).mp b
  have q := finette_pos p u ((by positivity : 0 < (z:ℝ)^(-(43/22:ℝ))).trans a)
  refine ⟨z,mem_range.mpr (by omega),?_⟩
  rw [finetteReading,ite_eq_left ⟨l,u,a⟩,lt_div_iff₀ q,mul_left_comm,← mul_assoc]
  exact d

end CollatzConjecture.Ceiling.TwoClassBalanceTest

namespace CollatzConjecture.Ceiling.TwoClassBalanceTest
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance MovingOddLevels LocalBalanceSupport OddThresholdGain VisitThresholdIndex OddEndpointTest EscapingBalanceWindow
open RayAccounting (visit_nonneg visit_along density_ceiling)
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


def finetteValues (f : ℕ → ℝ) : Set ℝ :=
  {u | u = 0 ∨ ∃ a : ℕ, u = f a ∧ ¬Bounded a}

noncomputable def finetteSup (f : ℕ → ℝ) := sSup (finetteValues f)

lemma finette_bdd (p : DensityList f) : BddAbove (finetteValues f) := by
  refine ⟨1,?_⟩
  rintro u (rfl|⟨a,rfl,_⟩)
  · exact zero_le_one
  exact density_ceiling p a

lemma finette_nn (p : DensityList f) : 0 ≤ finetteSup f :=
  le_csSup (finette_bdd p) (show (0:ℝ) ∈ finetteValues f from Or.inl rfl)

theorem finette_compare (p : DensityList f) (e : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ε < finetteMax f K ↔ ε < finetteSup f := by
  have t : ε < finetteSup f ↔ ∃ a : ℕ, ε < f a ∧ ¬Bounded a := by
    rw [finetteSup,lt_csSup_iff (finette_bdd p) ⟨0,Or.inl rfl⟩]
    constructor
    · rintro ⟨u,h,v⟩
      rcases h with rfl|⟨a,rfl,g⟩
      · exact (e.not_gt v).elim
      exact ⟨a,v,g⟩
    rintro ⟨a,h,v⟩
    exact ⟨_,Or.inr ⟨a,rfl,v⟩,h⟩
  filter_upwards [finette_stable p e finette_cut] with K h
  rw [finette_max_iff p e.le,t,h]

/-- The maximum has a genuine limit. It is the supremum of all
visit masses on unbounded trajectories with zero included. -/
theorem finette_limit (p : DensityList f) :
    Tendsto (finetteMax f) atTop (𝓝 (finetteSup f)) := by
  have a := finette_nn p
  apply tendsto_order.mpr
  constructor
  · intro l h
    by_cases v : l < 0
    · exact Eventually.of_forall fun K => v.trans_le (finette_nonneg _ _)
    obtain ⟨s,u,w⟩ := exists_between h
    filter_upwards [finette_compare p ((le_of_not_gt v).trans_lt u)] with K q
    exact u.trans (q.mpr w)
  intro l h
  obtain ⟨s,u,w⟩ := exists_between h
  filter_upwards [finette_compare p (a.trans_lt u)] with K q
  exact (le_of_not_gt fun t => u.not_gt (q.mp t)).trans_lt w

theorem finette_zero (p : DensityList f) : finetteSup f = 0 ↔ NoDivergentOrbit := by
  constructor
  · intro e x o
    obtain ⟨a,r,q⟩ := surtout_seen p o
    apply (ancestor_bounded r).mpr
    by_contra v
    have d : f a ≤ finetteSup f := le_csSup (finette_bdd p) (Or.inr ⟨a,rfl,v⟩)
    exact q.not_ge (d.trans_eq e)
  intro h
  refine (le_antisymm ?_ (finette_nn p))
  refine csSup_le (s:=finetteValues f) ⟨0,Or.inl rfl⟩ ?_
  rintro u (rfl|⟨a,rfl,d⟩)
  · exact le_rfl
  by_cases q : a = 0
  · subst a
    exact (d (Cyclic.bounded ⟨1,by decide,by decide⟩)).elim
  exact (d (h a (Nat.pos_of_ne_zero q))).elim

theorem finette_magnet (p : DensityList f) :
    Tendsto (finetteMax f) atTop (𝓝 0) ∧ (∀ z, z ≠ 4 → 0 ≤ targetBalance f z) ↔
      NoDivergentOrbit ∧ NoNontrivialCycle := by
  rw [finette_cycles p,←finette_zero p]
  exact and_congr_left' ⟨fun h => tendsto_nhds_unique (finette_limit p) h,fun e =>
    e ▸ finette_limit p⟩

end CollatzConjecture.Ceiling.TwoClassBalanceTest
