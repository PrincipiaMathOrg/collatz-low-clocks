import Collatz.Community.Ledger.CallerMinimumCharge
import Collatz.Community.Ledger.UniformTraceFloor
import Collatz.Community.Ledger.ShortcutSparsity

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
# Linear payment for simultaneous old minima by even inflow

For any opening L, closure j >= L and cut 2^L <= N <= 2^j,
select any sublist S of the eligible old minima. Each a in S
charges 4/(a+1). Up to one absolute constant, the total charge
is at most the sum of u(x) on N <= x < 2N with T x < N and
r_j(T x) in S (pomelo_part). All such x are even.

Write a = 4n-1. The target z = 9n-1 has two distinct parents,
both units mod 3. At most one is reachable from z. Use the other,
p, of weight at least c/(18n). If p is inside the cut, test the
harmonic identity against the vertices of label a inside the cut
that are not reachable from z. The parent edge exits this set
and no edge from below N enters it. If p is outside the cut, its
own edge pays. This includes classes containing a cycle.

The bound uses the component charges and the positive-integer
trace. It gives a lower bound for gross inflow. Proving that
the noncentral inflow can be made sufficiently small is open.
-/

namespace CollatzConjecture.Ceiling.MinimumTraceInflow
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor ShortcutSparsity CallerMinimumCharge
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


/-- Only sources outside the test interval entering a selected label count.
The ceiling of this interval need not equal the closing scale. -/
def PomeloIn (N j x a : ℕ) :=
  N ≤ x ∧ T x < N ∧ cardamomRoot j (T x) = a

noncomputable def pomeloIn (N j a : ℕ) :=
  ∑ x ∈ range (2*N), flag (PomeloIn N j x a) * rootValue x

lemma pomelo_same (v : x < 2^j) (l : 0 < j) :
    cardamomRoot j x = cardamomRoot j (T x) :=
  cardamom_eq (cardamom_segment v (i:=1) l)

lemma pomelo_read {B : ℕ → ℝ} (h : ∀ x ≥ N, B x = 0)
    (v : ∀ x, 0 ≤ B x) :
    0 ≤ ∑ x ∈ range (2*N), (B (T x)-B x)*rootValue x := by
  rw [read_root h]
  exact sum_nonneg fun x _ => mul_nonneg (v _) (cost_nonneg x)

def PomeloCone (N j a z x : ℕ) :=
  x < N ∧ cardamomRoot j x = a ∧ ¬Arrive x z

lemma pomelo_back (v : N ≤ 2^j) (l : 0 < j) (b : x < N)
    (p : PomeloCone N j a z (T x)) : PomeloCone N j a z x := by
  refine ⟨b,(pomelo_same (b.trans_le v) l).trans p.2.1,?_⟩
  rintro ⟨i,rfl⟩
  exact p.2.2 ⟨i+1,Function.iterate_succ_apply' ..⟩

end CollatzConjecture.Ceiling.MinimumTraceInflow

namespace CollatzConjecture.Ceiling.MinimumTraceInflow
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor ShortcutSparsity CallerMinimumCharge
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


lemma pomelo_point (v : N ≤ 2^j) (l : 0 < j) (h : T p < N)
    (u : cardamomRoot j (T p) = a) (e : ¬ShortcutSparsity.Returns p) (x : ℕ) :
    flag (x = p) + (flag (PomeloCone N j a (T p) (T x)) -
      flag (PomeloCone N j a (T p) x)) ≤ flag (PomeloIn N j x a) := by
  by_cases b : x = p
  · subst x
    have d : ¬PomeloCone N j a (T p) (T p) := fun q => q.2.2 (arrive_zero _)
    rw [flag_yes rfl,flag_no d]
    by_cases i : p < N
    · rw [flag_yes (show PomeloCone N j a (T p) p from ⟨i,u ▸ (pomelo_same
        (i.trans_le v) l),e⟩)]
      simpa using (flag_bounds (PomeloIn N j p a)).1
    rw [flag_yes (show PomeloIn N j p a from ⟨le_of_not_gt i,h,u⟩)]
    linarith only [(flag_bounds (PomeloCone N j a (T p) p)).1]
  rw [flag_no b,zero_add]
  by_cases d : PomeloCone N j a (T p) (T x)
  · rw [flag_yes d]
    by_cases i : x < N
    · rw [flag_yes (pomelo_back v l i d),sub_self]
      exact (flag_bounds _).1
    rw [flag_yes (show PomeloIn N j x a from ⟨le_of_not_gt i,d.1,d.2.1⟩)]
    exact sub_le_self _ (flag_bounds _).1
  rw [flag_no d]
  exact (sub_le_self _ (flag_bounds _).1).trans (flag_bounds _).1

lemma pomelo_charge (v : N ≤ 2^j) (l : 0 < j) (b : p < 2*N) (h : T p < N)
    (u : cardamomRoot j (T p) = a) (e : ¬ShortcutSparsity.Returns p) :
    rootValue p ≤ pomeloIn N j a := by
  let B := fun x => flag (PomeloCone N j a (T p) x)
  have f : ∀ x ≥ N, B x = 0 := fun _ g => flag_no (fun d => d.1.not_ge g)
  have t := pomelo_read f (fun _ => (flag_bounds _).1)
  have q : ∑ x ∈ range (2*N), flag (x=p) * rootValue x = rootValue p := by
    rw [sum_eq_single_of_mem p (mem_range.mpr b) (fun x _ m => by rw [flag_no m,zero_mul]),
      flag_yes rfl,one_mul]
  refine le_trans (le_add_of_nonneg_right t) ?_
  rw [← q,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (pomelo_point v l h u e x) (root_nonneg _)

end CollatzConjecture.Ceiling.MinimumTraceInflow

namespace CollatzConjecture.Ceiling.MinimumTraceInflow
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor ShortcutSparsity CallerMinimumCharge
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


lemma pomelo_twin (v : N ≤ 2^j) (l : 0 < j) (b : 0 < n)
    (h : 9*n ≤ N) (u : cardamomRoot j (9*n-1) = a) :
    ∃ p, ¬3 ∣ p ∧ p < 18*n ∧ rootValue p ≤ pomeloIn N j a := by
  have g : T (6*n-1) = 9*n-1 := by
    have := T_odd (show Odd (6*n-1) by rw [Nat.odd_iff];omega)
    omega
  have e : T (2*(9*n-1)) = 9*n-1 := T_even _
  by_cases w : ShortcutSparsity.Returns (6*n-1)
  · have f : ¬ShortcutSparsity.Returns (2*(9*n-1)) := by
      intro r
      have := returns_inj w r (g.trans e.symm)
      omega
    exact ⟨_,by omega,by omega,pomelo_charge v l (by omega) (by omega)
      (by rw [e];exact u) f⟩
  exact ⟨_,by omega,by omega,pomelo_charge v l (by omega) (by omega)
    (by rw [g];exact u) w⟩

lemma pomelo_one (s : L ≤ j) (h : 2^L ≤ N) (v : N ≤ 2^j)
    (c : ∀ y : ℕ, ¬3 ∣ y → C ≤ traceValue y)
    (m : a ∈ cardamomClasses L j) :
    C/18 * cardamomFee a ≤ pomeloIn N j a := by
  obtain ⟨l,w,f⟩ := (cardamom_spec s).mp m
  let n := (a+1)/4
  have q : 4*n = a+1 := (cardamom_first s l w f).2
  have b : 0 < n := by omega
  have r : 9*n ≤ 2^L := by omega
  have g := cardamom_nine s b r
  rw [q,Nat.add_sub_cancel,w] at g
  have t : 0 < j := by
    by_contra! e
    rw [show j=0 by omega,pow_zero] at v
    omega
  obtain ⟨p,o,k,z⟩ := pomelo_twin v t b (r.trans h) g.symm
  have i : (p:ℝ) ≤ 18*n := by exact_mod_cast k.le
  have e : 4*(n:ℝ) = (a:ℝ)+1 := by exact_mod_cast q
  have d := (c p o).trans (mul_le_mul_of_nonneg_left i (root_nonneg _))
  refine le_trans ?_ z
  rw [cardamomFee,← e]
  have bn : (0:ℝ) < n := by exact_mod_cast b
  field_simp
  linarith only [d]

end CollatzConjecture.Ceiling.MinimumTraceInflow

namespace CollatzConjecture.Ceiling.MinimumTraceInflow
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor ShortcutSparsity CallerMinimumCharge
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


/-- The arithmetic inflow, permitting any part of the list. -/
noncomputable def pomeloCut (N j : ℕ) (S : Finset ℕ) :=
  ∑ x ∈ range (2*N), flag (N ≤ x ∧ T x < N ∧ cardamomRoot j (T x) ∈ S) * rootValue x

theorem pomelo_collect (N j : ℕ) (S : Finset ℕ) :
    ∑ a ∈ S, pomeloIn N j a = pomeloCut N j S := by
  unfold pomeloIn pomeloCut
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases b : N ≤ x ∧ T x < N ∧ cardamomRoot j (T x) ∈ S
  · rw [sum_eq_single_of_mem _ b.2.2,flag_yes b,
      flag_yes (show PomeloIn N j x (cardamomRoot j (T x)) from ⟨b.1,b.2.1,rfl⟩)]
    intro a _ h
    rw [flag_no (show ¬ PomeloIn N j x a from fun g => h g.2.2.symm),zero_mul]
  rw [flag_no b,zero_mul]
  apply sum_eq_zero
  intro a ha
  have t : ¬ PomeloIn N j x a := fun g => b ⟨g.1,g.2.1,g.2.2.symm ▸ ha⟩
  rw [flag_no t,zero_mul]

theorem pomelo_part :
    ∃ c : ℝ, 0 < c ∧ ∀ {N j L : ℕ} {S : Finset ℕ},
      L ≤ j → 2^L ≤ N → N ≤ 2^j → S ⊆ cardamomClasses L j →
      c * (∑ a ∈ S, cardamomFee a) ≤ pomeloCut N j S := by
  obtain ⟨c,p,q⟩ := unit_trace_floor
  refine ⟨c/18,by positivity,?_⟩
  intro N j L S s h v m
  rw [← pomelo_collect,mul_sum]
  exact sum_le_sum fun _ b => pomelo_one s h v q (m b)

theorem pomelo_cut :
    ∃ c : ℝ, 0 < c ∧ ∀ {N j L : ℕ},
      L ≤ j → 2^L ≤ N → N ≤ 2^j →
      c * cardamomC L j ≤ pomeloCut N j (cardamomClasses L j) := by
  obtain ⟨c,p,q⟩ := pomelo_part
  refine ⟨c,p,?_⟩
  intro N j L s h v
  rw [cardamom_sum s]
  exact q s h v (Subset.refl _)

end CollatzConjecture.Ceiling.MinimumTraceInflow
