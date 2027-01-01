import Collatz.Community.Ledger.FiniteTritFloor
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
# Compactness on positive integers and a single trit table for boundedness

Write V_m(y)=h m y / y on y>0, where h is the Syracuse law of
the project's TaoNaturalDensity. The implications below use the
community integer trace, its unit floor, the uniform first-product
approximation, and the odd square law. No escape or cycle upper is assumed.

* root_vanish_iff and calm_iff. Vanishing of the integer potential
  at infinity is equivalent to a uniform tail bound for every V_m
  (m>0), and to boundedness together with a finite periodic set.
* cotton_closes, cotton_convergence, cotton_law. The same condition
  is equivalent to uniform convergence of V_m on all positive y.
  At each tolerance it suffices to find one earlier table i with
  arbitrarily late tables below V_i plus tolerance. It also suffices
  that the number of entries above tolerance stay bounded on some
  unbounded sequence. These are first-period tests.
* ramie_prefix. For A given, suppose h m y >= C on the unit residues,
  0 < e, e*(3*A+1) < C and 2^m <= e*3^m. Count positive odd y below
  3^m with h m y > e*y. A count below m proves boundedness through A.
  The strict comparison follows an odd orbit for m successive states.
  The proof works entirely on that one finite table and its projections.
* ramie_test. The existence of such a certificate for every A is
  equivalent to NoDivergentOrbit. Under boundedness the count at
  every fixed positive threshold is o(m), by OddTableSquare.square_iff.

The universal upper remains open. Finitely many periodic points
does not by itself identify them.
-/

namespace CollatzConjecture.Ceiling.TritTableCompactness
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor UniformFirstWeight MaximalOccupation ShortcutSparsity RayAccounting OddTableSquare FiniteTritFloor
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {c d : ℝ}

theorem root_preserved (p : TraceFloor c) (h : d ≤ c) (l : d ≤ rootValue x) :
    d ≤ rootValue (T x) := by
  refine le_trans ?_ (root_climb p _)
  have a := mul_le_mul_of_nonneg_left l (factor_pos x).le
  have b := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (factor_le x))
  linarith only [a,b]

theorem root_along (p : TraceFloor c) (h : d ≤ c) (l : d ≤ rootValue x) (t : ℕ) :
    d ≤ rootValue (T^[t] x) := by
  induction t with
  | zero => exact l
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact root_preserved p h ih

lemma low_strict (p : TraceFloor c) (o : Odd x) (l : rootValue x < c) :
    rootValue x < rootValue (T x) := by
  have a : factor x < 1 := by
    rw [factor,ite_eq_left o,div_lt_one (by positivity)]
    linarith
  have b := mul_lt_mul_of_pos_left l (sub_pos.mpr a)
  linarith only [b,root_climb p x]

end CollatzConjecture.Ceiling.TritTableCompactness

namespace CollatzConjecture.Ceiling.TritTableCompactness
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor UniformFirstWeight MaximalOccupation ShortcutSparsity RayAccounting OddTableSquare FiniteTritFloor
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {c d : ℝ}

lemma root_strict_kept (p : TraceFloor c) (h : d < c) (r : d < rootValue x) :
    d < rootValue (T x) :=
  (lt_min h r).trans_le (root_preserved p (min_le_left ..) (min_le_right ..))

lemma low_motion (p : TraceFloor c) (o : 0 < x) (h : rootValue x < c) (t : ℕ) :
    rootValue x < rootValue (T^[t] x) ∨ T^[t] x + t ≤ x := by
  induction t with
  | zero => exact Or.inr le_rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    by_cases v : rootValue x < rootValue (T^[t] x)
    · exact Or.inl (root_strict_kept p h v)
    have f : rootValue (T^[t] x) = rootValue x :=
      le_antisymm (not_lt.mp v) (root_along p h.le le_rfl t)
    rcases Nat.even_or_odd (T^[t] x) with ⟨k,e⟩|r
    · have a := ih.resolve_left v
      have z := shortcut_positive o t
      rw [e,← two_mul,T_even]
      omega
    exact Or.inl (f ▸ low_strict p r (f.trans_lt h))

theorem cycle_trace (p : TraceFloor c) (o : 0 < y) (a : Arrive y (T y)) :
    c ≤ rootValue y := by
  obtain ⟨i,e⟩ := a
  by_contra! h
  have t := low_motion p o h (i+1)
  rw [Function.iterate_succ_apply,e] at t
  exact (lt_irrefl _ (t.resolve_right (by omega))).elim

end CollatzConjecture.Ceiling.TritTableCompactness

namespace CollatzConjecture.Ceiling.TritTableCompactness
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor UniformFirstWeight MaximalOccupation ShortcutSparsity RayAccounting OddTableSquare FiniteTritFloor
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

def LoopsCapped := ∃ B, ∀ y, Arrive y (T y) → y ≤ B

lemma paid_tight (h : NoDivergentOrbit) (N : ℕ) :
    ∀ᶠ y in atTop, initialMean N (firstWeight y) = 0 := by
  have a : ∀ᶠ y in atTop, ∀ x ∈ Icc 1 N, ¬Arrive y x := by
    refine (eventually_all_finset _).mpr fun x b => ?_
    obtain ⟨B,c⟩ := h x (mem_Icc.mp b).1
    filter_upwards [eventually_gt_atTop B] with y l
    rintro ⟨i,rfl⟩
    obtain ⟨j,e⟩ := clock_reach shortcut_clock x i
    exact l.not_ge (e ▸ c j)
  filter_upwards [a] with y u
  rw [initialMean,sum_eq_zero,zero_div]
  exact fun _ w => dite_eq_right (u _ w)

lemma paid_vanish (h : NoDivergentOrbit) : Tendsto hitTrace atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  obtain ⟨N,u⟩ := (uniform_first_weight ε e).exists
  filter_upwards [paid_tight h N,eventually_gt_atTop 0] with y w o
  have a := u y o
  rwa [w,mul_zero,abs_sub_comm,← Real.dist_eq] at a

lemma escaping_no_gap (p : ¬Bounded x) : hitTrace x = rootValue x := by
  have t : ¬Arrive x (T x) := by
    rintro ⟨n,h⟩
    have r := clock_strict shortcut_clock p (show 0 < n+1 by omega)
    rw [Function.iterate_zero_apply,Function.iterate_succ_apply,h] at r
    exact r rfl
  rw [hitTrace,away_gap t,one_mul]

lemma escape_stays_large (h : ¬Bounded x) :
    ∃ d : ℝ, 0 < d ∧ ∃ a : ℕ, ¬Bounded a ∧
      ∀ n : ℕ, d ≤ hitTrace (T^[n] a) ∧ d ≤ rootValue (T^[n] a) := by
  obtain ⟨a,o,u,r⟩ := some_unit (escaping_pos h)
  have f := escaping_later h r
  obtain ⟨c,p⟩ := floor_exists
  have g : 0 < rootValue a := by
    have t := p.1.trans_le (p.2 _ u)
    rw [traceValue] at t
    exact pos_of_mul_pos_left t (Nat.cast_nonneg a)
  refine ⟨min c (rootValue a),lt_min p.1 g,a,f,fun n => ?_⟩
  rw [escaping_no_gap (escaping_later f (clock_reach shortcut_clock a n))]
  have z := root_along (x:=a) p (min_le_left _ _) (min_le_right _ _) n
  exact ⟨z,z⟩

lemma escape_goes_up (p : ¬Bounded a) :
    Tendsto (fun n => T^[n] a) atTop atTop := by
  rw [← Nat.cofinite_eq_atTop]
  exact (clock_injective shortcut_clock p).tendsto_cofinite

theorem paid_vanish_iff : Tendsto hitTrace atTop (𝓝 0) ↔ NoDivergentOrbit := by
  refine ⟨?_,paid_vanish⟩
  intro u x _
  by_contra v
  obtain ⟨d,l,a,f,g⟩ := escape_stays_large v
  exact l.not_ge (ge_of_tendsto' (u.comp (escape_goes_up f)) fun n => (g n).1)

theorem root_vanish_iff : Tendsto rootValue atTop (𝓝 0) ↔ NoDivergentOrbit ∧ LoopsCapped := by
  constructor
  · intro t
    obtain ⟨c,p⟩ := floor_exists
    obtain ⟨B,h⟩ := eventually_atTop.mp (t.eventually (gt_mem_nhds p.1))
    have y : LoopsCapped := ⟨B,fun z q => not_lt.mp fun v =>
      (h _ v.le).not_ge (cycle_trace p (by omega) q)⟩
    refine ⟨fun x _ => ?_,y⟩
    by_contra v
    obtain ⟨d,l,a,f,g⟩ := escape_stays_large v
    exact l.not_ge (ge_of_tendsto' (t.comp (escape_goes_up f)) fun n => (g n).2)
  rintro ⟨h,B,u⟩
  refine (paid_vanish h).congr' ?_
  filter_upwards [eventually_gt_atTop B] with x f
  rw [hitTrace,away_gap (fun v => f.not_ge (u x v)),one_mul]

end CollatzConjecture.Ceiling.TritTableCompactness

namespace CollatzConjecture.Ceiling.TritTableCompactness
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor UniformFirstWeight MaximalOccupation ShortcutSparsity RayAccounting OddTableSquare FiniteTritFloor
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

def CalmTables := ∀ ε : ℝ, 0 < ε → ∃ B, ∀ y > B, ∀ k : ℕ, h (k+1) y ≤ ε*y

lemma calm_vanish (q : CalmTables) : Tendsto rootValue atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  obtain ⟨B,h⟩ := q (ε/2) (half_pos e)
  filter_upwards [eventually_gt_atTop B] with y w
  have v := le_of_tendsto' (single_trace_limit y) (h y w)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (root_nonneg _)]
  exact (le_of_mul_le_mul_right v (show (0:ℝ) < y by exact_mod_cast (show 0 < y by omega))).trans_lt
    (half_lt_self e)

lemma vanish_calm (q : Tendsto rootValue atTop (𝓝 0)) : CalmTables := by
  intro ε e
  obtain ⟨c,p⟩ := floor_exists
  have g : 0 < c*ε/2 := half_pos (mul_pos p.1 e)
  obtain ⟨B,t⟩ := eventually_atTop.mp (q.eventually (gt_mem_nhds g))
  refine ⟨B,fun y l k => ?_⟩
  have v := every_depth p k y
  rw [traceValue] at v
  apply le_of_mul_le_mul_left _ p.1
  linarith only [v,mul_le_mul_of_nonneg_right (t y l.le).le (Nat.cast_nonneg (α:=ℝ) y)]

theorem calm_iff : CalmTables ↔ NoDivergentOrbit ∧ LoopsCapped :=
  (show CalmTables ↔ Tendsto rootValue atTop (𝓝 0) from
    ⟨calm_vanish,vanish_calm⟩).trans root_vanish_iff

end CollatzConjecture.Ceiling.TritTableCompactness

namespace CollatzConjecture.Ceiling.TritTableCompactness
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor UniformFirstWeight MaximalOccupation ShortcutSparsity RayAccounting OddTableSquare FiniteTritFloor
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

/-- Compare j+1 trits to a fixed earlier table with a one-sided error.
A check uses just the first positive period at the later date. -/
def CottonClose (ε : ℝ) (i j : ℕ) :=
  ∀ y : ℕ, 0 < y → y < 3^(j+1) → h (j+1) y ≤ h (i+1) y + ε*y

def CottonReturn :=
  ∀ ε : ℝ, 0 < ε → ∃ i, ∀ N, ∃ j ≥ N, CottonClose ε i j

def CottonUniform :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y : ℕ, 0 < y →
    |h (n+1) y - traceValue y| ≤ ε*y

lemma cotton_small (e : 0 < ε) (B : ℕ) :
    ∀ᶠ n in atTop, ∀ y ∈ Icc 1 B, |h (n+1) y - traceValue y| ≤ ε*y := by
  refine (eventually_all_finset _).mpr fun y r => ?_
  have l : 0 < y := (mem_Icc.mp r).1
  filter_upwards [Metric.tendsto_nhds.mp (single_trace_limit y) (ε*y) (by positivity)]
    with n q
  exact le_of_lt (by rwa [Real.dist_eq] at q)

lemma cotton_uniform (q : CalmTables) : CottonUniform := by
  intro ε e
  obtain ⟨B,h₀⟩ := q ε e
  filter_upwards [cotton_small e B] with n a
  intro y u
  by_cases f : y ≤ B
  · exact a y (mem_Icc.mpr ⟨u,f⟩)
  have w := h₀ y (lt_of_not_ge f)
  have t := le_of_tendsto' (single_trace_limit y) w
  exact abs_le.mpr ⟨by linarith only [t,h_nonneg (n+1) y],
    by linarith only [w n,integer_nonneg y]⟩

lemma cotton_again (q : CottonUniform) : CottonReturn := by
  intro ε e
  obtain ⟨i,u⟩ := eventually_atTop.mp (q (ε/2) (half_pos e))
  refine ⟨i,fun N => ⟨i+N,by omega,?_⟩⟩
  intro y v _
  linarith only [(abs_le.mp (u i le_rfl y v)).1,
    (abs_le.mp (u (i+N) (by omega) y v)).2]

end CollatzConjecture.Ceiling.TritTableCompactness

namespace CollatzConjecture.Ceiling.TritTableCompactness
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor UniformFirstWeight MaximalOccupation ShortcutSparsity RayAccounting OddTableSquare FiniteTritFloor
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

lemma cotton_height (n : ℕ) : n < 3^(n+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ 3 (n+1)]
    omega

/-- It is enough for the positive excursions over one old table to
be small on an unbounded set of later dates. -/
lemma cotton_anchor (i : ℕ) (g : ∀ N, ∃ j ≥ N, CottonClose ε i j)
    (y : ℕ) (o : 0 < y) : traceValue y ≤ h (i+1) y + ε*y := by
  by_contra! p
  obtain ⟨N,v⟩ := eventually_atTop.mp
    ((single_trace_limit y).eventually (lt_mem_nhds p))
  obtain ⟨j,l,a⟩ := g (N+y)
  exact (v j (by omega)).not_ge (a _ o ((show y ≤ j by omega).trans_lt (cotton_height j)))

lemma cotton_vanish (g : CottonReturn) : Tendsto rootValue atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  obtain ⟨i,u⟩ := g (ε/2) (half_pos e)
  obtain ⟨B,hB⟩ := exists_nat_gt ((3:ℝ)^(i+1)/(ε/2))
  rw [div_lt_iff₀ (half_pos e)] at hB
  filter_upwards [eventually_gt_atTop B] with y l
  have p := cotton_anchor i u y (by omega)
  rw [traceValue] at p
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (root_nonneg _)]
  have q : (B:ℝ) < y := by exact_mod_cast l
  apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg (α:=ℝ) y)
  linarith only [p,h_le (i+1) y,hB,mul_lt_mul_of_pos_right q (half_pos e)]

theorem cotton_closes : CottonReturn ↔ NoDivergentOrbit ∧ LoopsCapped :=
  ⟨fun g => root_vanish_iff.mp (cotton_vanish g),
   fun t => cotton_again (cotton_uniform (calm_iff.mpr t))⟩

theorem cotton_convergence : CottonUniform ↔ NoDivergentOrbit ∧ LoopsCapped :=
  ⟨fun g => cotton_closes.mp (cotton_again g),fun t => cotton_uniform (calm_iff.mpr t)⟩

end CollatzConjecture.Ceiling.TritTableCompactness

namespace CollatzConjecture.Ceiling.TritTableCompactness
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor UniformFirstWeight MaximalOccupation ShortcutSparsity RayAccounting OddTableSquare FiniteTritFloor
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

/-- Heavy entries in the *unmodified* trit table. -/
noncomputable def cottonSet (ε : ℝ) (n : ℕ) :=
  (Ico 1 (3^(n+1))).filter fun y : ℕ => ε*y < h (n+1) y

def CottonBound :=
  ∀ ε : ℝ, 0 < ε → ∃ B, ∀ N, ∃ n ≥ N, (cottonSet ε n).card ≤ B

lemma cotton_count (q : CalmTables) (e : 0 < ε) :
    ∃ B : ℕ, ∀ n : ℕ, (cottonSet ε n).card ≤ B := by
  obtain ⟨B,h₀⟩ := q ε e
  refine ⟨B+1,fun n => ?_⟩
  have v : cottonSet ε n ⊆ range (B+1) := by
    intro x r
    have a := (mem_filter.mp r).2
    exact mem_range.mpr (by
      by_contra! h
      exact a.not_ge (h₀ x (by omega) n))
  exact (card_le_card v).trans_eq (card_range _)

lemma cotton_many (h₀ : ∀ B : ℕ, ∃ y > B, ε*y < traceValue y) (m : ℕ) :
    ∃ S : Finset ℕ, S.card = m ∧ ∀ y ∈ S, 0 < y ∧ ε*y < traceValue y := by
  induction m with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ m ih =>
    obtain ⟨S,t,f⟩ := ih
    obtain ⟨y,u,a⟩ := h₀ (S.sup id)
    have o : y ∉ S := fun v => u.not_ge (le_sup (f:=id) v)
    refine ⟨insert y S,by rw [card_insert_of_notMem o,t],fun x v => ?_⟩
    rcases mem_insert.mp v with rfl|b
    · exact ⟨by omega,a⟩
    exact f x b

lemma cotton_heavy (h₀ : ∀ B : ℕ, ∃ y > B, ε*y < traceValue y) (m : ℕ) :
    ∀ᶠ n in atTop, m ≤ (cottonSet ε n).card := by
  obtain ⟨S,t,a⟩ := cotton_many h₀ m
  have u : ∀ᶠ n in atTop, ∀ y ∈ S, y ∈ cottonSet ε n := by
    refine (eventually_all_finset _).mpr fun y r => ?_
    obtain ⟨p,h⟩ := a _ r
    filter_upwards [eventually_ge_atTop y,
      (single_trace_limit y).eventually (lt_mem_nhds h)] with n e v
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨p,e.trans_lt (cotton_height n)⟩,v⟩
  filter_upwards [u] with n q
  exact t.symm.trans_le (card_le_card (fun y r => q y r))

end CollatzConjecture.Ceiling.TritTableCompactness

namespace CollatzConjecture.Ceiling.TritTableCompactness
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor UniformFirstWeight MaximalOccupation ShortcutSparsity RayAccounting OddTableSquare FiniteTritFloor
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

lemma cotton_count_limit (q : CottonBound) : Tendsto rootValue atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  obtain ⟨B,h₀⟩ := q (ε/2) (half_pos e)
  have f : ∃ K : ℕ, ∀ y > K, traceValue y ≤ ε/2*y := by
    by_contra! h
    obtain ⟨N,u⟩ := eventually_atTop.mp (cotton_heavy h (B+1))
    obtain ⟨n,l,a⟩ := h₀ N
    exact (Nat.not_succ_le_self B) ((u n l).trans a)
  obtain ⟨K,t⟩ := f
  filter_upwards [eventually_gt_atTop K] with y h
  have v := t y h
  rw [traceValue] at v
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (root_nonneg _)]
  exact (le_of_mul_le_mul_right v (show (0:ℝ) < y by
    exact_mod_cast (show 0 < y by omega))).trans_lt (half_lt_self e)

theorem cotton_law : CottonBound ↔ NoDivergentOrbit ∧ LoopsCapped := by
  refine ⟨fun h => root_vanish_iff.mp (cotton_count_limit h),fun t ε e => ?_⟩
  obtain ⟨B,h⟩ := cotton_count (calm_iff.mpr t) e
  exact ⟨B,fun N => ⟨N,le_rfl,h N⟩⟩

theorem cotton_diverge (b : ¬ (NoDivergentOrbit ∧ LoopsCapped)) :
    ∃ ε : ℝ, 0 < ε ∧ Tendsto (fun n => (cottonSet ε n).card) atTop atTop := by
  have g : ¬CottonBound := mt cotton_law.mp b
  unfold CottonBound at g
  push Not at g
  obtain ⟨ε,e,h⟩ := g
  refine ⟨ε,e,tendsto_atTop.mpr fun B => ?_⟩
  obtain ⟨N,q⟩ := h B
  exact eventually_atTop.mpr ⟨N,fun n t => (q n t).le⟩

end CollatzConjecture.Ceiling.TritTableCompactness

namespace CollatzConjecture.Ceiling.TritTableCompactness
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor UniformFirstWeight MaximalOccupation ShortcutSparsity RayAccounting OddTableSquare FiniteTritFloor
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

/-- The extra contribution in the odd rule is read on a unit.
The finite depth floor covers exactly the +1 in 2*T x. -/
lemma flax_even (x n : ℕ) (g : ε*(2*x:ℕ) < h (n+1) (2*x)) :
    ε*x < h (n+1) x := by
  push_cast at g
  rw [trit_step n x]
  split
  · linarith only [g,h_nonneg n (inputAt x)]
  linarith only [g]

lemma flax_odd (o : Odd x) (g : ε*x < h n x)
    (b : ε ≤ h (n+1) (2*T x)) : ε*T x < h (n+1) (T x) := by
  have v := T_odd o
  have p : T x%3=2 := by omega
  have f : inputAt (T x)=x := by
    have := (input_relation p).1
    omega
  have e : (2:ℝ)*(T x:ℝ)=3*x+1 := by exact_mod_cast v
  rw [trit_step n (T x),ite_eq_left p,f]
  linarith only [g,b,congrArg (fun z : ℝ => ε*z) e]

lemma flax_transfer (p : TraceFloor C) (b : ε ≤ C) (l : 0 < n)
    (u : ∀ j ≥ n, ε*x < h j x) :
    ∀ j ≥ n+1, ε*T x < h j (T x) := by
  intro j hj
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
  rcases Nat.even_or_odd x with ⟨k,e⟩|o
  · rw [e,← two_mul,T_even]
    refine flax_even k i ?_
    simpa only [e,← two_mul] using u (i+1) (by omega)
  have f : ¬3 ∣ 2*T x := by have := T_odd o;omega
  exact flax_odd o (u i (by omega)) (b.trans ((quince_floor p.1).mp p.2 _ _ (by omega) f))

end CollatzConjecture.Ceiling.TritTableCompactness

namespace CollatzConjecture.Ceiling.TritTableCompactness
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor UniformFirstWeight MaximalOccupation ShortcutSparsity RayAccounting OddTableSquare FiniteTritFloor
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

lemma flax_depth (p : TraceFloor C) (b : ε ≤ C) (l : 0 < n)
    (u : ∀ j ≥ n, ε*x < h j x) (t : ℕ) :
    ∀ j ≥ n+t, ε*T^[t] x < h j (T^[t] x) := by
  induction t with
  | zero => exact u
  | succ t ih =>
    rw [Function.iterate_succ_apply',← Nat.add_assoc]
    exact flax_transfer p b (by omega) ih

lemma flax_path (p : TraceFloor C) (v : ¬3 ∣ x)
    (e : ε*x < C) (l : t ≤ n) : ε*T^[t] x < h (n+1) (T^[t] x) := by
  have b : ε ≤ C := by
    have d : 1 ≤ (x:ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
    by_contra! h
    linarith only [e,h,le_mul_of_one_le_right (p.1.trans h).le d]
  exact flax_depth p b (n:=1) (by decide) (x:=x)
    (fun j u => e.trans_le ((quince_floor p.1).mp p.2 j _ u v)) t (n+1) (by omega)

lemma flax_period (e : 0 < ε) :
    ∀ᶠ n in atTop, ∀ y : ℕ, ε*y < h (n+1) y → y < 3^(n+1) := by
  have u := tendsto_pow_atTop_atTop_of_one_lt (show 1 < (3:ℝ)/2 by norm_num)
  filter_upwards [((u.comp (tendsto_add_atTop_nat 1)).eventually
    (eventually_gt_atTop (1/ε)))] with n a
  intro y v
  change 1/ε < ((3:ℝ)/2)^(n+1) at a
  rw [div_pow,div_lt_div_iff₀ e (by positivity),one_mul] at a
  have b := v.trans_le (SquareRootClock.trit_peak (n+1) y)
  have f : (y:ℝ) < 3^(n+1) :=
    lt_of_mul_lt_mul_left (by linarith only [b,a]) e.le
  exact_mod_cast f

end CollatzConjecture.Ceiling.TritTableCompactness

namespace CollatzConjecture.Ceiling.TritTableCompactness
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor UniformFirstWeight MaximalOccupation ShortcutSparsity RayAccounting OddTableSquare FiniteTritFloor
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

/-- Any injective shortcut path from a positive unit is visible
in the single table at depth n+1 through date n. -/
theorem flax_detect (p : TraceFloor C) (v : ¬3 ∣ x)
    (e : 0 < ε) (b : ε*x < C) :
    ∀ᶠ n in atTop, (range (n+1)).image (fun i => T^[i] x) ⊆ cottonSet ε n := by
  filter_upwards [flax_period e] with n a
  intro z q
  obtain ⟨i,u,rfl⟩ := mem_image.mp q
  have g := flax_path p v b (Nat.le_of_lt_succ (mem_range.mp u))
  exact mem_filter.mpr ⟨mem_Ico.mpr
    ⟨shortcut_positive (show 0 < x by omega) _,a _ g⟩,g⟩

theorem flax_escape (g : ¬NoDivergentOrbit) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, n+1 ≤ (cottonSet ε n).card := by
  unfold NoDivergentOrbit at g
  push Not at g
  obtain ⟨x,l,b⟩ := g
  obtain ⟨a,u,v,q⟩ := some_unit l
  obtain ⟨c,p⟩ := floor_exists
  have o : 0 < (a:ℝ) := by positivity
  have w : ¬Bounded x := by
    rintro ⟨B,h⟩
    obtain ⟨m,z⟩ := b B
    exact z.not_ge (h m)
  have f := clock_injective shortcut_clock (escaping_later w q)
  have e : 0 < c/2/a := div_pos (half_pos p.1) o
  have t : c/2/a * a < c := by rw [div_mul_cancel₀ _ o.ne'];exact half_lt_self p.1
  refine ⟨_,e,?_⟩
  filter_upwards [flax_detect p v e t] with n r
  have z := card_le_card r
  rwa [card_image_of_injective _ f,card_range] at z

end CollatzConjecture.Ceiling.TritTableCompactness

namespace CollatzConjecture.Ceiling.TritTableCompactness
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor UniformFirstWeight MaximalOccupation ShortcutSparsity RayAccounting OddTableSquare FiniteTritFloor
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

/-- Only one finite level is used to set the threshold. -/
def RamieFloor (m : ℕ) (C : ℝ) :=
  ∀ y ∈ range (3^m), ¬3 ∣ y → C ≤ h m y

lemma ramie_floor (b : RamieFloor m C)
    (l : 0 < k) (t : k ≤ m) (v : ¬3 ∣ x) : C ≤ h k x := by
  have a : ∑ y ∈ quinceFiber k m x, C ≤ ∑ y ∈ quinceFiber k m x, h m y := by
    refine sum_le_sum fun y p => ?_
    obtain ⟨i,r⟩ := mem_filter.mp p
    have q : 3 ∣ 3^k := dvd_pow_self 3 l.ne'
    exact b _ i (fun e => v ((Nat.ModEq.dvd_iff r q).mp e))
  rw [sum_const,nsmul_eq_mul,quince_card t,quince_lift t] at a
  exact le_of_mul_le_mul_left a (by positivity)

lemma ramie_stem (l : 0 < k) (u : ε*x < h k x) :
    ε*oddStem x < h k (oddStem x) := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rw [oddStem]
    split
    · rename_i f
      refine ih (x/2) (by omega) ?_
      obtain ⟨z,e⟩ := f.2
      rw [← two_mul] at e
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
      rw [e] at u
      rw [show x/2=z by omega]
      exact flax_even z j u
    exact u

noncomputable def ramieSet (ε : ℝ) (m : ℕ) : Finset ℕ :=
  (range (3^m)).filter fun y : ℕ => Odd y ∧ ε*y < h m y

end CollatzConjecture.Ceiling.TritTableCompactness

namespace CollatzConjecture.Ceiling.TritTableCompactness
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor UniformFirstWeight MaximalOccupation ShortcutSparsity RayAccounting OddTableSquare FiniteTritFloor
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

lemma ramie_along (b : RamieFloor m C)
    (v : ¬3 ∣ x) (g : ε*x < C) (a : ε ≤ C) (i : ℕ) :
    ∀ k : ℕ, i < k → k ≤ m → ε*oddPath x i < h k (oddPath x i) := by
  induction i with
  | zero =>
    intro k l t
    exact ramie_stem l (g.trans_le (ramie_floor b l t v))
  | succ i ih =>
    intro k l t
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
    rw [show oddPath x (i+1)=oddAdvance (oddPath x i) from Function.iterate_succ_apply' ..,
      oddAdvance]
    have o := visits_odd (show 0 < x by omega) i
    have d : ¬3 ∣ 2*T (oddPath x i) := by have := T_odd o;omega
    exact ramie_stem (by omega) (flax_odd o (ih j (by omega) (by omega))
      (a.trans (ramie_floor b (by omega) t d)))

theorem ramie_map (b : RamieFloor m C)
    (v : ¬3 ∣ x) (e : 0 < ε) (g : ε*x < C)
    (w : (2:ℝ)^m ≤ ε*3^m) :
    (range m).image (oddPath x) ⊆ ramieSet ε m := by
  have a : ε ≤ C := (le_mul_of_one_le_right e.le
    (show (1:ℝ) ≤ x by exact_mod_cast (show 1 ≤ x by omega))).trans g.le
  intro y f
  obtain ⟨i,u,rfl⟩ := mem_image.mp f
  have z := ramie_along b v g a i m (mem_range.mp u) le_rfl
  have q : (oddPath x i:ℝ) < 3^m :=
    lt_of_mul_lt_mul_left ((z.trans_le (SquareRootClock.trit_peak ..)).trans_le w) e.le
  exact mem_filter.mpr ⟨mem_range.mpr (by exact_mod_cast q),
    visits_odd (show 0 < x by omega) i,z⟩

end CollatzConjecture.Ceiling.TritTableCompactness

namespace CollatzConjecture.Ceiling.TritTableCompactness
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor UniformFirstWeight MaximalOccupation ShortcutSparsity RayAccounting OddTableSquare FiniteTritFloor
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

lemma ramie_unit (o : 0 < x) :
    ∃ a : ℕ, ¬3 ∣ a ∧ reachesTarget a x ∧ a ≤ 3*x+1 := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rcases Nat.even_or_odd x with ⟨y,e⟩|r
    · have h : collatzStep x=y := by
        rw [collatzStep,ite_eq_left (show Even x from ⟨y,e⟩)]
        omega
      obtain ⟨a,v,f,t⟩ := ih y (by omega) (by omega)
      exact ⟨a,v,follows (show reachesTarget y x from ⟨1,h⟩) f,by omega⟩
    refine ⟨3*x+1,by omega,⟨1,?_⟩,le_rfl⟩
    rw [Function.iterate_one,collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr r)]

/-- All tests use a single finite table. The height gate prevents
aliases outside the first period. -/
def RamieCheck (A m : ℕ) (ε C : ℝ) :=
  0 < ε ∧ ε*(3*A+1:ℕ) < C ∧ (2:ℝ)^m ≤ ε*3^m ∧
  RamieFloor m C ∧ (ramieSet ε m).card < m

theorem ramie_prefix {A : ℕ} (u : RamieCheck A m ε C)
    (o : 0 < x) (t : x ≤ A) : Bounded x := by
  by_contra f
  obtain ⟨a,v,g,y⟩ := ramie_unit o
  obtain ⟨l,r,w,b,k⟩ := u
  have z : (a:ℝ) ≤ ((3*A+1:ℕ):ℝ) := by
    exact_mod_cast (show a ≤ 3*A+1 by omega)
  have e := (mul_le_mul_of_nonneg_left z l.le).trans_lt r
  have h := card_le_card (ramie_map b v l e w)
  rw [card_image_of_injective _ (odd_successive (escaping_later f g)),card_range] at h
  exact k.not_ge h

end CollatzConjecture.Ceiling.TritTableCompactness

namespace CollatzConjecture.Ceiling.TritTableCompactness
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor UniformFirstWeight MaximalOccupation ShortcutSparsity RayAccounting OddTableSquare FiniteTritFloor
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

lemma ramie_price (m : ℕ) (e : 0 < ε) :
    (ramieSet ε m).card * (min 1 ε)^2 ≤ (m:ℝ)*tritSquare m ∨ m=0 := by
  by_cases l : m=0
  · exact Or.inr l
  left
  rw [tritSquare,← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast l),one_mul,
    ← nsmul_eq_mul,← sum_const]
  refine le_trans (b:=∑ y ∈ ramieSet ε m, if Odd y then (min 1 (RayAccounting.hRow m y))^2 else 0)
    (sum_le_sum fun y p => ?_)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y _ _ => ?_)
  · obtain ⟨o,b⟩ := (mem_filter.mp p).2
    have q : ε < RayAccounting.hRow m y := (lt_div_iff₀
      (show (0:ℝ) < y by exact_mod_cast o.pos)).mpr b
    rw [ite_eq_left o]
    exact pow_le_pow_left₀ (le_min zero_le_one e.le) (min_le_min_left 1 q.le) _
  split
  · exact sq_nonneg _
  exact le_rfl

theorem ramie_few (g : NoDivergentOrbit) (e : 0 < ε) :
    Tendsto (fun m => ((ramieSet ε m).card:ℝ)/(m:ℝ)) atTop (𝓝 0) := by
  have b : 0 < (min 1 ε)^2 := by positivity
  have t := (square_iff.mpr g).div_const ((min 1 ε)^2)
  rw [zero_div] at t
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ t
  filter_upwards [eventually_gt_atTop 0] with m l
  rw [div_le_div_iff₀ (by positivity) b,mul_comm (tritSquare m)]
  exact (ramie_price m e).resolve_right l.ne'

lemma ramie_large (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (2:ℝ)^n ≤ ε*3^n := by
  have u := tendsto_pow_atTop_atTop_of_one_lt (show 1 < (3:ℝ)/2 by norm_num)
  filter_upwards [u.eventually (eventually_gt_atTop (1/ε))] with n a
  change 1/ε < ((3:ℝ)/2)^n at a
  rw [div_pow,div_lt_div_iff₀ e (by positivity),one_mul] at a
  linarith only [a]

end CollatzConjecture.Ceiling.TritTableCompactness

namespace CollatzConjecture.Ceiling.TritTableCompactness
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor UniformFirstWeight MaximalOccupation ShortcutSparsity RayAccounting OddTableSquare FiniteTritFloor
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

theorem ramie_often (g : NoDivergentOrbit) (A : ℕ) :
    ∃ ε C : ℝ, ∀ᶠ m : ℕ in atTop, RamieCheck A m ε C := by
  obtain ⟨c,p⟩ := floor_exists
  have b : (0:ℝ) < ((3*A+1:ℕ):ℝ) := by positivity
  have e : 0 < c/2/((3*A+1:ℕ):ℝ) := div_pos (half_pos p.1) b
  refine ⟨c/2/((3*A+1:ℕ):ℝ),c,?_⟩
  filter_upwards [eventually_gt_atTop 0,ramie_large e,
    (ramie_few g e).eventually (gt_mem_nhds zero_lt_one)] with m l w v
  refine ⟨e,?_,w,fun y _ t => (quince_floor p.1).mp p.2 m y l t,?_⟩
  · rw [div_mul_cancel₀ _ b.ne']
    exact half_lt_self p.1
  have h := (div_lt_one (show (0:ℝ) < m by positivity)).mp v
  exact_mod_cast h

/-- Boundedness is equivalent to the existence of just one
successful finite test at each requested cutoff. -/
theorem ramie_test :
    (∀ A : ℕ, ∃ m : ℕ, ∃ ε C : ℝ, RamieCheck A m ε C) ↔ NoDivergentOrbit := by
  constructor
  · intro f x o
    obtain ⟨_,_,_,q⟩ := f x
    exact ramie_prefix q o le_rfl
  intro g A
  obtain ⟨ε,c,t⟩ := ramie_often g A
  obtain ⟨m,v⟩ := t.exists
  exact ⟨m,ε,c,v⟩

theorem ramie_line (p : ¬NoDivergentOrbit) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ m : ℕ in atTop, m ≤ (ramieSet ε m).card := by
  obtain ⟨A,t⟩ := not_forall.mp (mt ramie_test.mp p)
  obtain ⟨c,q⟩ := floor_exists
  have b : (0:ℝ) < ((3*A+1:ℕ):ℝ) := by positivity
  have e : 0 < c/2/((3*A+1:ℕ):ℝ) := div_pos (half_pos q.1) b
  refine ⟨_,e,?_⟩
  filter_upwards [eventually_gt_atTop 0,ramie_large e] with m l w
  refine le_of_not_gt fun r => t ⟨m,_,c,e,?_,w,
    fun y _ u => (quince_floor q.1).mp q.2 m y l u,r⟩
  rw [div_mul_cancel₀ _ b.ne']
  exact half_lt_self q.1

end CollatzConjecture.Ceiling.TritTableCompactness
