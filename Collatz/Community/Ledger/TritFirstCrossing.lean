import Collatz.Community.Ledger.TritTableCompactness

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
# First crossings of an integer threshold

At each positive trit depth k, extend the Syracuse law h periodically.
Record an odd positive row y only the first time h k y exceeds y/q.
At date m this is a finite test on y < q*2^m. Earlier tables can
be obtained by projection of the mth table.

* hemp_test. If m >= 2, the mth unit floor is at least 1/q and
  no new row is recorded, then every positive x < q is bounded.
  A first odd step always gives height at least 1/x at depth one.
  The set previously recorded is closed under the odd successor.
* hemp_sparse. Under NoDivergentOrbit, for every fixed positive
  threshold the dates making a new discovery have density zero.
* hemp_law. Unboundedly large q admitting one successful test each
  is equivalent to NoDivergentOrbit. Under escape, every date with
  adequate floor makes a new discovery at small thresholds.

This uses the community trit recursion, conditional floor, and
OddTableSquare. It does not exclude other cycles and supplies no
universal upper on the number of dates with discoveries.
-/

namespace CollatzConjecture.Ceiling.TritFirstCrossing
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor MaximalOccupation RayAccounting OddTableSquare FiniteTritFloor TritTableCompactness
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

/-- A row has been strictly above its threshold at some positive depth
up to m. The law h is extended periodically before comparing to y. -/
def HempSeen (ε : ℝ) (m y : ℕ) :=
  Odd y ∧ ∃ k : ℕ, 0 < k ∧ k ≤ m ∧ ε*y < h k y

lemma hemp_more (p : HempSeen ε m y) (d : m ≤ n) : HempSeen ε n y := by
  obtain ⟨o,k,l,t,a⟩ := p
  exact ⟨o,k,l,t.trans d,a⟩

lemma hemp_height (p : HempSeen ε m y) :
    ε*y < (2:ℝ)^m := by
  obtain ⟨_,k,_,t,a⟩ := p
  exact a.trans_le ((SquareRootClock.trit_peak ..).trans (pow_le_pow_right₀ (by norm_num) t))

/-- Starting at depth one, the first odd successor of a positive odd
start exceeds 1/x in the weak sense. It always has a unit address. -/
lemma hemp_first (o : Odd x) (t : ε*x < 1) (e : 0 < ε) :
    HempSeen ε 1 (oddAdvance x) := by
  have v := T_odd o
  have u : ε ≤ 1 := (le_mul_of_one_le_right e.le
    (show (1:ℝ) ≤ x by exact_mod_cast o.pos)).trans t.le
  refine ⟨visits_odd_stem (t_pos o.pos),1,by decide,le_rfl,ramie_stem (by decide) ?_⟩
  rw [lychee_pair (show T x%3=2 by omega)]
  have w : (2:ℝ)*(T x:ℝ)=3*x+1 := by exact_mod_cast v
  linarith only [t,u,congrArg (fun z : ℝ => ε*z) w]

lemma hemp_advance (f : RamieFloor m C) (a : ε ≤ C)
    (p : HempSeen ε n y) (r : n < m) :
    HempSeen ε (n+1) (oddAdvance y) := by
  obtain ⟨o,k,l,t,b⟩ := p
  have d : ¬3 ∣ 2*T y := by have := T_odd o;omega
  exact ⟨visits_odd_stem (t_pos o.pos),k+1,by omega,by omega,
    ramie_stem (by omega) (flax_odd o b
      (a.trans (ramie_floor f (by omega) (by omega) d)))⟩

end CollatzConjecture.Ceiling.TritFirstCrossing

namespace CollatzConjecture.Ceiling.TritFirstCrossing
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor MaximalOccupation RayAccounting OddTableSquare FiniteTritFloor TritTableCompactness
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

/-- Only new crossings at date m are recorded. -/
noncomputable def hempNew (ε : ℝ) (m R : ℕ) : Finset ℕ :=
  (range R).filter fun y : ℕ => Odd y ∧ ε*y < h m y ∧ ¬ HempSeen ε (m-1) y

def HempCheck (m R : ℕ) (ε : ℝ) :=
  2 ≤ m ∧ 0 < ε ∧ RamieFloor m ε ∧ (2:ℝ)^m ≤ ε*R ∧ hempNew ε m R = ∅

lemma hemp_back (g : HempCheck m R ε) (p : HempSeen ε m y) :
    HempSeen ε (m-1) y := by
  obtain ⟨l,e,_,t,b⟩ := g
  have a : (y:ℝ) < R := lt_of_mul_lt_mul_left ((hemp_height p).trans_le t) e.le
  by_contra v
  obtain ⟨o,k,u,w,r⟩ := p
  have d : k=m := by
    by_contra h
    exact v ⟨o,k,u,by omega,r⟩
  have i : y ∈ hempNew ε m R := mem_filter.mpr
    ⟨mem_range.mpr (by exact_mod_cast a),o,d ▸ r,v⟩
  rw [b] at i
  exact notMem_empty y i

lemma hemp_closed (g : HempCheck m R ε) (p : HempSeen ε m y) :
    HempSeen ε m (oddAdvance y) := by
  have t := g.1
  have a := hemp_advance g.2.2.1 le_rfl (hemp_back g p) (by omega)
  exact hemp_more a (by omega)

theorem hemp_stops (g : HempCheck m R ε) (p : HempSeen ε m y) :
    Bounded y := by
  by_contra v
  obtain ⟨i,u⟩ := ((odd_high v).eventually (eventually_ge_atTop R)).exists
  have a (k : ℕ) : HempSeen ε m (oddPath y k) := by
    induction k with
    | zero => simpa only [oddPath,Function.iterate_zero_apply,stem_odd p.1] using p
    | succ k ih =>
      rw [show oddPath y (k+1)=oddAdvance (oddPath y k) from Function.iterate_succ_apply' ..]
      exact hemp_closed g ih
  have t : (oddPath y i:ℝ) < R := lt_of_mul_lt_mul_left
    ((hemp_height (a i)).trans_le g.2.2.2.1) g.2.1.le
  exact (not_lt.mpr u) (by exact_mod_cast t)

end CollatzConjecture.Ceiling.TritFirstCrossing

namespace CollatzConjecture.Ceiling.TritFirstCrossing
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor MaximalOccupation RayAccounting OddTableSquare FiniteTritFloor TritTableCompactness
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

/-- The threshold need only be below 1/x and the finite floor.
A first odd step gives the stronger starting estimate even at multiples of 3. -/
theorem hemp_prefix (g : HempCheck m R ε) (o : 0 < x)
    (a : ε*x < 1) : Bounded x := by
  have v : ε*oddStem x < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (show (oddStem x:ℝ) ≤ x by exact_mod_cast stem_drop x) g.2.1.le) a
  have b := hemp_first (visits_odd_stem o) v g.2.1
  have t := g.1
  have u : Bounded (oddPath x 1) :=
    hemp_stops g (hemp_more b (by omega))
  by_contra f
  exact escaping_later f (odd_reached x 1) u

/-- The set of dates through m that make at least one new discovery. -/
def HempLive (ε : ℝ) (k : ℕ) :=
  ∃ y : ℕ, Odd y ∧ ε*y < h k y ∧ ¬ HempSeen ε (k-1) y

noncomputable def hempDates (ε : ℝ) (m : ℕ) :=
  (Icc 1 m).filter (HempLive ε)

lemma hemp_late (a : k ∈ hempDates ε m) :
    ∃ y : ℕ, Odd y ∧ ε*y < h k y ∧ ¬ HempSeen ε (k-1) y :=
  (mem_filter.mp a).2

lemma hemp_unique {l : ℕ} (a : k ∈ hempDates ε m) (b : l ∈ hempDates ε m)
    (u : Odd y ∧ ε*y < h k y ∧ ¬ HempSeen ε (k-1) y)
    (v : Odd y ∧ ε*y < h l y ∧ ¬ HempSeen ε (l-1) y) : k=l := by
  have x := mem_Icc.mp (mem_filter.mp a).1
  have z := mem_Icc.mp (mem_filter.mp b).1
  rcases lt_trichotomy k l with q|q|q
  · exact (v.2.2 ⟨u.1,k,x.1,by omega,u.2.1⟩).elim
  · exact q
  exact (u.2.2 ⟨v.1,l,z.1,by omega,v.2.1⟩).elim

end CollatzConjecture.Ceiling.TritFirstCrossing

namespace CollatzConjecture.Ceiling.TritFirstCrossing
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor MaximalOccupation RayAccounting OddTableSquare FiniteTritFloor TritTableCompactness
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

/-- Simultaneous capture. The constant does not depend on the earlier
dates assigned to individual rows. -/
lemma hemp_capture (p : TraceFloor C) (v : HempSeen ε m y)
    (w : (2:ℝ)^m ≤ (C*ε)*3^m) (e : 0 < ε) : y ∈ ramieSet (C*ε) m := by
  obtain ⟨o,k,l,t,b⟩ := v
  have a : (C*ε)*y < h m y := by
    rw [mul_assoc]
    exact (mul_lt_mul_of_pos_left b p.1).trans_le ((lychee_refine p.1).mp p.2 k m y l t)
  have f : (y:ℝ) < 3^m :=
    lt_of_mul_lt_mul_left ((a.trans_le (SquareRootClock.trit_peak ..)).trans_le w) (mul_pos p.1 e).le
  exact mem_filter.mpr ⟨mem_range.mpr (by exact_mod_cast f),o,a⟩

lemma hemp_price (p : TraceFloor C) (e : 0 < ε)
    (w : (2:ℝ)^m ≤ (C*ε)*3^m) :
    (hempDates ε m).card ≤ (ramieSet (C*ε) m).card := by
  choose! f h using fun k (l : k ∈ hempDates ε m) => hemp_late l
  refine card_le_card_of_injOn f ?_ ?_
  · intro k d
    obtain ⟨s,t⟩ := mem_Icc.mp (mem_filter.mp d).1
    exact hemp_capture p ⟨(h k d).1,k,s,t,(h k d).2.1⟩ w e
  intro k a j b v
  exact hemp_unique a b (h k a) (v.symm ▸ h j b)

theorem hemp_sparse (g : NoDivergentOrbit) (e : 0 < ε) :
    Tendsto (fun m => ((hempDates ε m).card:ℝ)/m) atTop (𝓝 0) := by
  obtain ⟨c,p⟩ := floor_exists
  have v := mul_pos p.1 e
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ (ramie_few g v)
  filter_upwards [ramie_large v] with m t
  exact div_le_div_of_nonneg_right (by exact_mod_cast hemp_price p e t) (Nat.cast_nonneg _)

end CollatzConjecture.Ceiling.TritFirstCrossing

namespace CollatzConjecture.Ceiling.TritFirstCrossing
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor MaximalOccupation RayAccounting OddTableSquare FiniteTritFloor TritTableCompactness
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

theorem hemp_quiet (g : NoDivergentOrbit) (e : 0 < ε) (N : ℕ) :
    ∃ k ≥ N, 2 ≤ k ∧ ¬HempLive ε k := by
  by_contra! h
  obtain ⟨m,l,r⟩ := ((eventually_ge_atTop (2*N+4)).and
    ((hemp_sparse g e).eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))).exists
  have t : Icc (N+2) m ⊆ hempDates ε m := by
    intro k b
    obtain ⟨i,j⟩ := mem_Icc.mp b
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,j⟩,h k (by omega) (by omega)⟩
  have f := card_le_card t
  rw [Nat.card_Icc] at f
  have a : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  change ((hempDates ε m).card:ℝ)/m < 1/2 at r
  rw [div_lt_div_iff₀ a (by norm_num),one_mul] at r
  have u : (hempDates ε m).card*2 < m := by exact_mod_cast r
  omega

/-- At threshold 1/q it suffices to inspect y < q*2^m. -/
def HempPass (q m : ℕ) := HempCheck m (q*2^m) (1/q)

theorem hemp_test (p : 0 < q) (g : HempPass q m)
    (o : 0 < x) (t : x < q) : Bounded x := by
  have a : (0:ℝ)<q := by positivity
  refine hemp_prefix g o ?_
  rw [one_div,inv_mul_lt_iff₀ a,mul_one]
  exact_mod_cast t

lemma hemp_gate (p : 0 < q) (b : RamieFloor m (1/q))
    (l : 2 ≤ m) (v : ¬HempLive (1/q) m) : HempPass q m := by
  have u : (0:ℝ) < q := by positivity
  refine ⟨l,by positivity,b,?_,eq_empty_iff_forall_notMem.mpr fun y w =>
    v ⟨y,(mem_filter.mp w).2⟩⟩
  push_cast
  rw [← mul_assoc,div_mul_cancel₀ _ u.ne',one_mul]

end CollatzConjecture.Ceiling.TritFirstCrossing

namespace CollatzConjecture.Ceiling.TritFirstCrossing
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor MaximalOccupation RayAccounting OddTableSquare FiniteTritFloor TritTableCompactness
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

/-- Every sufficiently large integer threshold denominator works,
and empty dates occur beyond any prescribed cutoff. -/
theorem hemp_often (g : NoDivergentOrbit) :
    ∀ᶠ q : ℕ in atTop, ∀ N : ℕ, ∃ m ≥ N, HempPass q m := by
  obtain ⟨c,p⟩ := floor_exists
  obtain ⟨B,h⟩ := exists_nat_gt (1/c)
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop B] with q o r
  have a : (0:ℝ) < q := by positivity
  have b : 1/(q:ℝ) ≤ c := by
    have t : 1/c < (q:ℝ) := h.trans_le (by exact_mod_cast r)
    rw [div_lt_iff₀ p.1,mul_comm] at t
    exact (div_le_iff₀ a).mpr t.le
  intro N
  obtain ⟨m,l,y,v⟩ := hemp_quiet g (show 0 < 1/(q:ℝ) by positivity) N
  exact ⟨m,l,hemp_gate o (fun z _ u =>
    b.trans ((quince_floor p.1).mp p.2 m z (by omega) u)) y v⟩

theorem hemp_law :
    (∀ A : ℕ, ∃ q > A, ∃ m : ℕ, HempPass q m) ↔ NoDivergentOrbit := by
  constructor
  · intro f x o
    obtain ⟨q,t,m,l⟩ := f x
    exact hemp_test (by omega) l o t
  intro g A
  obtain ⟨q,t,r⟩ := ((eventually_gt_atTop A).and (hemp_often g)).exists
  obtain ⟨m,_,l⟩ := r 0
  exact ⟨q,t,m,l⟩

theorem hemp_every (v : ¬Bounded x) (t : 0 < ε) (a : ε*x < 1)
    (b : RamieFloor m ε) (u : 2 ≤ m) : HempLive ε m := by
  by_contra f
  obtain ⟨R,l⟩ := exists_nat_gt ((2:ℝ)^m/ε)
  rw [div_lt_iff₀ t,mul_comm] at l
  have g : HempCheck m R ε :=
    ⟨u,t,b,l.le,eq_empty_iff_forall_notMem.mpr fun y w => f ⟨y,(mem_filter.mp w).2⟩⟩
  exact v (hemp_prefix g (escaping_pos v) a)

end CollatzConjecture.Ceiling.TritFirstCrossing
