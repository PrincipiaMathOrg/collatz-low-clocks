import Collatz.Community.Ledger.DistinctPathBudget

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
Alternative parents on distinct shortcut paths.

This file proves the replacement step used in n-cb684dbb38. It uses
the reciprocal stopping test of DistinctPathBudget. Take a starting
site y with d+2 odd inputs and then two even inputs. The alternative
site (3*y-1)/4 reaches the same vertex two steps faster, entering
from a different parent.

* afork_read and afork_letters identify the parity word.
* afork_pair, afork_exclude and afork_min compare arrivals. A
  component minimum M excludes this word whenever 3*y <= 4*M.
* afork_reserve_all compares every prefix of the two reciprocal
  sums after shifting by two. afork_transfer moves failed tests
  to the shorter word for d >= 2.
* afork_replace is the finite-set version for arbitrary cutoff H
  and available run length L. It preserves cardinality, weakly
  increases the reciprocal sum, and deletes all such candidate
  prefixes whose arrivals fit strictly before the endpoint.
  Use H=2^33, L=24 for the application.

This is the deterministic replacement theorem. The exact numerical
grid with the deleted prefixes and the limiting matrix application
are separate computations and arguments. Neither Collatz conclusion
is assumed.
-/

namespace CollatzConjecture.Ceiling.AlternativeArrival
open Finset Filter Topology InvariantDensity TaoDensity DistinctPathBudget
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

/-- The competing starting site at a two-step fork. -/
def afork (y : ℕ) := (3*y-1)/4

/-- After two extra steps on the first arm, the second makes d
consecutive odd steps followed by an even step and an odd step. -/
def aforkWord (y d : ℕ) : Prop :=
  y % 4 = 3 ∧ (∀ i < d, T^[i] (afork y) % 2 = 1) ∧
  T^[d] (afork y) % 4 = 2

lemma afork_start (h : y%4 = 3) :
    4*afork y+1 = 3*y ∧ 0 < afork y ∧ afork y < y ∧ afork y%3 = 2 ∧
      y ≤ T y ∧ T^[2] y = 3*afork y+2 := by
  have a := T_odd (n:=y) (Nat.odd_iff.mpr (by omega))
  have b := T_odd (n:=T y) (Nat.odd_iff.mpr (by omega))
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ T (T y) = _
  unfold afork
  omega

lemma afork_rise (h : x%2 = 1) :
    T (3*x+2) = 3*T x+2 ∧ x < T x ∧ 3*x < 2*T x := by
  have a := T_odd (n:=x) (Nat.odd_iff.mpr h)
  have b := T_odd (n:=3*x+2) (Nat.odd_iff.mpr (by omega))
  omega

lemma afork_end (h : x%4 = 2) :
    T (3*x+2) ≠ T x ∧ T (T (3*x+2)) = T (T x) ∧ 2*T x = x := by
  obtain ⟨k,hk⟩ : ∃ k, x=4*k+2 := ⟨x/4,by omega⟩
  subst x
  have a : T (4*k+2) = 2*k+1 := by rw [show 4*k+2=2*(2*k+1) by omega,T_even]
  have b : T (3*(4*k+2)+2) = 2*(3*k+2) := by
    rw [show 3*(4*k+2)+2=2*(2*(3*k+2)) by omega,T_even]
  rw [b,a,T_even]
  have c := T_odd (n:=2*k+1) (Nat.odd_iff.mpr (by omega))
  omega

end CollatzConjecture.Ceiling.AlternativeArrival

namespace CollatzConjecture.Ceiling.AlternativeArrival
open Finset Filter Topology InvariantDensity TaoDensity DistinctPathBudget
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

lemma afork_sync (h : aforkWord y d) (hi : i ≤ d) :
    T^[i+2] y = 3*(T^[i] (afork y))+2 ∧ afork y ≤ T^[i] (afork y) := by
  induction i with
  | zero =>
    exact ⟨(afork_start h.1).2.2.2.2.2,le_rfl⟩
  | succ i ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    rw [show i.succ+2 = (i+2).succ by omega,
      Function.iterate_succ_apply' T (i+2) y, Function.iterate_succ_apply' T i (afork y),a]
    have c := afork_rise (h.2.1 i hi)
    exact ⟨c.1,b.trans c.2.1.le⟩

/-- Different last parents at a common arrival, with two steps saved. -/
theorem afork_pair (h : aforkWord y d) :
    T^[d+3] y ≠ T^[d+1] (afork y) ∧ T^[d+4] y = T^[d+2] (afork y) := by
  obtain ⟨a, b, _⟩ := afork_end h.2.2
  have t := (afork_sync h le_rfl).1
  rw [Function.iterate_succ_apply' T (d+3) y, Function.iterate_succ_apply' T (d+2) y,
     Function.iterate_succ_apply' T (d+1) (afork y), Function.iterate_succ_apply' T d (afork y), t]
  exact ⟨a,b⟩

lemma afork_later (h : aforkWord y d) (hi : d+2 ≤ i) :
    T^[i+2] y = T^[i] (afork y) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [show d+2+j+2=j+(d+4) by omega,add_comm (d+2) j,
      Function.iterate_add_apply,Function.iterate_add_apply T j,(afork_pair h).2]

end CollatzConjecture.Ceiling.AlternativeArrival

namespace CollatzConjecture.Ceiling.AlternativeArrival
open Finset Filter Topology InvariantDensity TaoDensity DistinctPathBudget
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

/-- A chain of distinct departures cannot pay for both sides. The
two meeting dates must still be among the distinct sites. -/
theorem afork_exclude (h : aforkWord y d)
    (hu : Set.InjOn (fun i => T^[i] x) (↑(range n) : Set ℕ))
    (hi : T^[i] x = y) (hj : T^[j] x = afork y)
    (bi : i+(d+4) < n) (bj : j+(d+2) < n) : False := by
  obtain ⟨a,b⟩ := afork_pair h
  have e : d+4+i = d+2+j := by
    refine hu (show d+4+i ∈ range n from mem_range.mpr (by omega))
        (show d+2+j ∈ range n from mem_range.mpr (by omega)) ?_
    dsimp
    rw [Function.iterate_add_apply,Function.iterate_add_apply T (d+2),hi,hj,b]
  apply a
  rw [← hi,← Function.iterate_add_apply,show d+3+i=d+1+j by omega,Function.iterate_add_apply,hj,hi]

/-- Every start in a component with this word has a strictly
smaller positive companion in that very component. -/
theorem afork_smaller (h : aforkWord y d) :
    ∃ z, 0 < z ∧ z < y ∧ z%3=2 ∧ 4*z+1=3*y ∧
        T^[d+2] z = T^[d+4] y := by
  obtain ⟨a,b,c,u,_⟩ := afork_start h.1
  exact ⟨afork y,b,c,u,a,(afork_pair h).2.symm⟩

/-- The word is excluded all the way up to four thirds of a
component minimum. No assumptions on eventual periodicity. -/
theorem afork_min (h : aforkWord y d)
    (small : ∀ z, 0 < z → T^[d+2] z = T^[d+4] y → M ≤ z) : 4*M < 3*y := by
  obtain ⟨z,a,_,_,b,c⟩ := afork_smaller h
  have v := small z a c
  omega

end CollatzConjecture.Ceiling.AlternativeArrival

namespace CollatzConjecture.Ceiling.AlternativeArrival
open Finset Filter Topology InvariantDensity TaoDensity DistinctPathBudget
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

lemma afork_rec (hx : 0 < x) (hxy : x ≤ y) : warppRec y ≤ warppRec x := by
  unfold warppRec
  gcongr

lemma afork_reserve (h : y%4 = 3) :
    warppRec y + warppSum y 2 < warppRec (afork y) := by
  obtain ⟨eq,a,l,_,q,_⟩ := afork_start h
  have b := a.trans l
  have c : 4/(y:ℝ) < 3/(afork y:ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show 4*afork y < 3*y by omega)
  have f : 4*warppRec y < 3*warppRec (afork y) := by
    unfold warppRec
    simpa [div_eq_mul_inv] using c
  have g : ∀ z, warppDue z ≤ warppRec z/6 := by
    intro z
    unfold warppDue
    split
    · exact div_nonneg (warpp_rec_nn _) (by norm_num)
    · exact le_rfl
  have t := afork_rec b q
  have u : warppSum y 2 = warppDue y + warppDue (T y) := by
    simp [warppSum, sum_range_succ]
  rw [u]
  linarith only [f,g y,g (T y),t]

lemma afork_due (h : aforkWord y d) (hi : i < d) :
    warppDue (T^[i+2] y) ≤ warppDue (T^[i] (afork y)) := by
  obtain ⟨e,b⟩ := afork_sync h hi.le
  have u := h.2.1 i hi
  have q : 0 < T^[i] (afork y) := by omega
  have a : T^[i+2] y % 2 ≠ 0 := by omega
  unfold warppDue
  rw [ite_eq_right a,ite_eq_right (show T^[i] (afork y) % 2 ≠ 0 by omega)]
  exact div_le_div_of_nonneg_right (afork_rec q (by omega)) (by norm_num)

end CollatzConjecture.Ceiling.AlternativeArrival

namespace CollatzConjecture.Ceiling.AlternativeArrival
open Finset Filter Topology InvariantDensity TaoDensity DistinctPathBudget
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

lemma afork_due_all (h : aforkWord y d) (i : ℕ) :
    warppDue (T^[i+2] y) ≤ warppDue (T^[i] (afork y)) := by
  by_cases a : i < d
  · exact afork_due h a
  by_cases b : d+2 ≤ i
  · rw [afork_later h b]
  have e : T^[i+2] y % 2 = 0 := by
    have q := (afork_sync h le_rfl).1
    have r := h.2.2
    rcases (show i=d ∨ i=d+1 by omega) with rfl|rfl
    · omega
    · have p : 2*T (T^[d+2] y) = T^[d+2] y := by
        have s : T^[d+2] y = 2*(T^[d+2] y/2) := by omega
        conv => lhs; arg 2; arg 1; rw [s]
        rw [T_even]
        omega
      rw [show d+1+2 = (d+2).succ by omega,Function.iterate_succ_apply']
      omega
  calc warppDue (T^[i+2] y) = 0 := by unfold warppDue; rw [ite_eq_left e]
       _ ≤ _ := warpp_due_nn _

/-- The extra reciprocal from the smaller start pays the two initial
debits. All debits thereafter dominate term by term. -/
theorem afork_reserve_all (h : aforkWord y d) (i : ℕ) :
    warppRec y + warppSum y (i+2) <
      warppRec (afork y) + warppSum (afork y) i := by
  rw [add_comm i 2,warpp_sum_add,← add_assoc]
  refine add_lt_add_of_lt_of_le (afork_reserve h.1) ?_
  unfold warppSum
  refine sum_le_sum fun j _ => ?_
  rw [← Function.iterate_add_apply]
  exact afork_due_all h j

end CollatzConjecture.Ceiling.AlternativeArrival

namespace CollatzConjecture.Ceiling.AlternativeArrival
open Finset Filter Topology InvariantDensity TaoDensity DistinctPathBudget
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

lemma afork_above (h : aforkWord y d) (hd : 2 ≤ d) (hi : 0 < i)
    (li : i < d+2) : afork y < T^[i] (afork y) := by
  have leap : ∀ j < d, 3 * T^[j] (afork y) < 2 * T^[j+1] (afork y) := by
    intro j lt
    rw [Function.iterate_succ_apply' T j]
    exact (afork_rise (h.2.1 j lt)).2.2
  by_cases a : i ≤ d
  · have u := (afork_sync h (show i-1 ≤ d by omega)).2
    have v := leap (i-1) (by omega)
    rw [Nat.sub_add_cancel hi] at v
    omega
  · have u := (afork_sync h (show d-2 ≤ d by omega)).2
    have v := leap (d-2) (by omega)
    have w := leap (d-1) (by omega)
    rw [show d-2+1=d-1 by omega] at v
    rw [show d-1+1=d by omega] at w
    have b := (afork_end h.2.2).2.2
    rw [show i=d+1 by omega,Function.iterate_succ_apply' T d]
    omega

lemma afork_high (h : aforkWord y d) (hd : 2 ≤ d)
    (lo : H ≤ afork y) (hi : ∀ i ≤ n+2, H ≤ T^[i] y) :
    ∀ i ≤ n, H ≤ T^[i] (afork y) := by
  intro i li
  by_cases a : d+2 ≤ i
  · rw [← afork_later h a]
    exact hi _ (by omega)
  rcases Nat.eq_zero_or_pos i with rfl|b
  · exact lo
  · exact lo.trans (afork_above h hd b (by omega)).le

end CollatzConjecture.Ceiling.AlternativeArrival

namespace CollatzConjecture.Ceiling.AlternativeArrival
open Finset Filter Topology InvariantDensity TaoDensity DistinctPathBudget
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

/-- A failed test transfers to the competing start. Just two extra
steps on the original arm suffice, independently of the run length. -/
theorem afork_miss (h : aforkWord y d) (hd : 2 ≤ d) (m : warppMiss y (n+2)) :
    warppMiss (afork y) n := by
  intro i hi li
  by_cases a : d+2 ≤ i
  · rw [← afork_later h a]
    exact (m (i+2) (by omega) (by omega)).trans (afork_reserve_all h i)
  have w := afork_above h hd hi (by omega)
  have pos := (afork_start h.1).2.1
  have cmp : warppRec (T^[i] (afork y)) < warppRec (afork y) := by
    unfold warppRec
    exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast w)
  exact lt_add_of_lt_of_nonneg cmp (warpp_sum_nn _ _)

/-- Membership of the original site implies membership of its smaller
competitor at the latter's own binary length. -/
theorem afork_transfer (h : aforkWord y d) (hd : 2 ≤ d)
    (lo : 2*H ≤ y) (hi : ∀ i ≤ y.log2+2, H ≤ T^[i] y)
    (m : warppMiss y (y.log2+2)) :
    (∀ i ≤ (afork y).log2, H ≤ T^[i] (afork y)) ∧
    warppMiss (afork y) (afork y).log2 := by
  obtain ⟨eq,a,l,_⟩ := afork_start h.1
  have le : (afork y).log2 ≤ y.log2 := by
    exact (Nat.le_log2 (a.trans l).ne').mpr
      (((Nat.le_log2 a.ne').mp le_rfl).trans l.le)
  exact ⟨afork_high h hd (by omega) (fun i z => hi i (by omega)),
        afork_miss h hd (fun i v z => m i v (by omega))⟩

end CollatzConjecture.Ceiling.AlternativeArrival

namespace CollatzConjecture.Ceiling.AlternativeArrival
open Finset Filter Topology InvariantDensity TaoDensity DistinctPathBudget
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

/-- The parity word on the first arm is exactly a run of d+2 odd
departures followed by two even departures. -/
theorem afork_letters (h : aforkWord y d) :
    (∀ i < d+2, T^[i] y%2=1) ∧ T^[d+2] y%4=0 := by
  constructor
  · intro i hi
    have u := h.1
    by_cases v : i < 2
    · interval_cases i
      · change y%2=1
        omega
      · change T y%2=1
        have a := T_odd (n:=y) (Nat.odd_iff.mpr (by omega))
        omega
    · have a := (afork_sync h (show i-2 ≤ d by omega)).1
      rw [Nat.sub_add_cancel (by omega : 2 ≤ i)] at a
      have b := h.2.1 (i-2) (by omega)
      omega
  · have a := (afork_sync h le_rfl).1
    have b := h.2.2
    omega

lemma afork_never (h : aforkWord y d) (k : ℕ) : ¬aforkWord (afork y) k := by
  intro b
  obtain ⟨p,q⟩ := afork_letters b
  have v := h.2.2
  rcases lt_trichotomy d (k+2) with a|a|a
  · have e := p d a
    omega
  · rw [a] at v
    omega
  · have e := h.2.1 _ a
    omega

lemma afork_inj (h : aforkWord x d) (q : aforkWord y k)
    (e : afork x = afork y) : x=y := by
  have a := (afork_start h.1).1
  have b := (afork_start q.1).1
  omega

end CollatzConjecture.Ceiling.AlternativeArrival

namespace CollatzConjecture.Ceiling.AlternativeArrival
open Finset Filter Topology InvariantDensity TaoDensity DistinctPathBudget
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

theorem afork_read (h : ∀ i < d+2, T^[i] y%2=1)
    (q : T^[d+2] y%4=0) : aforkWord y d := by
  have a : y%2=1 := h 0 (by omega)
  have b : T y%2=1 := h 1 (by omega)
  have e := T_odd (n:=y) (Nat.odd_iff.mpr a)
  have r : y%4=3 := by omega
  have sync : ∀ i ≤ d, T^[i+2] y = 3*T^[i] (afork y)+2 := by
    intro i hi
    induction i with
    | zero => exact (afork_start r).2.2.2.2.2
    | succ i ih =>
      have u := ih (by omega)
      have v := h (i+2) (by omega)
      rw [show i.succ+2=(i+2).succ by omega,Function.iterate_succ_apply' T (i+2) y,
        Function.iterate_succ_apply' T i (afork y),u]
      exact (afork_rise (by omega)).1
  refine ⟨r,?_,?_⟩
  · intro i hi
    have u := sync i hi.le
    have v := h (i+2) (by omega)
    omega
  · have u := sync d le_rfl
    omega

def aforkCut (H L y : ℕ) : Prop :=
  2*H ≤ y ∧ ∃ d, 2 ≤ d ∧ d+4 ≤ L ∧ aforkWord y d

noncomputable def aforkPick (H L y : ℕ) := if aforkCut H L y then afork y else y

/-- Only indices with enough room strictly before the endpoint
to compare the two arrivals can be charged. -/
def aforkRoom (x n L y : ℕ) : Prop := ∃ i, i+L<n ∧ T^[i] x=y

end CollatzConjecture.Ceiling.AlternativeArrival

namespace CollatzConjecture.Ceiling.AlternativeArrival
open Finset Filter Topology InvariantDensity TaoDensity DistinctPathBudget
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

lemma afork_separate (hu : Set.InjOn (fun i => T^[i] x) (↑(range n) : Set ℕ))
    (p : aforkRoom x n L y) (q : aforkRoom x n L z) (h : aforkCut H L y) :
    afork y ≠ z := by
  rintro rfl
  obtain ⟨i,a,b⟩ := p
  obtain ⟨j,c,e⟩ := q
  obtain ⟨_,d,_,u,v⟩ := h
  exact afork_exclude v hu b e (by omega) (by omega)

theorem afork_injective (hu : Set.InjOn (fun i => T^[i] x) (↑(range n) : Set ℕ))
    (room : ∀ y ∈ S, aforkRoom x n L y) :
    Set.InjOn (aforkPick H L) (↑S : Set ℕ) := by
  intro y p z q e
  unfold aforkPick at e
  split at e <;> rename_i h
  · split at e <;> rename_i k
    · obtain ⟨_,d,_,_,a⟩ := h
      obtain ⟨_,t,_,_,b⟩ := k
      exact afork_inj a b e
    · exact (afork_separate hu (room y p) (room z q) h e).elim
  · split at e <;> rename_i k
    · exact (afork_separate hu (room z q) (room y p) k e.symm).elim
    · exact e

lemma afork_pick_cost (H L y : ℕ) :
    warppRec y ≤ warppRec (aforkPick H L y) := by
  unfold aforkPick
  split
  · rename_i h
    obtain ⟨_,d,_,_,a⟩ := h
    obtain ⟨_,p,q,_⟩ := afork_start a.1
    exact afork_rec p q.le
  · exact le_rfl

end CollatzConjecture.Ceiling.AlternativeArrival

namespace CollatzConjecture.Ceiling.AlternativeArrival
open Finset Filter Topology InvariantDensity TaoDensity DistinctPathBudget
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

def aforkLive (H y n : ℕ) : Prop :=
  y%3 ≠ 0 ∧ (∀ i ≤ n, H ≤ T^[i] y) ∧ warppMiss y n

lemma afork_image_live (h : aforkLive H y (y.log2+2)) :
    let z := aforkPick H L y
    aforkLive H z z.log2 ∧ ¬aforkCut H L z := by
  dsimp only [aforkPick]
  split <;> rename_i b
  · obtain ⟨lo,d,hd,_,q⟩ := b
    have unit := (afork_start q.1).2.2.2.1
    refine ⟨⟨by omega,afork_transfer q hd lo h.2.1 h.2.2⟩,?_⟩
    rintro ⟨_,i,_,_,t⟩
    exact afork_never q i t
  · exact ⟨⟨h.1,fun i v => h.2.1 i (by omega),fun i p v => h.2.2 i p (by omega)⟩,b⟩

/-- An injective replacement, preserving or increasing the reciprocal
sum while removing every supported fork from the charged set. -/
theorem afork_replace (hu : Set.InjOn (fun i => T^[i] x) (↑(range n) : Set ℕ))
    (room : ∀ y ∈ S, aforkRoom x n L y)
    (live : ∀ y ∈ S, aforkLive H y (y.log2+2)) :
    ∃ B : Finset ℕ, #B = #S ∧
      (∀ z ∈ B, aforkLive H z z.log2 ∧ ¬aforkCut H L z) ∧
      ∑ y ∈ S, warppRec y ≤ ∑ z ∈ B, warppRec z := by
  have inj := afork_injective (H:=H) hu room
  refine ⟨S.image (aforkPick H L),card_image_of_injOn inj,?_,?_⟩
  · intro z hz
    obtain ⟨y,p,rfl⟩ := mem_image.mp hz
    exact afork_image_live (live y p)
  · rw [sum_image inj]
    exact sum_le_sum fun y _ => afork_pick_cost H L y

end CollatzConjecture.Ceiling.AlternativeArrival
