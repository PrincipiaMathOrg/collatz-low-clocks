import Collatz.Community.Ledger.OriginalSparseFirstFailure
import Collatz.Community.Ledger.StepFailsAtComponentMin
import Collatz.Community.Ledger.TriplingForwardBandResidual
import Collatz.Ledger.ShortcutDrift
import Collatz.Ledger.LastExit

/-!
The original sparse rank detects each invariant label that differs from its
value at 1. In particular each nonunit ordinary component is separated by a
gate in the same finite-height residual. Boundedness and bounded nonunit
basins give separate tests for the two open steps.
-/

namespace CollatzConjecture.OriginalSparseComponentSeparation

open Function TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open OneFamilyComponentMinimum (joined_step joined_label ComponentMin)
open TriplingForwardBandResidual (ResidualBand outside_band_step)
open OriginalSparseFirstFailure (Sparse upper paid_of_earlier)

local notation "Joined" => OneFamilyComponentMinimum.Joined

/-- Earlier comparisons for just one label suffice to establish its literal
Below at the next sparse parent. -/
theorem below_of_earlier_labels {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (sB : Sparse B) (prior : ∀ c, 0 < c → Sparse c → c < B → Q P c) :
    TriplingAgreementBelowWith V P B := by
  intro c cp _ cheap
  have rankB : V B = B := rank_at_sparse sB
  rw [rankB] at cheap
  by_cases sc : Sparse c
  · have rankC : V c = c := rank_at_sparse sc
    rw [rankC] at cheap
    exact prior c cp sc cheap
  · have rankC : V c = 9*196609*c := by
      unfold V rank
      exact ite_eq_right sc
    rw [rankC] at cheap
    have low := paid_of_earlier hp prior cp (by omega : 196609*c ≤ B)
    have high := paid_of_earlier hp prior (by dsimp only [upper]; omega : 0 < upper c)
      (by dsimp only [upper]; omega : 196609*upper c ≤ B)
    exact low.trans high.symm

/-- The first failed comparison of an invariant label lies in ResidualBand,
with a bound from any positive source on which that label differs from 1. -/
theorem first_separation {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {n : ℕ} (pn : 0 < n) (different : ¬ (P n ↔ P 1)) :
    ∃ B, 0 < B ∧ Sparse B ∧ ResidualBand B ∧ B < 196609*n ∧ ¬Q P B ∧
      (∀ c, 0 < c → Sparse c → c < B → Q P c) := by
  classical
  have exists_bad : ∃ B, 0 < B ∧ Sparse B ∧ B < 196609*n ∧ ¬Q P B := by
    by_contra none
    apply different
    apply paid_of_earlier hp _ pn le_rfl
    intro c pc sc lt
    by_contra fail
    exact none ⟨c,pc,sc,lt,fail⟩
  let B := Nat.find exists_bad
  obtain ⟨pB,sB,lt,fail⟩ := Nat.find_spec exists_bad
  have prior (c : ℕ) (pc : 0 < c) (sc : Sparse c) (small : c < B) : Q P c := by
    by_contra bad
    exact Nat.find_min exists_bad small ⟨pc,sc,small.trans lt,bad⟩
  have residual : ResidualBand B := by
    by_contra outside
    exact fail (outside_band_step P hp B pB sB outside (below_of_earlier_labels hp sB prior))
  exact ⟨B,pB,sB,residual,lt,fail,prior⟩

private theorem joined_symm {x y : ℕ} (h : Joined x y) : Joined y x := by
  obtain ⟨i,j,eq⟩ := h
  exact ⟨j,i,eq.symm⟩

private theorem joined_trans {x y z : ℕ} (h : Joined x y) (g : Joined y z) :
    Joined x z := by
  have label := joined_step x
  exact (joined_label label g).mp ((joined_label label h).mp ⟨0,0,rfl⟩)

private theorem no_pay {m B x : ℕ} (minimum : ComponentMin m) (lt : B < 196609*m)
    (pos : 0 < x) (hit : Joined m x) (j : ℕ) : B < 196609 * shortcutStep^[j] x := by
  have stepPos {y : ℕ} (p : 0 < y) : 0 < shortcutStep y := by
    change 0 < if Even y then y/2 else (3*y+1)/2
    split
    · rename_i parity
      have mod := Nat.even_iff.mp parity
      omega
    · omega
  have posJ : 0 < shortcutStep^[j] x := by
    induction j with
    | zero => exact pos
    | succ j ih =>
      rw [iterate_succ_apply']
      exact stepPos ih
  have from_x : Joined x (shortcutStep^[j] x) := ⟨j,0,rfl⟩
  have le := minimum _ posJ (joined_trans hit from_x)
  exact lt.trans_le (Nat.mul_le_mul_left 196609 le)

/-- Every positive component disjoint from 1 has a separating query in the
original height residual. Its arm in the component cannot reach any paid
vertex at any time. -/
theorem component_separator {m : ℕ} (pm : 0 < m) (minimum : ComponentMin m)
    (not_one : ¬Joined m 1) :
    ∃ B, 0 < B ∧ Sparse B ∧ ResidualBand B ∧ m ≤ 4*B-1 ∧ B < 196609*m ∧
      ¬Q (Joined m) B ∧
      (∀ c, 0 < c → Sparse c → c < B → Q (Joined m) c) ∧
      ∃ x, (x = B ∨ x = upper B) ∧ Joined m x ∧
        ∀ j, B < 196609 * shortcutStep^[j] x := by
  have diff : ¬(Joined m m ↔ Joined m 1) := fun e => not_one (e.mp ⟨0,0,rfl⟩)
  obtain ⟨B,pB,sB,res,upper_bound,fail,prior⟩ := first_separation (joined_step m) pm diff
  have arms : (Joined m B ∧ ¬Joined m (upper B)) ∨
      (¬Joined m B ∧ Joined m (upper B)) := by
    change ¬(Joined m B ↔ Joined m (upper B)) at fail
    tauto
  have low : m ≤ 4*B-1 := by
    rcases arms with h | h
    · have := minimum B pB h.1
      omega
    · have seed : Joined (4*B-1) (upper B) :=
        ⟨2,0,StepFailsAtComponentMin.two_steps B pB⟩
      exact minimum (4*B-1) (by omega) (joined_trans h.2 (joined_symm seed))
  refine ⟨B,pB,sB,res,low,upper_bound,fail,prior,?_⟩
  rcases arms with h | h
  · exact ⟨B,Or.inl rfl,h.1,no_pay minimum upper_bound pB h.1⟩
  · exact ⟨upper B,Or.inr rfl,h.2,no_pay minimum upper_bound (by dsimp only [upper]; omega) h.2⟩

/-- Below twice the component minimum, a sparse lower arm cannot be in
that component. A separating comparison there must enter on the upper arm. -/
theorem lower_not_joined_below_twice {m B : ℕ} (minimum : ComponentMin m)
    (sB : Sparse B) (near : B < 2*m) :
    ¬Joined m B := by
  intro hit
  have prof := sparse_profile (fuel := Nat.size)
    (rays := TriplingMersenneSupport.paperRequests) sB
  have even : Even B := by rw [Nat.even_iff]; omega
  have half : shortcutStep B = B/2 := by
    change (if Even B then B/2 else (3*B+1)/2) = B/2
    rw [ite_eq_left even]
  have hit_half := (joined_step m B).mp hit
  rw [half] at hit_half
  have le := minimum (B/2) (by omega) hit_half
  omega

/-- An invariant label is constant on positive integers exactly when its
two sparse arms agree on the accepted height residual. -/
theorem constant_iff_band_labels {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n, 0 < n → (P n ↔ P 1)) ↔
      ∀ B, 0 < B → Sparse B → ResidualBand B → Q P B := by
  constructor
  · intro all B pB _ _
    exact (all B pB).trans (all (upper B) (by dsimp only [upper]; omega)).symm
  · intro h n pn
    by_contra wrong
    obtain ⟨B,pB,sB,band,_,fail,_⟩ := first_separation hp pn wrong
    exact fail (h B pB sB band)

private theorem bounded_invariant (n : ℕ) : HasBoundedOrbit n ↔ HasBoundedOrbit (shortcutStep n) := by
  rw [hasBoundedOrbit_iff_shortcutBound, hasBoundedOrbit_iff_shortcutBound]
  constructor
  · rintro ⟨B,cap⟩
    exact ⟨B, fun j => by rw [← iterate_succ_apply]; exact cap (j+1)⟩
  · rintro ⟨B,cap⟩
    refine ⟨max n B, fun j => ?_⟩
    cases j with
    | zero => exact Nat.le_max_left ..
    | succ j =>
      rw [iterate_succ_apply]
      exact (cap j).trans (Nat.le_max_right ..)

private theorem one_bounded : HasBoundedOrbit 1 := by
  refine ⟨4, fun k => ?_⟩
  rcases iterate_one_mem k with eq | eq | eq <;> rw [eq] <;> decide

/-- The divergence half only needs the boundedness label on original sparse
arms in the finite-height residual. -/
theorem noDivergentOrbit_iff_band_labels :
    NoDivergentOrbit ↔ ∀ B, 0 < B → Sparse B → ResidualBand B → Q HasBoundedOrbit B := by
  constructor
  · intro all B pB _ _
    have up : 0 < upper B := by dsimp only [upper]; omega
    exact ⟨fun _ => all (upper B) up, fun _ => all B pB⟩
  · intro gates n pn
    exact ((constant_iff_band_labels bounded_invariant).mpr gates n pn).mpr one_bounded

/-- Positive starts in a bounded basin outside the trivial cycle. The label
can be false on divergent starts. -/
def BoundedOutsideOne (n : ℕ) : Prop := HasBoundedOrbit n ∧ ¬ReachesOne n

private theorem boundedOutsideOne_invariant (n : ℕ) :
    BoundedOutsideOne n ↔ BoundedOutsideOne (shortcutStep n) :=
  and_congr (bounded_invariant n) (not_congr (reachesOne_shortcut_invariant n))

private theorem no_cycle_for_bounded (hc : NoNontrivialCycle) {n : ℕ}
    (pn : 0 < n) (h : HasBoundedOrbit n) : ReachesOne n := by
  obtain ⟨B, cap⟩ := h
  obtain ⟨i,p,hp,period⟩ := exists_periodic_of_bounded cap
  have pos : 0 < collatzStep^[i] n := iterate_collatzStep_pos pn i
  rcases hc _ p pos hp period with at_1 | at_2 | at_4
  · exact ⟨i, at_1⟩
  · refine ⟨i+1, ?_⟩
    rw [iterate_succ_apply', at_2, collatzStep_two]
  · refine ⟨i+2, ?_⟩
    rw [show i+2 = (i+1)+1 from rfl, iterate_succ_apply', iterate_succ_apply',
      at_4, collatzStep_four, collatzStep_two]

private theorem bounded_periodic {n p : ℕ} (hp : 0 < p) (loop : collatzStep^[p] n = n) :
    HasBoundedOrbit n := by
  apply orbit_bounded_of_repeat (f := collatzStep) (a := n) (i := 0) (j := p) hp
  exact loop.symm

private theorem periodic_convergence {n p : ℕ} (hp : 0 < p)
    (loop : collatzStep^[p] n = n) (conv : ReachesOne n) :
    n = 1 ∨ n = 2 ∨ n = 4 := by
  obtain ⟨m, reaches⟩ := conv
  have per : Function.IsPeriodicPt collatzStep p n := loop
  have closes : collatzStep^[p*m] n = n := (per.mul_const m).eq
  have le : m ≤ p*m := Nat.le_mul_of_pos_left m hp
  have atOne : collatzStep^[p*m] n = collatzStep^[p*m-m] 1 := by
    rw [← reaches, ← iterate_add_apply, Nat.sub_add_cancel le]
  rw [closes] at atOne
  rw [atOne]
  exact iterate_one_mem _

/-- The cycle half only needs the bounded-outside-one label on the same
sparse residual. No global boundedness hypothesis is used. -/
theorem noNontrivialCycle_iff_band_labels :
    NoNontrivialCycle ↔ ∀ B, 0 < B → Sparse B → ResidualBand B → Q BoundedOutsideOne B := by
  constructor
  · intro all B pB _ _
    have lo : ¬BoundedOutsideOne B := fun h => h.2 (no_cycle_for_bounded all pB h.1)
    have hi : ¬BoundedOutsideOne (upper B) :=
      fun h => h.2 (no_cycle_for_bounded all (by dsimp only [upper]; omega) h.1)
    exact ⟨fun h => (lo h).elim, fun h => (hi h).elim⟩
  · intro gates n p pn hp cycle
    have base : ¬ BoundedOutsideOne 1 := fun outside => outside.2 ⟨0,rfl⟩
    have hyp := (constant_iff_band_labels boundedOutsideOne_invariant).mpr gates
    have conv : ReachesOne n := by
      by_contra wrong
      exact base ((hyp n pn).mp ⟨bounded_periodic hp cycle,wrong⟩)
    exact periodic_convergence hp cycle conv

/-- Each individual positive nontrivial periodic basin is distinguished by a
sparse comparison in the finite-height residual. -/
theorem periodic_basin_separates {n p : ℕ} (pn : 0 < n) (hp : 0 < p)
    (cycle : collatzStep^[p] n = n) (nontrivial : ¬(n = 1 ∨ n = 2 ∨ n = 4)) :
    ∃ B, 0 < B ∧ Sparse B ∧ ResidualBand B ∧ B < 196609*n ∧ ¬Q (Joined n) B := by
  have not_one : ¬Joined n 1 := by
    intro same
    have one : ReachesOne 1 := ⟨0,rfl⟩
    exact nontrivial (periodic_convergence hp cycle
      ((joined_label reachesOne_shortcut_invariant same).mpr one))
  have diff : ¬(Joined n n ↔ Joined n 1) := fun h => not_one (h.mp ⟨0,0,rfl⟩)
  obtain ⟨B,bp,hit,res,below,bad,_⟩ := first_separation (joined_step n) pn diff
  exact ⟨B,bp,hit,res,below,bad⟩

#print axioms component_separator
#print axioms periodic_basin_separates
#print axioms noDivergentOrbit_iff_band_labels
#print axioms noNontrivialCycle_iff_band_labels

end CollatzConjecture.OriginalSparseComponentSeparation
