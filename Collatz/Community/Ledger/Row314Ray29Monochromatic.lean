import Collatz.Community.Ledger.MonksArithmetic
import Collatz.Community.Ledger.Row314RayFirstFailureCriteria
import Mathlib.Data.Finset.Lattice.Fold

namespace CollatzConjecture.Row314Ray29Monochromatic

open Row314Ray29Ordinary (ray29)
open Row314RayFirstFailureCriteria (Goals)

/-- Every positive input has the same ordinary reaching label as arbitrarily
late buyers on any fixed arithmetic subprogression of ray 29. -/
theorem occurs (a p L n : ℕ) (hp : 0 < p) (hn : 0 < n) :
    ∃ k : ℕ, L ≤ k ∧ (ReachesOne n ↔ ReachesOne (ray29 (a + p*k))) := by
  obtain ⟨j, i, h, _, meet⟩ := Monks.progression_merger_above
    (ray29 (a + p*L)) (2972033482752*p) n 0
    (Nat.mul_pos (by decide) hp) hn
  have index : ray29 (a + p*L) + 2972033482752*p*j = ray29 (a + p*(L+j)) := by
    unfold ray29
    ring
  rw [index] at meet
  refine ⟨L+j, by omega, ?_⟩
  calc
    ReachesOne n ↔ ReachesOne (collatzStep^[i] n) := (reachesOne_iff_iterate i n).symm
    _ ↔ ReachesOne (collatzStep^[h] (ray29 (a + p*(L+j)))) := by rw [meet]
    _ ↔ ReachesOne (ray29 (a + p*(L+j))) := reachesOne_iff_iterate _ _

/-- Either possible constant label on a tail of a single arithmetic
subprogression suffices. The label on that tail is then true. -/
theorem goals_iff_monochromatic (a p L : ℕ) (hp : 0 < p) :
    Goals ↔ ∃ color : Prop, ∀ k : ℕ, L ≤ k →
      (ReachesOne (ray29 (a + p*k)) ↔ color) := by
  constructor
  · intro goals
    have total := Row314RayFirstFailureCriteria.goals_iff.mp goals
    exact ⟨True, fun k _ => iff_true_intro (total _ (by unfold ray29; omega))⟩
  · rintro ⟨color, mono⟩
    have all (n : ℕ) (hn : 0 < n) : ReachesOne n ↔ color := by
      obtain ⟨k, late, label⟩ := occurs a p L n hp hn
      exact label.trans (mono k late)
    have one : ReachesOne 1 := ⟨0, rfl⟩
    exact Row314RayFirstFailureCriteria.goals_iff.mpr
      (fun n hn => (all n hn).mpr ((all 1 (by decide)).mp one))

/-- An explicitly specified finite exception set can be discarded. -/
theorem goals_iff_except_finset (a p : ℕ) (hp : 0 < p) (E : Finset ℕ) :
    Goals ↔ ∃ color : Prop, ∀ k : ℕ, k ∉ E →
      (ReachesOne (ray29 (a + p*k)) ↔ color) := by
  constructor
  · intro goals
    obtain ⟨color, h⟩ := (goals_iff_monochromatic a p 0 hp).mp goals
    exact ⟨color, fun k _ => h k (Nat.zero_le _)⟩
  · rintro ⟨color, h⟩
    apply (goals_iff_monochromatic a p (E.sup id + 1) hp).mpr
    refine ⟨color, fun k hk => h k ?_⟩
    intro mem
    have le : k ≤ E.sup id := Finset.le_sup (f := id) mem
    omega

/-- Even eventual periodicity only within a single fixed arithmetic
subprogression forces both original goals. -/
theorem goals_iff_eventual_period_on (a p : ℕ) (hp : 0 < p) :
    Goals ↔ ∃ d L : ℕ, 0 < d ∧ ∀ k : ℕ, L ≤ k →
      (ReachesOne (ray29 (a + p*(k+d))) ↔ ReachesOne (ray29 (a + p*k))) := by
  constructor
  · intro goals
    have total := Row314RayFirstFailureCriteria.goals_iff.mp goals
    exact ⟨1, 0, by decide, fun k _ =>
      ⟨fun _ => total _ (by unfold ray29; omega), fun _ => total _ (by unfold ray29; omega)⟩⟩
  · rintro ⟨d, L, hd, period⟩
    have fixed (m : ℕ) : ReachesOne (ray29 (a+p*(L+d*m))) ↔ ReachesOne (ray29 (a+p*L)) := by
      induction m with
      | zero => simp only [Nat.mul_zero, Nat.add_zero]
      | succ m ih =>
        have step := period (L+d*m) (by omega)
        simpa only [Nat.mul_succ, ← Nat.add_assoc] using step.trans ih
    apply (goals_iff_monochromatic (a+p*L) (p*d) 0 (Nat.mul_pos hp hd)).mpr
    refine ⟨ReachesOne (ray29 (a+p*L)), fun m _ => ?_⟩
    rw [show a+p*L+p*d*m = a+p*(L+d*m) by ring]
    exact fixed m

theorem goals_iff_eventual_period :
    Goals ↔ ∃ d L : ℕ, 0 < d ∧ ∀ t : ℕ, L ≤ t →
      (ReachesOne (ray29 (t+d)) ↔ ReachesOne (ray29 t)) := by
  simpa only [Nat.one_mul, Nat.zero_add] using goals_iff_eventual_period_on 0 1 (by decide)

/-- A counterexample forces both colors beyond every cutoff on every such AP. -/
theorem both_colors (bad : ¬ Goals) (a p L : ℕ) (hp : 0 < p) :
    (∃ k : ℕ, L ≤ k ∧ ReachesOne (ray29 (a+p*k))) ∧
    (∃ k : ℕ, L ≤ k ∧ ¬ ReachesOne (ray29 (a+p*k))) := by
  classical
  have one : ReachesOne 1 := ⟨0, rfl⟩
  obtain ⟨r, hr, label⟩ := occurs a p L 1 hp (by decide)
  refine ⟨⟨r, hr, label.mp one⟩, ?_⟩
  by_contra! all
  exact bad ((goals_iff_monochromatic a p L hp).mpr
    ⟨True, fun k late => iff_true_intro (all k late)⟩)

end CollatzConjecture.Row314Ray29Monochromatic
