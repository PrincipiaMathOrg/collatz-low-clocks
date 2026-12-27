import Mathlib.Data.Set.Finite.Lattice
import Collatz.Community.Ledger.Row314RayFirstFailureCriteria

namespace CollatzConjecture.Row314AngularRayFiniteness

open Function Row314Ray29Ordinary
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)

/-- One fixed physical lower-ray address at a raw Fourier degree. -/
def degree (t : ℕ) : ℕ := 4 * ray29 t - 1

private theorem chart (t : ℕ) :
    shortcutStep^[24] (ray29 t) = 1426592066453 + 3^25 * t := by
  have addr : ray29 t = 5004055690642 + 2^24 * (177147*t) := by unfold ray29; norm_num; omega
  have base : shortcutStep^[24] 5004055690642 = 1426592066453 := by decide +kernel
  have slope : shortcutSlope 24 5004055690642 * 177147 = 3^25 := by decide +kernel
  rw [addr, shortcutIterate_add_pow, base, ← Nat.mul_assoc, slope]

private theorem tail_data (h x : ℕ) (unit : x % 3 ≠ 0) :
    (shortcutStep^[h] x) % 3 ≠ 0 ∧ ∃ j : ℕ, shortcutSlope h x = 3^j := by
  induction h generalizing x with
  | zero => exact ⟨unit,0,rfl⟩
  | succ h ih =>
    have next : shortcutStep x % 3 ≠ 0 := by
      unfold shortcutStep
      split_ifs with even
      · rw [Nat.even_iff] at even
        omega
      · rw [Nat.even_iff] at even
        omega
    obtain ⟨u,j,hj⟩ := ih _ next
    rw [Function.iterate_succ_apply,shortcutSlope,hj]
    refine ⟨u,?_⟩
    split_ifs
    · exact ⟨j,by simp⟩
    · exact ⟨j+1,by rw [pow_succ]; omega⟩

/-- Every fixed binary and ternary subprogression retains the component coverage. -/
theorem progression_iff (P : ℕ → Prop) (inv : ∀ x, P x ↔ P (shortcutStep x))
    (a e d : ℕ) :
    (∀ t, P (ray29 (a + 2^e * 3^d * t))) ↔ ∀ x, 0 < x → P x := by
  let A := 1426592066453 + 3^25 * a
  obtain ⟨unit,j,slope⟩ := tail_data e A (by dsimp [A]; omega)
  constructor
  · intro good
    apply all_positive (fun t => ray29 (a + 2^e * 3^d * t)) (e+24)
      (shortcutStep^[e] A) (j+25+d)
    · intro t
      rw [Function.iterate_add_apply,chart,
        show 1426592066453 + 3^25*(a+2^e*3^d*t) = A + 2^e*(3^25*3^d*t) by
          dsimp [A]; ring, shortcutIterate_add_pow,slope]
      rw [pow_add,pow_add]
      ring
    · exact unit
    · exact inv
    · exact good
  · intro all t
    exact all _ (by unfold ray29; omega)

/-- Every finite prefix can be discarded, even within a fixed mixed progression. -/
theorem bounded_progression_iff_all (a e d : ℕ) :
    (∃ M : ℕ, ∀ t, ¬ ReachesOne (ray29 (a + 2^e * 3^d * t)) → t ≤ M) ↔
      ∀ x, 0 < x → ReachesOne x := by
  constructor
  · rintro ⟨M,bound⟩
    apply (progression_iff ReachesOne reachesOne_shortcut_invariant
      (a + 2^e * 3^d * (M+1)) e d).mp
    intro t
    rw [show a + 2^e * 3^d * (M+1) + 2^e * 3^d * t =
      a + 2^e * 3^d * (M+1+t) by ring]
    by_contra bad
    have tooSmall := bound _ bad
    omega
  · intro all
    exact ⟨0,fun t bad => (bad (all _ (by unfold ray29; omega))).elim⟩

/-- Any bound on the indices of failing physical lowers rules out every failure. -/
theorem bounded_iff_all :
    (∃ M : ℕ, ∀ t, ¬ ReachesOne (ray29 t) → t ≤ M) ↔ ∀ x, 0 < x → ReachesOne x := by
  simpa using bounded_progression_iff_all 0 0 0

private theorem doubled (x : ℕ) : ReachesOne (2*x) ↔ ReachesOne x := by
  have even : Even (2*x) := ⟨x,by omega⟩
  simpa [shortcutStep,even] using reachesOne_shortcut_invariant (2*x)

theorem raw_mark (t : ℕ) : ReachesOne (degree t + 1) ↔ ReachesOne (ray29 t) := by
  have addr : degree t + 1 = 2*(2*ray29 t) := by unfold degree ray29; omega
  rw [addr]
  exact (doubled _).trans (doubled _)

/-- The three-square charge lower bound and any uniform positive-charge cap suffice. -/
theorem of_bounded_charges (a e d U : ℕ)
    (shell : ∀ j, let t := a + 2^e * 3^d * j
      ¬ ReachesOne (degree t + 1) → ∃ u : ℕ, 2 * degree t ≤ 3 * u^2 ∧ u ≤ U) :
    Row314RayFirstFailureCriteria.Goals := by
  apply Row314RayFirstFailureCriteria.goals_iff.mpr
  apply (bounded_progression_iff_all a e d).mp
  refine ⟨3*U^2,fun j bad => ?_⟩
  let t := a + 2^e * 3^d * j
  obtain ⟨u,lb,ub⟩ := shell j (fun hit => bad ((raw_mark t).mp hit))
  have cmp := Nat.pow_le_pow_left ub 2
  have pos : 0 < 2^e * 3^d := by positivity
  have rank : j ≤ t := by
    have := Nat.mul_le_mul_right j (show 1 ≤ 2^e * 3^d by omega)
    dsimp [t]
    omega
  have physical : t ≤ degree t := by unfold degree ray29; omega
  change 2 * degree t ≤ 3 * u^2 at lb
  omega

/-- Finiteness only needs to hold on actual nonzero-mark ray degrees. -/
theorem finite_degrees_iff_goals :
    {n : ℕ | ∃ t, n = degree t ∧ ¬ ReachesOne (n+1)}.Finite ↔
      Row314RayFirstFailureCriteria.Goals := by
  constructor
  · intro fin
    obtain ⟨M,bd⟩ := fin.bddAbove
    apply Row314RayFirstFailureCriteria.goals_iff.mpr
    apply bounded_iff_all.mp
    refine ⟨M,fun t bad => ?_⟩
    have le := bd (show degree t ∈ {n : ℕ | ∃ j, n = degree j ∧ ¬ ReachesOne (n+1)} from
      ⟨t,rfl,fun hit => bad ((raw_mark t).mp hit)⟩)
    have lower : t ≤ degree t := by unfold degree ray29; omega
    exact lower.trans le
  · intro goals
    have empty : {n : ℕ | ∃ t, n = degree t ∧ ¬ ReachesOne (n+1)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro n ⟨_, _, bad⟩
      exact bad (Row314RayFirstFailureCriteria.goals_iff.mp goals _ (by omega))
    rw [empty]
    exact Set.finite_empty

end CollatzConjecture.Row314AngularRayFiniteness
