import Collatz.Community.Ledger.OneFamilySimultaneousUnitDescent
import Collatz.Community.Ledger.OneFamilySparseRecordResidual

namespace CollatzConjecture.OneFamilySparseRecordGap

open OneFamilyComponentMinimum (ComponentMin)
open OneFamilySparsePrefixRecord (face record_death)
open OneFamilySparseRecordResidual (Record)

/-- There are closed intervals of any prescribed length, above any specified
threshold, containing no ordinary component minimum. -/
theorem gap (K A : ℕ) :
    ∃ L : ℕ, A < L ∧ ∀ n, L ≤ n → n ≤ L + K → ¬ ComponentMin n := by
  let rays := (List.range (K + 1)).map (fun i => (i, (1 : ℕ)))
  have positive : ∀ p ∈ rays, 0 < p.2 := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    exact Nat.zero_lt_one
  obtain ⟨r, E, descent⟩ :=
    OneFamilySimultaneousUnitDescent.simultaneous_unit_descent rays positive
  let x := r + 3 ^ E * (A + 2)
  have pad : A + 2 ≤ x := by
    have unit : 0 < (3 : ℕ) ^ E := by positivity
    have bound := Nat.mul_le_mul_right (A + 2) (Nat.succ_le_of_lt unit)
    dsimp [x]
    omega
  refine ⟨2*x, by omega, ?_⟩
  intro n lo hi minim
  by_cases even : n % 2 = 0
  · have step : shortcutStep n = n / 2 := by
      rw [OneFamilyRetainedSource.step_eq, ite_eq_left even]
    have join : OneFamilyComponentMinimum.Joined n (n / 2) := ⟨1, 0, step⟩
    have le := minim (n / 2) (by omega) join
    omega
  · let i := (n - 2*x) / 2
    have ir : i ∈ List.range (K + 1) := List.mem_range.mpr (by dsimp [i]; omega)
    have mem : (i, 1) ∈ rays := List.mem_map.mpr ⟨i, ir, rfl⟩
    have eqn : 2*(i + 1*x) + 1 = n := by dsimp [i]; omega
    have witness := descent (A + 2) (i, 1) mem
    change ∃ w j k : ℕ, 0 < w ∧ w < 2*(i + 1*x) + 1 ∧ w%3 ≠ 0 ∧
      shortcutStep^[j] (2*(i + 1*x) + 1) = shortcutStep^[k] w at witness
    rw [eqn] at witness
    obtain ⟨w, j, k, pos, lt, _, eq⟩ := witness
    exact Nat.not_lt_of_ge (minim w pos ⟨j, k, eq⟩) lt

/-- Distinct increasing record faces belong to distinct ordinary components. -/
theorem increasing_not_joined {b c : ℕ} (rb : Record b) (rc : Record c)
    (inc : face b < face c) : ¬ OneFamilyComponentMinimum.Joined (face c) (face b) := by
  have min := OneFamilySparseActiveSection.ordinary_min (record_death rc.1 rc.2)
  exact fun j => Nat.not_lt_of_ge (min.2 (face b) rb.1 j) inc

/-- If every record above U grows to another record within K, no record exceeds U. -/
theorem bounded_return (U K : ℕ)
    (advance : ∀ b, Record b → U < face b →
      ∃ c, Record c ∧ face b < face c ∧ face c ≤ face b + K) :
    ∀ b, Record b → face b ≤ U := by
  intro b recb
  by_contra! large
  obtain ⟨L, above, missing⟩ := gap K (face b)
  have blocked : ∀ d : ℕ, ∀ a, Record a → U < face a → face a < L →
      L - face a = d → False := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro a recA high low dist
      obtain ⟨c, recC, inc, bound⟩ := advance a recA high
      by_cases reaches : L ≤ face c
      · have min := OneFamilySparseActiveSection.ordinary_min (record_death recC.1 recC.2)
        exact missing (face c) reaches (by omega) min.2
      · exact ih (L - face c) (by omega) c recC (by omega) (by omega) rfl
  exact blocked _ b recb large above rfl

/-- A bounded-return rule and convergence on the initial interval suffice for the
original Sparse residual callback and ordinary Collatz convergence. -/
theorem original (U K : ℕ)
    (advance : ∀ b, Record b → U < face b →
      ∃ c, Record c ∧ face b < face c ∧ face c ≤ face b + K)
    (small : ∀ n, 0 < n → n ≤ U → ReachesOne n) :
    OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4 ∧
      ∀ n, 0 < n → ReachesOne n :=
  OneFamilySparseRecordResidual.bounded U (bounded_return U K advance) small

#print axioms gap
#print axioms increasing_not_joined
#print axioms bounded_return
#print axioms original

end CollatzConjecture.OneFamilySparseRecordGap
