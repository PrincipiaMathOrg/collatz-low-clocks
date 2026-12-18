import Collatz.Community.Ledger.Row314FundedBasin
import Collatz.Community.Ledger.Row314PrepaidRank

/-! # Certificates as door chains, and the minimax door budget

For any price `W` (in particular `old`):

* `cert_iff_path`: `Row314PrepaidRank.Certificate W x ↔ Path W x x (9x - 1)`;
  a `Path` is a finite chain of `Meets` steps and affordable doors
  `d ↔ 9d - 1` with `W d` below the budget (`Row314FundedBasin.Path`).
* `path_mono`: affordability of the door chain is monotone in the budget.
* `tau W x`: the least budget admitting a door chain from `x` to `9x - 1`
  (`none` when there is none); `path_iff_tau`: a chain exists at budget `k`
  exactly when `tau W x = some t` with `t ≤ k`, so `tau` is the minimax of
  `max (W d + 1)` over door chains.
* `cert_iff_tau`: `Certificate W x ↔ ∃ t, tau W x = some t ∧ t ≤ x`.

The door obstruction on the R249 classes and the complement stay unproved.
-/

namespace CollatzConjecture.DoorChainThreshold

open Row314FundedBasin (Path)

theorem cert_iff_path (W : ℕ → ℕ) (x : ℕ) :
    Row314PrepaidRank.Certificate W x ↔ Path W x x (9 * x - 1) :=
  Row314FundedBasin.supports_iff_path W x x

theorem path_mono {W : ℕ → ℕ} {x i j : ℕ} (path : Path W i x (9 * x - 1)) (up : i ≤ j) :
    Path W j x (9 * x - 1) :=
  (Row314FundedBasin.supports_iff_path W x j).mp
    (Row314CertifiedBudgetRank.mono ((Row314FundedBasin.supports_iff_path W x i).mpr path) up)

open Classical in
/-- The least budget admitting a door chain from `x` to `9x - 1`. -/
noncomputable def tau (W : ℕ → ℕ) (x : ℕ) : Option ℕ :=
  if h : ∃ k, Path W k x (9 * x - 1) then some (Nat.find h) else none

theorem path_iff_tau (W : ℕ → ℕ) (x k : ℕ) :
    Path W k x (9 * x - 1) ↔ ∃ t, tau W x = some t ∧ t ≤ k := by
  classical
  unfold tau
  constructor
  · intro path
    have h : ∃ k, Path W k x (9 * x - 1) := ⟨k, path⟩
    exact ⟨Nat.find h, by rw [dite_eq_left_of_eq_true (eq_true h)], Nat.find_min' h path⟩
  · rintro ⟨t, ht, le⟩
    split_ifs at ht with h
    · cases ht
      exact path_mono (Nat.find_spec h) le

theorem tau_least {W : ℕ → ℕ} {x t : ℕ} (ht : tau W x = some t) :
    Path W t x (9 * x - 1) ∧ ∀ k < t, ¬ Path W k x (9 * x - 1) := by
  refine ⟨(path_iff_tau W x t).mpr ⟨t, ht, le_rfl⟩, fun k lt path => ?_⟩
  obtain ⟨t', ht', le⟩ := (path_iff_tau W x k).mp path
  rw [ht] at ht'
  cases ht'
  omega

theorem cert_iff_tau (W : ℕ → ℕ) (x : ℕ) :
    Row314PrepaidRank.Certificate W x ↔ ∃ t, tau W x = some t ∧ t ≤ x :=
  (cert_iff_path W x).trans (path_iff_tau W x x)

end CollatzConjecture.DoorChainThreshold
