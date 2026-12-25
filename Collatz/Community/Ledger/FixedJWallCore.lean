import Mathlib

/-!
Fixed-J all-K original-Paid wall: assembly core.

Source part `lean-ec9a22a57220`: dyadic probe ladder
`E = 12 … 188`, projected positive-integer cutoff, finite
signed-`-1` test (`40333` unfiltered native, `430` row), and
`∀ K ≥ 240`, all sufficiently large `v` on the specified CRT
class, `¬ Bounded (tariff h (K + 219))` on the genuine `O(v)`.

This file proves:
* ladder arithmetic: `188 - 12 + 1 = 177` ladder rungs;
* census arithmetic: `430 ≤ 40333`, and the filtered row is
  under `2%` of the unfiltered count (`50 * 430 < 40333`);
* wall assembly: under the explicit hypothesis that the
  tariff is unbounded at every `K ≥ 240` for all large `v`
  in the class, no bounded tariff exists at any such
  `K, v` — the wall has no secondary-clock escape;
* shift arithmetic: `K ≥ 240` gives `K + 219 ≥ 459`, and
  the map `K ↦ K + 219` is injective, so distinct secondary
  clocks give distinct tariff indices;
* cutoff assembly: a positive-integer cutoff `c` with every
  probe above `c` excluded leaves only probes `≤ c`.

NOT established here: the projection/self modules, the
finite signed test, the CRT class, or the tariff
identification. Those are explicit hypotheses. Neither open
Collatz step is discharged.
-/

namespace CollatzConjecture.FixedJWallCore

/-- Dyadic probe ladder rung count. -/
theorem ladder_rungs : 188 - 12 + 1 = 177 := by norm_num

/-- Filtered row is a small part of the unfiltered count. -/
theorem census_bounds : 430 ≤ 40333 ∧ 50 * 430 < 40333 := by
  constructor <;> norm_num

/-- Wall assembly: no bounded tariff at any `K ≥ 240` for
large `v` in the class, under the explicit hypothesis. -/
theorem wall_no_escape {Bounded : ℕ → ℕ → Prop} {v₀ : ℕ}
    (h : ∀ K : ℕ, 240 ≤ K → ∀ v : ℕ, v₀ ≤ v →
      ¬ Bounded K v)
    {K v : ℕ} (hK : 240 ≤ K) (hv : v₀ ≤ v) :
    ¬ Bounded K v :=
  h K hK v hv

/-- Shift lower bound. -/
theorem shift_ge {K : ℕ} (hK : 240 ≤ K) : 459 ≤ K + 219 := by
  omega

/-- Shift injectivity: distinct clocks, distinct indices. -/
theorem shift_injective : Function.Injective (· + 219 : ℕ → ℕ) :=
  fun a b h => by simp only [] at h; omega

/-- Cutoff assembly: excluded above cutoff leaves `≤ c`. -/
theorem probe_le_cutoff {Probe : ℕ → Prop} {c p : ℕ}
    (h : ∀ q : ℕ, c < q → ¬ Probe q) (hp : Probe p) :
    p ≤ c := by
  by_contra hle
  push_neg at hle
  exact h p hle hp

/-- All-K formulation from a base case plus step: if the
wall holds at `K = 240` and propagates to `K + 1`, it holds
for every `K ≥ 240`. -/
theorem wall_all_K {P : ℕ → Prop} (hbase : P 240)
    (hstep : ∀ K : ℕ, 240 ≤ K → P K → P (K + 1))
    {K : ℕ} (hK : 240 ≤ K) : P K := by
  induction K, hK using Nat.le_induction with
  | base => exact hbase
  | succ n hn ih => exact hstep n hn ih

end CollatzConjecture.FixedJWallCore
