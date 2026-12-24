import Collatz.Community.Ledger.AffineCriterion

/-!
# A single ternary period, or one one-way power tail, gives both open steps

For every `s`, if the label `ReachesOne` agrees on `1 + 3^(s+4) n` and `1 + 3^s n` for every
`n`, then `NoNontrivialCycle ∧ NoDivergentOrbit` (`open_steps_of_period`). The hypothesis is
`PowerRayUniversal.Period ReachesOne s` (`Collatz/Ledger/PowerRayUniversal.lean`) with its two
definitions `Period` and `Pair` unfolded, so a caller holding `Period ReachesOne s` passes it
directly. The import closure of `PowerRayUniversal` (the whole power-window chain) is not
imported here, to keep this file cheap to build.

More generally, for any two distinct exponents `j ≠ k` and any cutoff `N₀`, the one-way tail
implication `∀ n ≥ N₀, ReachesOne (1 + 3^j n) → ReachesOne (1 + 3^k n)` implies both open
steps (`open_steps_of_power_tail`), in either orientation, and is equivalent to them
(`power_tail_iff`).

The proof applies Hart's affine criterion `AffineCriterion.collatz_of_nat_affine_one_way`
(`n-e3606f461d`) to the odd-slope forms `3^j n + 1` and `3^k n + 1`. Odd-slope forms are their
own normalizations (`AffineForm.norm_of_odd`), and the two slopes differ, so the
normalizations differ (`norm_ne`).

Relation to the core ledger. The conclusion for `Period` was proved earlier by a different
route, the ray-specific summability argument `CollatzConjecture.PowerHart.from_period`
(`Collatz/Ledger/PowerHartRay.lean`), which also has one-way tails for consecutive exponents
(`PowerHart.up_tail`, `PowerHart.down_tail`). New here is the one-way tail criterion for every
pair of distinct exponents. Either theorem gives, in one line, that under
`Period ReachesOne s` no `PowerRayTernary.Return ReachesOne s x k` exists:
`(PowerRayTernary.low_iff h).mp (from_period h)`. So excluding returns at a fixed `s` (the
s = 5, 6, 7 template covers) is not a link toward the open steps: the only open input is the
period hypothesis itself, which is equivalent to both open steps for every `s` (`period_iff`).

No open step is proved here.
-/

namespace CollatzConjecture.PeriodAffineBypass

/-- The odd-slope forms `3^j n + 1` and `3^k n + 1` have distinct odd-slope
normalizations whenever `j ≠ k`. -/
theorem norm_ne {j k : ℕ} (hjk : j ≠ k) :
    (AffineCriterion.AffineForm.mk (3 ^ j) ((1 : ℕ) : ℤ) (by positivity)).norm ≠
      (AffineCriterion.AffineForm.mk (3 ^ k) ((1 : ℕ) : ℤ) (by positivity)).norm := by
  have odd : ∀ i : ℕ, 3 ^ i % 2 = 1 := fun _ => Nat.odd_iff.mp (Odd.pow ⟨1, rfl⟩)
  rw [AffineCriterion.AffineForm.norm_of_odd (odd j),
    AffineCriterion.AffineForm.norm_of_odd (odd k)]
  intro h
  have ha : 3 ^ j = 3 ^ k := congrArg AffineCriterion.AffineForm.a h
  exact hjk (Nat.pow_right_injective (by norm_num) ha)

/-- **One-way power-tail criterion.** For distinct exponents `j ≠ k` and any cutoff
`N₀`, the one-way tail implication from the ray `1 + 3^j n` to the ray `1 + 3^k n`
implies both open steps. -/
theorem open_steps_of_power_tail {j k : ℕ} (hjk : j ≠ k) (N₀ : ℕ)
    (h : ∀ n ≥ N₀, ReachesOne (1 + 3 ^ j * n) → ReachesOne (1 + 3 ^ k * n)) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  refine AffineCriterion.collatz_of_nat_affine_one_way (a := 3 ^ j) (c := 3 ^ k)
    (by positivity) (by positivity) 1 1 (norm_ne hjk) N₀ ?_
  intro n hn hp
  have hp' : ReachesOne (1 + 3 ^ j * n) := by
    rw [Nat.add_comm]
    exact hp
  rw [Nat.add_comm]
  exact h n hn hp'

/-- The part's tail form: `1 + 3^(s+4) n` to `1 + 3^s n` on a tail. -/
theorem open_steps_of_tail (s N₀ : ℕ)
    (h : ∀ n ≥ N₀, ReachesOne (1 + 3 ^ (s + 4) * n) → ReachesOne (1 + 3 ^ s * n)) :
    NoNontrivialCycle ∧ NoDivergentOrbit :=
  open_steps_of_power_tail (by omega) N₀ h

/-- The opposite orientation: `1 + 3^s n` to `1 + 3^(s+4) n` on a tail. -/
theorem open_steps_of_tail_up (s N₀ : ℕ)
    (h : ∀ n ≥ N₀, ReachesOne (1 + 3 ^ s * n) → ReachesOne (1 + 3 ^ (s + 4) * n)) :
    NoNontrivialCycle ∧ NoDivergentOrbit :=
  open_steps_of_power_tail (by omega) N₀ h

/-- **Target.** One ternary period implies both open steps. The hypothesis is
`PowerRayUniversal.Period ReachesOne s` with `Period` and `Pair` unfolded. -/
theorem open_steps_of_period (s : ℕ)
    (h : ∀ n, ReachesOne (1 + 3 ^ (s + 4) * n) ↔ ReachesOne (1 + 3 ^ s * n)) :
    NoNontrivialCycle ∧ NoDivergentOrbit :=
  open_steps_of_tail s 0 fun n _ => (h n).mp

/-- Both open steps give every implication between positive power rays. -/
theorem power_tail_of_open_steps (hc : NoNontrivialCycle ∧ NoDivergentOrbit) (j k n : ℕ) :
    ReachesOne (1 + 3 ^ j * n) → ReachesOne (1 + 3 ^ k * n) :=
  fun _ => collatz_of_open_steps hc.1 hc.2 _ (by positivity)

/-- For distinct exponents, each one-way power tail is equivalent to both open steps. -/
theorem power_tail_iff {j k : ℕ} (hjk : j ≠ k) (N₀ : ℕ) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∀ n ≥ N₀, ReachesOne (1 + 3 ^ j * n) → ReachesOne (1 + 3 ^ k * n) :=
  ⟨fun hc n _ => power_tail_of_open_steps hc j k n, open_steps_of_power_tail hjk N₀⟩

/-- For every `s`, the (unfolded) period hypothesis is equivalent to both open steps. -/
theorem period_iff (s : ℕ) :
    (∀ n, ReachesOne (1 + 3 ^ (s + 4) * n) ↔ ReachesOne (1 + 3 ^ s * n)) ↔
      NoNontrivialCycle ∧ NoDivergentOrbit :=
  ⟨open_steps_of_period s, fun hc n =>
    ⟨power_tail_of_open_steps hc _ _ n, power_tail_of_open_steps hc _ _ n⟩⟩

#print axioms norm_ne
#print axioms open_steps_of_power_tail
#print axioms open_steps_of_tail
#print axioms open_steps_of_tail_up
#print axioms open_steps_of_period
#print axioms power_tail_of_open_steps
#print axioms power_tail_iff
#print axioms period_iff

end CollatzConjecture.PeriodAffineBypass
