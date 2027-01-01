import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.BlockSurvivalBound

/-! Residues cannot bound the 64-step block sum: every row has a cylinder mate that survives
(part m-b92e1918948c, brief n-a9bd8a5d1a sections 3 and 4).

`T = shortcutStep` (`T(2x) = x`, `T(2x+1) = 3x+2`), `J t x` the number of odd inputs among the
first `t` steps (`RecordInequality.J`), `D t x = 2 J t x - t` (`BlockSurvivalBound.D`). The brief's
block statistic is `F = W^2 - 128` with `W = D 64` at the start of a block of 64 steps.

* `exists_word`: Terras prescription. For every start `b`, every date `σ` and every parity word
  `w`, some `s < 2^ℓ` makes the orbit of `b + 2^σ s` follow `w` on the dates `σ, …, σ+ℓ-1`.
* `cylinder`: the first `σ` parities of `b + 2^σ s` are those of `b`.
* `survivor_lift`: for every `b`, `σ`, `m` some `s < 2^(64 m)` gives `W = 18` on each of the `m`
  blocks of 64 steps that start at the dates `σ, σ+64, …`; the first `σ` parities are unchanged.
* `survivor_sum`: on those blocks `∑ (W^2 - 128) = 196 m`.

So a statement that sees a row only through its residue modulo `2^σ` at the restart cannot give
an upper bound for `∑ F`: the same residue class contains a positive integer whose next `m`
blocks each contribute `+196`. The lift is a genuine orbit of `T`, of a start below
`b + 2^(σ + 64 m)`; what it lacks is the size bound of the brief's restart.

No assertion about either open Collatz step. -/
namespace CollatzConjecture.HartRowLift
open CollatzConjecture CollatzConjecture.RecordInequality CollatzConjecture.BlockSurvivalBound

/-- Adding a multiple of `2^(t+1)` to the start does not change the parity at date `t`. -/
theorem parity_shift (t x u : ℕ) :
    shortcutStep^[t] (x + 2^(t+1) * u) % 2 = shortcutStep^[t] x % 2 := by
  have e : x + 2^(t+1) * u = x + 2^t * (2*u) := by ring
  have f : shortcutSlope t x * (2*u) = 2 * (shortcutSlope t x * u) := by ring
  rw [e, shortcutIterate_add_pow, f]
  exact Nat.add_mul_mod_self_left _ _ _

/-- Adding `2^t` to the start flips the parity at date `t`. -/
theorem parity_flip (t x : ℕ) :
    shortcutStep^[t] (x + 2^t) % 2 ≠ shortcutStep^[t] x % 2 := by
  have h := shortcutIterate_add_pow t x 1
  simp only [mul_one] at h
  obtain ⟨c, hc⟩ := shortcutSlope_odd t x
  rw [h, hc]
  omega

/-- The first `σ` parities of `b + 2^σ s` are those of `b`. -/
theorem cylinder (σ b s i : ℕ) (hi : i < σ) :
    shortcutStep^[i] (b + 2^σ * s) % 2 = shortcutStep^[i] b % 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, σ = i + 1 + d := ⟨σ - i - 1, by omega⟩
  have e : b + 2^(i+1+d) * s = b + 2^(i+1) * (2^d * s) := by ring
  rw [e]
  exact parity_shift i b _

/-- **Terras prescription.** For every start `b`, every date `σ` and every parity word `w`, some
`s < 2^ℓ` makes the orbit of `b + 2^σ s` follow `w` on the dates `σ, …, σ+ℓ-1`. -/
theorem exists_word (σ b : ℕ) (w : ℕ → Prop) [DecidablePred w] : ∀ ℓ : ℕ, ∃ s, s < 2^ℓ ∧
    ∀ i, i < ℓ → shortcutStep^[σ + i] (b + 2^σ * s) % 2 = (if w i then 1 else 0)
  | 0 => ⟨0, by norm_num, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | ℓ + 1 => by
    obtain ⟨s, hs, h⟩ := exists_word σ b w ℓ
    have keep : ∀ i, i < ℓ → shortcutStep^[σ + i] (b + 2^σ * (s + 2^ℓ)) % 2
        = shortcutStep^[σ + i] (b + 2^σ * s) % 2 := by
      intro i hi
      obtain ⟨d, hd⟩ : ∃ d, ℓ = i + 1 + d := ⟨ℓ - i - 1, by omega⟩
      have e : b + 2^σ * (s + 2^ℓ) = (b + 2^σ * s) + 2^(σ+i+1) * 2^d := by
        rw [hd]
        ring
      rw [e]
      exact parity_shift (σ+i) (b + 2^σ * s) (2^d)
    have flip : shortcutStep^[σ + ℓ] (b + 2^σ * (s + 2^ℓ)) % 2
        ≠ shortcutStep^[σ + ℓ] (b + 2^σ * s) % 2 := by
      have e : b + 2^σ * (s + 2^ℓ) = (b + 2^σ * s) + 2^(σ+ℓ) := by ring
      rw [e]
      exact parity_flip (σ+ℓ) (b + 2^σ * s)
    have two : (2:ℕ)^(ℓ+1) = 2^ℓ + 2^ℓ := by ring
    by_cases c : shortcutStep^[σ + ℓ] (b + 2^σ * s) % 2 = (if w ℓ then 1 else 0)
    · refine ⟨s, by omega, fun i hi => ?_⟩
      rcases Nat.lt_or_ge i ℓ with h1 | h1
      · exact h i h1
      · have h2 : i = ℓ := by omega
        rw [h2]
        exact c
    · refine ⟨s + 2^ℓ, by omega, fun i hi => ?_⟩
      rcases Nat.lt_or_ge i ℓ with h1 | h1
      · rw [keep i h1]
        exact h i h1
      · have h2 : i = ℓ := by omega
        rw [h2]
        by_cases hw : w ℓ
        · rw [ite_eq_left hw] at c
          rw [ite_eq_left hw]
          omega
        · rw [ite_eq_right hw] at c
          rw [ite_eq_right hw]
          omega

/-- The survivor word: 41 odd dates, then 23 even dates, in every block of 64. -/
def Survivor (i : ℕ) : Prop := i % 64 < 41

instance : DecidablePred Survivor := fun i => inferInstanceAs (Decidable (i % 64 < 41))

theorem survivor_count : ∑ i ∈ Finset.range 64, (if Survivor i then 1 else 0) = 41 := by
  decide +kernel

/-- **Survivor lift.** Every start `b` and date `σ` have a cylinder mate `b + 2^σ s`, with the
same first `σ` parities, whose `m` blocks of 64 steps from date `σ` on all have `W = 18`. -/
theorem survivor_lift (σ m b : ℕ) : ∃ s, s < 2^(64*m) ∧
    (∀ i, i < σ → shortcutStep^[i] (b + 2^σ * s) % 2 = shortcutStep^[i] b % 2) ∧
    ∀ j, j < m → D 64 (shortcutStep^[σ + 64*j] (b + 2^σ * s)) = 18 := by
  obtain ⟨s, hs, h⟩ := exists_word σ b Survivor (64*m)
  refine ⟨s, hs, fun i hi => cylinder σ b s i hi, fun j hj => ?_⟩
  have hJ : J 64 (shortcutStep^[σ + 64*j] (b + 2^σ * s)) = 41 := by
    unfold J
    refine (Finset.sum_congr rfl fun i hi => ?_).trans survivor_count
    have hi' : i < 64 := Finset.mem_range.mp hi
    have e : i + (σ + 64*j) = σ + (64*j + i) := by ring
    rw [← Function.iterate_add_apply, e, h (64*j+i) (by omega)]
    by_cases hw : Survivor i
    · have hw' : Survivor (64*j+i) := by
        unfold Survivor at hw ⊢
        omega
      rw [ite_eq_left hw, ite_eq_left hw']
    · have hw' : ¬ Survivor (64*j+i) := by
        unfold Survivor at hw ⊢
        omega
      rw [ite_eq_right hw, ite_eq_right hw']
  unfold D
  omega

/-- On the lifted blocks the brief's statistic is `+196` per block. -/
theorem survivor_sum (σ m b : ℕ) : ∃ s, s < 2^(64*m) ∧
    (∀ i, i < σ → shortcutStep^[i] (b + 2^σ * s) % 2 = shortcutStep^[i] b % 2) ∧
    ∑ j ∈ Finset.range m, ((D 64 (shortcutStep^[σ + 64*j] (b + 2^σ * s)))^2 - 128)
      = 196 * (m:ℤ) := by
  obtain ⟨s, hs, hc, hW⟩ := survivor_lift σ m b
  refine ⟨s, hs, hc, ?_⟩
  have e : ∀ j ∈ Finset.range m,
      ((D 64 (shortcutStep^[σ + 64*j] (b + 2^σ * s)))^2 - 128) = (196:ℤ) := by
    intro j hj
    rw [hW j (Finset.mem_range.mp hj)]
    norm_num
  rw [Finset.sum_congr rfl e, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

end CollatzConjecture.HartRowLift
