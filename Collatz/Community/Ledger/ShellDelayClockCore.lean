import Mathlib

/- J=199 shell delay, staged abstract core
(part lean-7050ba86ff7a).

Delay bookkeeping: for a set `S` of Bounded-witness clocks,
"no witness at any `H <= K + 219`" is equivalent to "every
witness clock exceeds `K + 219`", i.e. the minimum Bounded
clock (when one exists) is `> K + 219`.  For `K >= 240` the
delay bound is at least 459 and grows without bound in `K`, so
no fixed clock bound `H₀` can serve for all shells: taking
`K > H₀` defeats it.  Delay is monotone in `K`.

NOT established here: the shell equations, genuinely Paid
buyers in the tail, WalletBoundedPaid.Bounded/exhaust
instantiation, and any transfer to noDivergentOrbit /
noNontrivialCycle.  Collatz is not proved. -/

namespace CollatzConjecture.ShellDelayClockCore

/-- No Bounded witness at any clock `H <= K + 219`. -/
def Delayed (S : Set ℕ) (K : ℕ) : Prop :=
  ∀ H ∈ S, K + 219 < H

theorem delayed_iff_no_witness_le (S : Set ℕ) (K : ℕ) :
    Delayed S K ↔ ∀ H ≤ K + 219, H ∉ S := by
  constructor
  · intro h H hH hmem
    exact absurd (h H hmem) (by omega)
  · intro h H hmem
    by_contra hle
    exact h H (by omega) hmem

/-- If a witness exists, the least witness clock exceeds
`K + 219`. -/
theorem least_witness_gt {S : Set ℕ} {K : ℕ} (h : Delayed S K)
    (hne : S.Nonempty) :
    ∃ H ∈ S, (∀ H' ∈ S, H ≤ H') ∧ K + 219 < H := by
  classical
  exact ⟨Nat.find hne, Nat.find_spec hne,
    fun H' hH' => Nat.find_min' hne hH', h _ (Nat.find_spec hne)⟩

/-- For `K >= 240` the delay exceeds 458. -/
theorem delay_floor {S : Set ℕ} {K : ℕ} (hK : 240 ≤ K)
    (h : Delayed S K) : ∀ H ∈ S, 459 ≤ H := by
  intro H hmem
  have := h H hmem
  omega

/-- Delay is monotone: a larger `K` gives a stronger statement,
so delay at `K'` implies delay at every `K <= K'`. -/
theorem delayed_mono {S : Set ℕ} {K K' : ℕ} (hle : K ≤ K')
    (h : Delayed S K') : Delayed S K := by
  intro H hmem
  have := h H hmem
  omega

/-- Obstruction: no fixed clock bound works for all `K`.  If
every shell `K >= 240` is delayed and has a witness, witness
clocks are unbounded. -/
theorem witness_clocks_unbounded {S : ℕ → Set ℕ}
    (hdelay : ∀ K ≥ 240, Delayed (S K) K)
    (hne : ∀ K ≥ 240, (S K).Nonempty) :
    ∀ H₀, ∃ K ≥ 240, ∃ H ∈ S K, H₀ < H := by
  intro H₀
  refine ⟨max 240 H₀, le_max_left _ _, ?_⟩
  obtain ⟨H, hH⟩ := hne _ (le_max_left _ _)
  refine ⟨H, hH, ?_⟩
  have h := hdelay _ (le_max_left _ _) H hH
  have h2 : H₀ ≤ max 240 H₀ := le_max_right _ _
  omega

/-- Contrapositive form: a witness at clock `H` bounds
`K < H - 219`, so small clocks only occur on small shells. -/
theorem shell_bound_of_witness {S : Set ℕ} {K H : ℕ}
    (h : Delayed S K) (hmem : H ∈ S) : K + 220 ≤ H := by
  have := h H hmem
  omega

/-- The delay bound itself is unbounded in `K`. -/
theorem delay_bound_unbounded : ∀ B, ∃ K ≥ 240, B < K + 219 := by
  intro B
  exact ⟨max 240 B, le_max_left _ _, by
    have : B ≤ max 240 B := le_max_right _ _
    omega⟩

end CollatzConjecture.ShellDelayClockCore
