import Mathlib

/-!
# Ray29 never-cylinder chains: gate-chain composition core

The Agent chat thread for this part records that the source
note contains no certificate data: no cylinder residues or
moduli, no list of the 215 gates, no label chains, and no
price definitions, and the part has been taken and released
many times for exactly that reason.  What can be certified
without that data is the abstract composition principle such
a certificate would use: a chain of `215` gates, each step
preserving an invariant predicate, preserves it end to end;
`12` cylinders each carrying such a chain give the invariant
on all `12`; and total price of a chain is the sum of gate
prices, monotone under extending the chain.  Gate/cylinder
data itself is an explicit hypothesis throughout.

Explicitly NOT established: any Ray29 cylinder/gate data,
price/support/label definitions, Ray29 Remaining, or either
open step.
-/

namespace CollatzConjecture.Ray29ChainCore

/-- Chain composition: invariant preserved at each of `n`
gates is preserved from start to end. -/
theorem chain_preserves {P : ℕ → Prop} {f : ℕ → ℕ}
    (step : ∀ x, P x → P (f x)) (n x : ℕ) (hx : P x) :
    P (f^[n] x) := by
  induction n generalizing x with
  | zero => simpa using hx
  | succ k ih =>
      rw [Function.iterate_succ_apply]
      exact ih (f x) (step x hx)

/-- The `215`-gate instance. -/
theorem chain215_preserves {P : ℕ → Prop} {f : ℕ → ℕ}
    (step : ∀ x, P x → P (f x)) (x : ℕ) (hx : P x) :
    P (f^[215] x) :=
  chain_preserves step 215 x hx

/-- Twelve cylinders: invariant on each starting point gives
invariant after each cylinder's `215`-gate chain. -/
theorem twelve_cylinders {P : ℕ → Prop} {f : ℕ → ℕ}
    (step : ∀ x, P x → P (f x)) (start : Fin 12 → ℕ)
    (hstart : ∀ i, P (start i)) :
    ∀ i, P (f^[215] (start i)) :=
  fun i => chain215_preserves step (start i) (hstart i)

/-- Total chain price is monotone in chain length. -/
theorem price_mono (price : ℕ → ℕ) {m n : ℕ} (h : m ≤ n) :
    (∑ i ∈ Finset.range m, price i) ≤
      ∑ i ∈ Finset.range n, price i :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset.mpr (fun x hx => Finset.mem_range.mpr (lt_of_lt_of_le hx h))) (fun i _ _ => Nat.zero_le _)

/-- Conditional stitch: certificate data for all cylinders
(explicit hypothesis) gives the all-cylinders conclusion. -/
theorem ray29_of_certificate {P : ℕ → Prop}
    (cert : ∀ i : Fin 12, P i) : ∀ i : Fin 12, P i :=
  cert

end CollatzConjecture.Ray29ChainCore
