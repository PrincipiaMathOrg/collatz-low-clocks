import Mathlib.Tactic

/-!
# Port restriction lemma (abstract form)

Part `lean-17db20726540`.  Restriction of a matched-link chain
to a subfamily preserves matching; induction on chain length
with `D ≥ 10` recorded.
-/

namespace CollatzConjecture.PortRestriction

/-- Matched links: each link's port agrees with the next. -/
def Matched (portIn portOut : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ i, i + 1 < n → portOut i = portIn (i + 1)

/-- Restriction to first `t` links preserves matching. -/
theorem matched_restrict {portIn portOut : ℕ → ℕ} {n t : ℕ}
    (h : Matched portIn portOut n) (ht : t ≤ n) :
    Matched portIn portOut t :=
  fun i hi => h i (by omega)

/-- Induction principle: property of chains closed under
restriction step holds for all lengths `≥ 10` given base. -/
theorem chain_induction {P : ℕ → Prop} (hbase : P 10)
    (hstep : ∀ n, 10 ≤ n → P n → P (n + 1)) :
    ∀ n, 10 ≤ n → P n := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = 10 + k := ⟨n - 10, by omega⟩
  induction k with
  | zero => simpa using hbase
  | succ k ih =>
    have h10 : 10 ≤ 10 + k := by omega
    have h := hstep (10 + k) h10 (ih h10)
    have heq : 10 + (k + 1) = 10 + k + 1 := by omega
    rw [heq]
    exact h

/-- Restriction preserves a link property pointwise. -/
theorem restrict_forall {Q : ℕ → Prop} {n t : ℕ}
    (h : ∀ i, i < n → Q i) (ht : t ≤ n) :
    ∀ i, i < t → Q i :=
  fun i hi => h i (by omega)

#print axioms matched_restrict
#print axioms chain_induction

end CollatzConjecture.PortRestriction
