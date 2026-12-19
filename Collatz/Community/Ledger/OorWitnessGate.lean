import Mathlib.Tactic

/-! Funded affine gate classification at the oorWitness buyer
`B = 154 + 144j` under the sparse tariff `V(c) = c` if `c ∈ S`, else
`1769481 * c`, where `S c → c % 144 = 10` (part lean-968d0df86a56).

`S` is an explicit predicate hypothesis: no property of the exact
computed `S` (in particular the `H = 3,5,8` witnesses that `B - 144 ∉ S`)
is assumed here.  Fundedness `V(c) < B` is written out as the disjunction
below, which is exactly its unfolding. -/

namespace CollatzConjecture.OorWitnessGate

/-- `V(c) < B` unfolded for `c = p + q*j`, `B = 154 + 144*j`. -/
def Funded (S : ℕ → Prop) (p q j : ℕ) : Prop :=
  (S (p + q * j) ∧ p + q * j < 154 + 144 * j) ∨
    (¬ S (p + q * j) ∧ 1769481 * (p + q * j) < 154 + 144 * j)

/-- A gate funded for all large `j` is forced to be `c = 10 + 144*j = B - 144`,
and `S` holds on it eventually.  The slope bound used is exactly `q ≤ 144`,
forced by `c < B` for large `j`; combined with `q % 144 = 0` and `q ≥ 9`
this gives `q = 144`, and then `p % 144 = 10` with `p < 154` gives `p = 10`.
No descent-component slope hypothesis is needed. -/
theorem funded_gate_eq {S : ℕ → Prop} {p q J : ℕ}
    (hq : 9 ≤ q) (hq9 : q % 9 = 0) (hp9 : p % 9 = 1)
    (hS : ∀ c, S c → c % 144 = 10)
    (funded : ∀ j, J ≤ j → Funded S p q j) :
    p = 10 ∧ q = 144 ∧ ∀ j, max J 1 ≤ j → S (10 + 144 * j) := by
  -- For j ≥ 1 the non-S branch is impossible: M*(p+q*j) ≥ M*9*j > B.
  have hbranch : ∀ j, max J 1 ≤ j →
      S (p + q * j) ∧ p + q * j < 154 + 144 * j := by
    intro j hj
    rcases funded j (le_trans (le_max_left J 1) hj) with h | h
    · exact h
    · exfalso
      have hj1 : 1 ≤ j := le_trans (le_max_right J 1) hj
      have h1 : 9 * j ≤ q * j := Nat.mul_le_mul_right j hq
      have h2 : 1769481 * (9 * j) ≤ 1769481 * (p + q * j) := by
        apply Nat.mul_le_mul_left
        omega
      omega
  -- Congruence at two consecutive large j forces q % 144 = 0, p % 144 = 10.
  set j0 := max J 1 with hj0
  have hc0 := hS _ (hbranch j0 (le_refl _)).1
  have hc1 := hS _ (hbranch (j0 + 1) (by omega)).1
  have hq144 : q % 144 = 0 := by
    have e : p + q * (j0 + 1) = (p + q * j0) + q := by ring
    omega
  have hp144 : p % 144 = 10 := by
    have hqj : (q * j0) % 144 = 0 := by
      rw [Nat.mul_mod, hq144]; simp
    omega
  -- c < B at a large j forces q ≤ 144.
  have hqle : q ≤ 144 := by
    by_contra hgt
    push_neg at hgt
    set j1 := max J 1 + 155 with hj1
    have hlt := (hbranch j1 (by omega)).2
    have h1 : 145 * j1 ≤ q * j1 := Nat.mul_le_mul_right j1 hgt
    omega
  have hqeq : q = 144 := by omega
  -- Then p < 154 from c < B, so p = 10.
  have hpeq : p = 10 := by
    have hlt := (hbranch j0 (le_refl _)).2
    rw [hqeq] at hlt
    omega
  refine ⟨hpeq, hqeq, ?_⟩
  intro j hj
  have h := (hbranch j hj).1
  rw [hpeq, hqeq] at h
  exact h

/-- If the forced candidate `B - 144 = 10 + 144*j` is eventually outside
`S` (the exact-`S` input, e.g. the computed `H = 3,5,8` witnesses, enters
only through this hypothesis), then no affine gate with `q ≥ 9`,
`q % 9 = 0`, `p % 9 = 1` is funded for all large `j`: any alternative
descent at this buyer must be gate-free. -/
theorem no_funded_gate {S : ℕ → Prop} {p q J : ℕ}
    (hq : 9 ≤ q) (hq9 : q % 9 = 0) (hp9 : p % 9 = 1)
    (hS : ∀ c, S c → c % 144 = 10)
    (hnot : ∀ j, max J 1 ≤ j → ¬ S (10 + 144 * j))
    (funded : ∀ j, J ≤ j → Funded S p q j) : False := by
  obtain ⟨-, -, hSev⟩ := funded_gate_eq hq hq9 hp9 hS funded
  exact hnot (max J 1) (le_refl _) (hSev (max J 1) (le_refl _))

/-- The candidate itself is unfunded at every `j` where it lies outside
`S`: `1769481 * (10 + 144*j) ≥ 154 + 144*j` always. -/
theorem candidate_unfunded_of_not_S {S : ℕ → Prop} {j : ℕ}
    (hnot : ¬ S (10 + 144 * j)) : ¬ Funded S 10 144 j := by
  intro h
  rcases h with ⟨hSj, -⟩ | ⟨-, hlt⟩
  · exact hnot hSj
  · have e : 1769481 * (10 + 144 * j) = 17694810 + 254805264 * j := by ring
    omega

/-- The initial leaves `(5,4)`, `(31,144)`, `(11,48)` (as `(p,q)` pairs)
satisfy neither gate congruence `p % 9 = 1` nor, except `(31,144)`,
`q % 9 = 0`; in particular none of them is a funded gate in the sense
above, whose hypotheses include both congruences. -/
theorem initial_leaves_not_gates :
    ¬ (5 % 9 = 1 ∧ 4 % 9 = 0) ∧
    ¬ (31 % 9 = 1 ∧ 144 % 9 = 0) ∧
    ¬ (11 % 9 = 1 ∧ 48 % 9 = 0) := by decide

#print axioms funded_gate_eq
#print axioms no_funded_gate
#print axioms candidate_unfunded_of_not_S
#print axioms initial_leaves_not_gates

end CollatzConjecture.OorWitnessGate
