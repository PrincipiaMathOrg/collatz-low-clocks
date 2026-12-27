import Collatz.Community.Ledger.LocalFinitenessCore

/- Pointwise local finiteness of the cofinal price
   spectrum (lean-b2bb26e34e40), second staged slice.
   Explicit Bernoulli lap bound under a fee cap,
   finiteness of visit laps, attained-or-descending
   dichotomy, and positive finite minimum. NOT
   established: signed extrapolation,
   WalletPositiveFareFloor.stock_floor /
   positive_period instantiation, attained F in
   situ. Collatz is not proved; remainder open. -/

namespace CollatzConjecture.LocalFinitenessBoundCore

open CollatzConjecture.LocalFinitenessCore

/-- Explicit lap bound: fee0 * q^k ≤ cap with
    fee0 > 0, q > 1 implies
    k ≤ (cap / fee0 - 1) / (q - 1), via Bernoulli
    q^k = (1 + (q - 1))^k ≥ 1 + k * (q - 1). -/
theorem lap_le_of_fee_le_cap {fee0 q cap : ℝ} {k : ℕ}
    (hf : 0 < fee0) (hq : 1 < q)
    (h : fee0 * q ^ k ≤ cap) :
    (k : ℝ) ≤ (cap / fee0 - 1) / (q - 1) := by
  have hbern : 1 + (k : ℝ) * (q - 1) ≤ q ^ k := by
    have h1 := one_add_mul_le_pow (a := q - 1) (n := k) (by linarith)
    have h2 : (1 + (q - 1)) ^ k = q ^ k := by ring_nf
    rw [h2] at h1
    linarith [h1]
  have hfee : fee0 * (1 + (k : ℝ) * (q - 1)) ≤ cap := by
    calc fee0 * (1 + (k : ℝ) * (q - 1))
        ≤ fee0 * q ^ k :=
          mul_le_mul_of_nonneg_left hbern (le_of_lt hf)
      _ ≤ cap := h
  rw [le_div_iff₀ (by linarith : (0 : ℝ) < q - 1)]
  have h3 : (k : ℝ) * (q - 1) ≤ cap / fee0 - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hf]
    linarith [hfee]
  linarith [h3]

/-- Visit laps under a cap form a finite set,
    with the explicit Bernoulli bound above as
    the quantitative form. -/
theorem visit_laps_finite {fee0 q cap : ℝ}
    (hf : 0 < fee0) (hq : 1 < q) :
    {k : ℕ | fee0 * q ^ k ≤ cap}.Finite :=
  finite_laps_under_cap hf hq

/-- Attained-or-descending dichotomy for a fee set:
    either some element is a minimum, or every
    element is strictly beaten by another element.
    The in-situ attained-F alternative is NOT
    proved here. -/
theorem attained_or_descending (S : Set ℝ) :
    (∃ m ∈ S, ∀ x ∈ S, m ≤ x) ∨
      (∀ m ∈ S, ∃ x ∈ S, x < m) := by
  by_cases h : ∃ m ∈ S, ∀ x ∈ S, m ≤ x
  · exact Or.inl h
  · refine Or.inr ?_
    intro m hm
    by_contra hcon
    push_neg at hcon
    exact h ⟨m, hm, fun x hx => hcon x hx⟩

/-- A nonempty finite set of positive fees attains
    a positive minimum. -/
theorem finite_positive_fee_attains {S : Finset ℝ}
    (hS : S.Nonempty) (hpos : ∀ x ∈ S, 0 < x) :
    ∃ m ∈ S, 0 < m ∧ ∀ x ∈ S, m ≤ x := by
  obtain ⟨m, hm, hmin⟩ := finite_fee_attains hS
  exact ⟨m, hm, hpos m hm, hmin⟩

/-- Bounded-fee helper indices are finite with an
    explicit natural bound: any donor index under
    cap N is at most N, hence in Finset.range
    (N + 1). Instantiation to signed helpers is
    NOT proved here. -/
theorem helper_indices_bounded (N : ℕ) :
    {n : ℕ | n ≤ N} ⊆ Finset.range (N + 1) := by
  intro n hn
  simp only [Set.mem_setOf_eq] at hn
  exact Finset.mem_range.mpr (by omega)

end CollatzConjecture.LocalFinitenessBoundCore
