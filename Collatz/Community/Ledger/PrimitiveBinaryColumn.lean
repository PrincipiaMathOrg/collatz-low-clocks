import Collatz.Ledger.OddMergerObstruction

namespace CollatzConjecture.PrimitiveBinaryColumn

open Function

private theorem endpoint (e r : ℕ) (hr : 0 < r) :
    0 < (shortcutStep^[e]) r ∧
      (shortcutOddCount e r = 0 → r = 2 ^ e * (shortcutStep^[e]) r) ∧
      (3 ∣ (shortcutStep^[e]) r → 3 ∣ r ∧ shortcutOddCount e r = 0) := by
  induction e generalizing r with
  | zero => simp [shortcutOddCount, hr]
  | succ e ih =>
    rw [iterate_succ_apply, shortcutOddCount]
    by_cases he : Even r
    · simp only [he, ite_true, Nat.add_zero]
      have heq : r = 2 * shortcutStep r := by
        rw [shortcutStep, ite_eq_left he]
        rw [Nat.even_iff] at he
        omega
      have hpos : 0 < shortcutStep r := by omega
      obtain ⟨hp, hzero, hdiv⟩ := ih _ hpos
      refine ⟨hp, ?_, ?_⟩
      · intro hz
        calc
          r = 2 * shortcutStep r := heq
          _ = 2 * (2 ^ e * (shortcutStep^[e]) (shortcutStep r)) :=
            congrArg (2 * ·) (hzero hz)
          _ = _ := by rw [pow_succ]; ring
      · intro hd
        obtain ⟨hd', hz⟩ := hdiv hd
        exact ⟨by rw [heq]; exact dvd_mul_of_dvd_right hd' 2, hz⟩
    · simp only [he, ite_false]
      have hstep : 2 * shortcutStep r = 3 * r + 1 := by
        rw [shortcutStep, ite_eq_right he]
        rw [Nat.even_iff] at he
        omega
      have hpos : 0 < shortcutStep r := by omega
      obtain ⟨hp, _, hdiv⟩ := ih _ hpos
      refine ⟨hp, by omega, fun hd => ?_⟩
      obtain ⟨v, hv⟩ := (hdiv hd).1
      omega

private theorem label_iterate {P : ℕ → Prop}
    (hp : ∀ n, 0 < n → (P n ↔ P (shortcutStep n))) (e r : ℕ) :
    P r ↔ P ((shortcutStep^[e]) r) := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [iterate_succ_apply']
    apply ih.trans
    rcases Nat.eq_zero_or_pos ((shortcutStep^[e]) r) with h | h
    · simp [h, shortcutStep]
    · exact hp _ h

/-- The label on a nonzero binary column is the label on one progression
whose stride is a positive power of three and whose offset is coprime to three. -/
theorem readout {P : ℕ → Prop}
    (hp : ∀ n, 0 < n → (P n ↔ P (shortcutStep n))) {e r : ℕ}
    (hr0 : 0 < r) (hr : r < 2 ^ e) :
    ∃ o b : ℕ, 0 < o ∧ 0 < b ∧ ¬ 3 ∣ b ∧
      ∀ n : ℕ, P (2 ^ e * n + r) ↔ P (3 ^ o * n + b) := by
  let o := shortcutOddCount e r
  let b := (shortcutStep^[e]) r
  obtain ⟨hb, ho, hu⟩ := endpoint e r hr0
  have ho' : 0 < o := Nat.pos_of_ne_zero (fun hz => by
    change shortcutOddCount e r = 0 at hz
    have h := ho hz
    exact (not_le_of_gt hr) (by rw [h]; exact Nat.le_mul_of_pos_right _ hb))
  refine ⟨o, b, ho', hb, fun hd => ho'.ne' (hu hd).2, ?_⟩
  intro n
  have eqn : (shortcutStep^[e]) (2 ^ e * n + r) = 3 ^ o * n + b := by
    rw [Nat.add_comm, shortcutIterate_add_pow, shortcutSlope_eq_three_pow, Nat.add_comm]
  simpa only [eqn] using label_iterate hp e (2 ^ e * n + r)

end CollatzConjecture.PrimitiveBinaryColumn
