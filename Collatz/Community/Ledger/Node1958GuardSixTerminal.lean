import Mathlib.Tactic

namespace CollatzConjecture.Node1958GuardSixTerminal

/-- Residue arithmetic for the node-1958 lane class:
    `h = 15407 + 32768 * k` gives `h % 8 = 7`. -/
theorem h_mod8 {h k : ℕ} (hh : h = 15407 + 32768 * k) : h % 8 = 7 := by
  omega

/-- Pick-class arithmetic: `t = 501 + 972 * k` gives `t % 4 = 1`
    and `t % 243 = 15`. -/
theorem t_mods {t k : ℕ} (ht : t = 501 + 972 * k) :
    t % 4 = 1 ∧ t % 243 = 15 := by
  constructor <;> omega

/-- Valuation form: `3 * O - 278 = 128 * m` with `m` odd is the
    exact-valuation-7 shape; in particular `3 * O ≡ 278 [ZMOD 128]`
    and the quotient `(3 * O - 278) / 128 = m` is odd. -/
theorem v2_shape {O m : ℤ} (hm : m % 2 = 1 ∨ m % 2 = -1)
    (h : 3 * O - 278 = 128 * m) :
    (3 * O - 278) % 128 = 0 ∧ (3 * O - 278) / 128 = m := by
  constructor
  · rw [h]; omega
  · rw [h]; omega

/-- Node-1958 consumer, conditional form. The catalogue implications
    (Guard from `h % 8 = 7`, non-Six from the exact valuation-7
    shape, terminal from the pick class) and the lane congruence
    facts are explicit hypotheses: the take46 catalogue evaluation
    identifying them with the concrete Guard/Six/terminal predicates
    is unproved here. Under those inputs, Guard, non-Six and
    terminal hold for every `v`. -/
theorem guard_six_terminal_all
    {ι : Type*} {h B t : ι → ℕ} {O : ι → ℤ}
    {Guard Six : ℕ → Prop} {Terminal : ℕ → ℕ → Prop}
    (hguard : ∀ n : ℕ, n % 8 = 7 → Guard n)
    (hsix : ∀ v : ι, (∃ m : ℤ, (m % 2 = 1 ∨ m % 2 = -1) ∧
      3 * O v - 278 = 128 * m) → ¬ Six (h v))
    (hterm : ∀ v : ι, t v % 4 = 1 ∧ t v % 243 = 15 →
      Terminal (h v) (B v))
    (hh : ∀ v : ι, ∃ k : ℕ, h v = 15407 + 32768 * k)
    (hv2 : ∀ v : ι, ∃ m : ℤ, (m % 2 = 1 ∨ m % 2 = -1) ∧
      3 * O v - 278 = 128 * m)
    (ht : ∀ v : ι, ∃ k : ℕ, t v = 501 + 972 * k) :
    ∀ v : ι, Guard (h v) ∧ ¬ Six (h v) ∧ Terminal (h v) (B v) := by
  intro v
  obtain ⟨k, hk⟩ := hh v
  obtain ⟨j, hj⟩ := ht v
  exact ⟨hguard _ (h_mod8 hk), hsix v (hv2 v), hterm v (t_mods hj)⟩

end CollatzConjecture.Node1958GuardSixTerminal
