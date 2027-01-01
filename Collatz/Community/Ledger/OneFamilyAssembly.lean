import Collatz.Community.Ledger.TriplingChargedClassRank

/-!
# One-family reduction: the assembly

Part m-72b9b0dc3fbf ("Collatz reduces to one profile"). The certificate is stated abstractly
as `FamilyCover`: under the (2;1,4) comparisons `P(10+144k) ↔ P(9(10+144k)−1)`, every
`n ≡ 3 (mod 4)` shares its label with a positive smaller number. Strong induction then gives
`P n ↔ P 1` for every positive `n`, and with `P = ReachesOne` every positive `n` reaches 1.
The certificate itself (12,188 rows) is the separate checker file of the same part.
-/

namespace CollatzConjecture.OneFamilyAssembly

/-- The certificate's content, stated abstractly: under the one-family comparisons, every
`n ≡ 3 (mod 4)` shares its label with a positive smaller number. The certificate of
"Collatz reduces to one profile" (12,188 rows; part m-72b9b0dc3fbf) is to discharge this. -/
def FamilyCover : Prop :=
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
    (∀ k, P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1)) →
    ∀ n, n % 4 = 3 → ∃ y, 0 < y ∧ y < n ∧ (P n ↔ P y)

private theorem step_even {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {n : ℕ}
    (h : n % 2 = 0) : P n ↔ P (n / 2) := by
  have e : Even n := Nat.even_iff.mpr h
  simpa [shortcutStep, e] using hp n

private theorem step_odd {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {n : ℕ}
    (h : n % 2 = 1) : P n ↔ P ((3 * n + 1) / 2) := by
  have e : ¬Even n := by rw [Nat.even_iff]; omega
  simpa [shortcutStep, e] using hp n

/-- **Assembly.** A cover of the class `3 (mod 4)` by smaller labels gives `P n ↔ P 1` for
every positive `n`: even numbers halve, `4k+1` drops to `3k+1` in two steps. -/
theorem label_one_of_cover {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (cover : ∀ n, n % 4 = 3 → ∃ y, 0 < y ∧ y < n ∧ (P n ↔ P y)) :
    ∀ n, 0 < n → (P n ↔ P 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro pos
    rcases (by omega : n = 1 ∨ n % 2 = 0 ∨ (n % 4 = 1 ∧ 1 < n) ∨ n % 4 = 3) with h | h | h | h
    · subst h; rfl
    · exact (step_even hp h).trans (ih (n / 2) (by omega) (by omega))
    · have a := step_odd hp (n := n) (by omega)
      have b := step_even hp (n := (3 * n + 1) / 2) (by omega)
      rw [show (3 * n + 1) / 2 / 2 = (3 * n + 1) / 4 by omega] at b
      exact a.trans (b.trans (ih _ (by omega) (by omega)))
    · obtain ⟨y, ypos, ylt, lab⟩ := cover n h
      exact lab.trans (ih y ylt ypos)

/-- The invariant-`P` form of the one-family reduction, from the certificate. -/
theorem label_one_of_profile214 (hc : FamilyCover) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h : ∀ k, P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1)) :
    ∀ n, 0 < n → (P n ↔ P 1) :=
  label_one_of_cover hp (hc P hp h)

/-- `ReachesOne` for every positive `n` from the (2;1,4) comparisons, given the certificate. -/
theorem collatz_of_profile214_of_cover (hc : FamilyCover)
    (h : ∀ k, ReachesOne (10 + 144 * k) ↔ ReachesOne (9 * (10 + 144 * k) - 1))
    (n : ℕ) (pos : 0 < n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  exact (label_one_of_profile214 hc hp h n pos).2
    ((reachesOne_iff_shortcut 1).2 shortcutReachesOne_one)

#print axioms label_one_of_cover
#print axioms label_one_of_profile214
#print axioms collatz_of_profile214_of_cover
end CollatzConjecture.OneFamilyAssembly
