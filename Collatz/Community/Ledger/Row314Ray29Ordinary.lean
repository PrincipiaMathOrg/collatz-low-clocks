import Collatz.Community.Ledger.Row314FourPortComponent

namespace CollatzConjecture.Row314Ray29Ordinary

open Function

private theorem along {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (h n : ℕ) :
    P n ↔ P (shortcutStep^[h] n) := by
  induction h generalizing n with
  | zero => exact Iff.rfl
  | succ h ih =>
    rw [Function.iterate_succ_apply]
    exact (inv n).trans (ih _)

/-- Proving an invariant label on one entire section of this kind proves it
at every positive input. Both the buyer and the label are unrestricted. -/
theorem all_positive (B : ℕ → ℕ) (H A v : ℕ)
    (chart : ∀ k, shortcutStep^[H] (B k) = A+3^v*k) (unit : A%3≠0)
    (P : ℕ → Prop) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (on_ray : ∀ k, P (B k)) (n : ℕ) (pos : 0<n) : P n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases odd : n%2=1
    · obtain ⟨s,k,_,hit⟩ := Row314FourPortComponent.odd_input
        (fun (_ : Unit) k => B k) H A v (fun _ k => chart k) unit n 0 odd
      have endpoint := (along inv (s+H) (B k)).mp (on_ray k)
      rw [hit ()] at endpoint
      exact (inv n).mpr endpoint
    · have even : Even n := by rw [Nat.even_iff]; omega
      apply (inv n).mpr
      rw [shortcutStep,ite_eq_left even]
      exact ih _ (by omega) (by omega)

def ray29 (k : ℕ) := 5004055690642+2972033482752*k
def sparse39 (k : ℕ) := 50783581761269046346+64840882448303620272*k

private theorem ray29_chart (k : ℕ) :
    shortcutStep^[24] (ray29 k) = 1426592066453+3^25*k := by
  have addr : ray29 k = 5004055690642+2^24*(177147*k) := by unfold ray29; norm_num; omega
  have base : shortcutStep^[24] 5004055690642 = 1426592066453 := by decide +kernel
  have slope : shortcutSlope 24 5004055690642 * 177147 = 3^25 := by decide +kernel
  rw [addr,shortcutIterate_add_pow,base,← Nat.mul_assoc,slope]

private theorem sparse39_chart (k : ℕ) :
    shortcutStep^[4] (sparse39 k) = 9521921580237946190+3^40*k := by
  have addr : sparse39 k = 50783581761269046346+2^4*(4052555153018976267*k) := by
    unfold sparse39
    norm_num
    omega
  have base : shortcutStep^[4] 50783581761269046346 = 9521921580237946190 := by decide +kernel
  have slope : shortcutSlope 4 50783581761269046346 * 4052555153018976267 = 3^40 := by
    decide +kernel
  rw [addr,shortcutIterate_add_pow,base,← Nat.mul_assoc,slope]

/-- One ordinary lower-arm label on all of ray 29 is sufficient. It is
stronger than agreement between that label and a second arm at each buyer. -/
theorem ray29_iff (P : ℕ → Prop) (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ k, P (ray29 k)) ↔ ∀ n, 0<n → P n := by
  exact ⟨all_positive ray29 24 _ 25 ray29_chart (by decide) P inv,
    fun all k => all _ (by unfold ray29; omega)⟩

/-- The same ordinary implication holds on the actual Sparse two-donor
progression, regardless of which of its buyers pass a separate source guard. -/
theorem sparse39_iff (P : ℕ → Prop) (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ k, P (sparse39 k)) ↔ ∀ n, 0<n → P n := by
  exact ⟨all_positive sparse39 4 _ 40 sparse39_chart (by decide) P inv,
    fun all k => all _ (by unfold sparse39; omega)⟩

#print axioms all_positive
#print axioms ray29_iff
#print axioms sparse39_iff

end CollatzConjecture.Row314Ray29Ordinary
