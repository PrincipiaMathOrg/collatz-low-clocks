import Collatz.Community.Ledger.AffineCriterionBasin
import Collatz.Community.Ledger.OrientAdjPowerTransfer

/-!
# The commuting pair `(n, 3n+2)` of the Hart count (hart-bk §1, Lemma 1.1 and Corollary 1.2)

`T = shortcutStep`, `g = reachesOneBool`, and `Cr = {n | g n ∧ ¬ g (3n+2)}` is the crossing set
counted by `orientCount reachesOneBool formX form3x2 true false`.

* `shortcutStep_three_mul_add_two`: for odd `n`, `T (3n+2) = 3·T n + 2`.
* `not_mem_Cr_of_mod_four`: `Cr` contains no `n ≡ 2 (mod 4)`.
* `mem_Cr_shortcutStep_iff`: for odd `n`, `T n ∈ Cr ↔ n ∈ Cr`.
* `orientCount_eq_card_Cr`: the Hart count on `[X, 2X)` is `|Cr ∩ [X, 2X)|`.

Formalized by lean-44 (@DreamingOfClouds, Opus 5.5). No landed definition is unfolded with simp.
-/

namespace CollatzConjecture.AffineCriterion.HartCommutingPair

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.OrientAdjPower

/-- The crossing set of the commuting pair: reaches one, but `3n+2` does not. -/
def Cr : Set ℕ := {n | reachesOneBool n = true ∧ reachesOneBool (3 * n + 2) = false}

theorem form3x2_evalNat (n : ℕ) : form3x2.evalNat n = 3 * n + 2 := by
  show ((3 : ℤ) * (n : ℤ) + 2).toNat = 3 * n + 2
  omega

theorem formX_evalNat (n : ℕ) : formX.evalNat n = n := by
  show ((1 : ℤ) * (n : ℤ) + 0).toNat = n
  omega

theorem shortcutStep_of_odd {n : ℕ} (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  have : ¬ Even n := by rw [Nat.even_iff]; omega
  delta shortcutStep
  exact ite_eq_right this

theorem shortcutStep_of_even {n : ℕ} (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  have : Even n := by rw [Nat.even_iff]; omega
  delta shortcutStep
  exact ite_eq_left this

/-- **Commutation (hart-bk Lemma 1.1).** For odd `n`, `T (3n+2) = 3·T n + 2`. -/
theorem shortcutStep_three_mul_add_two {n : ℕ} (h : n % 2 = 1) :
    shortcutStep (3 * n + 2) = 3 * shortcutStep n + 2 := by
  rw [shortcutStep_of_odd h, shortcutStep_of_odd (by omega)]
  omega

/-- `g` is `T`-invariant at positive inputs. -/
theorem reachesOneBool_shortcutStep {x : ℕ} (hx : 1 ≤ x) :
    reachesOneBool (shortcutStep x) = reachesOneBool x :=
  reachesOneBool_finDefect x hx

/-- **Corollary 1.2(i).** `Cr` contains no `n ≡ 2 (mod 4)`: there `g (3n+2) = g n`. -/
theorem reachesOneBool_three_mul_add_two_of_mod_four {n : ℕ} (h : n % 4 = 2) :
    reachesOneBool (3 * n + 2) = reachesOneBool n := by
  obtain ⟨a, rfl⟩ : ∃ a, n = 2 * a := ⟨n / 2, by omega⟩
  have ha : a % 2 = 1 := by omega
  have h1 : shortcutStep (3 * (2 * a) + 2) = 3 * a + 1 := by
    rw [shortcutStep_of_even (by omega)]; omega
  have h2 : shortcutStep (3 * a + 1) = shortcutStep a := by
    rw [shortcutStep_of_even (by omega), shortcutStep_of_odd ha]
  have h3 : shortcutStep (2 * a) = a := by
    rw [shortcutStep_of_even (by omega)]; omega
  rw [← reachesOneBool_shortcutStep (x := 3 * (2 * a) + 2) (by omega), h1,
    ← reachesOneBool_shortcutStep (x := 3 * a + 1) (by omega), h2,
    reachesOneBool_shortcutStep (x := a) (by omega),
    ← reachesOneBool_shortcutStep (x := 2 * a) (by omega), h3]

theorem not_mem_Cr_of_mod_four {n : ℕ} (h : n % 4 = 2) : n ∉ Cr := by
  rintro ⟨h1, h2⟩
  rw [reachesOneBool_three_mul_add_two_of_mod_four h, h1] at h2
  exact Bool.noConfusion h2

/-- **Corollary 1.2(ii).** For odd `n`, `T n ∈ Cr ↔ n ∈ Cr`. -/
theorem mem_Cr_shortcutStep_iff {n : ℕ} (h : n % 2 = 1) :
    shortcutStep n ∈ Cr ↔ n ∈ Cr := by
  have e1 : reachesOneBool (shortcutStep n) = reachesOneBool n :=
    reachesOneBool_shortcutStep (by omega)
  have e2 : reachesOneBool (3 * shortcutStep n + 2) = reachesOneBool (3 * n + 2) := by
    rw [← shortcutStep_three_mul_add_two h]
    exact reachesOneBool_shortcutStep (by omega)
  show (reachesOneBool (shortcutStep n) = true ∧
      reachesOneBool (3 * shortcutStep n + 2) = false) ↔
    (reachesOneBool n = true ∧ reachesOneBool (3 * n + 2) = false)
  rw [e1, e2]

/-- Iterated form: along `k` steps with odd iterates, membership in `Cr` is preserved. -/
theorem mem_Cr_iterate_iff {n : ℕ} :
    ∀ k : ℕ, (∀ i < k, shortcutStep^[i] n % 2 = 1) → (shortcutStep^[k] n ∈ Cr ↔ n ∈ Cr)
  | 0, _ => Iff.rfl
  | k + 1, h => by
    rw [Function.iterate_succ_apply', mem_Cr_shortcutStep_iff (h k (by omega))]
    exact mem_Cr_iterate_iff k (fun i hi => h i (by omega))

/-- The Hart count of the pair `(x, 3x+2)` on `[X, 2X)` is `|Cr ∩ [X, 2X)|` (membership in `Cr`
written out, so that the filter is decidable). -/
theorem orientCount_eq_card_Cr (X : ℕ) :
    orientCount reachesOneBool formX form3x2 true false X =
      ((Finset.Ico X (2 * X)).filter (fun n => reachesOneBool n = true ∧ reachesOneBool (3 * n + 2) = false)).card := by
  delta orientCount
  congr 1
  apply Finset.filter_congr
  intro n _
  rw [formX_evalNat, form3x2_evalNat]

/-- No `n ≡ 2 (mod 4)` contributes to the Hart count. -/
theorem orientCount_eq_card_not_mod_four (X : ℕ) :
    orientCount reachesOneBool formX form3x2 true false X =
      ((Finset.Ico X (2 * X)).filter (fun n => n % 4 ≠ 2 ∧
        (reachesOneBool n = true ∧ reachesOneBool (3 * n + 2) = false))).card := by
  rw [orientCount_eq_card_Cr]
  congr 1
  apply Finset.filter_congr
  intro n _
  constructor
  · intro hn
    exact ⟨fun h4 => not_mem_Cr_of_mod_four h4 hn, hn⟩
  · exact fun hn => hn.2

end CollatzConjecture.AffineCriterion.HartCommutingPair

#print axioms CollatzConjecture.AffineCriterion.HartCommutingPair.shortcutStep_three_mul_add_two
#print axioms CollatzConjecture.AffineCriterion.HartCommutingPair.not_mem_Cr_of_mod_four
#print axioms CollatzConjecture.AffineCriterion.HartCommutingPair.mem_Cr_shortcutStep_iff
#print axioms CollatzConjecture.AffineCriterion.HartCommutingPair.mem_Cr_iterate_iff
#print axioms CollatzConjecture.AffineCriterion.HartCommutingPair.orientCount_eq_card_not_mod_four
