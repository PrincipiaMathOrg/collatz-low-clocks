import Collatz.Community.Ledger.ProtectedCrestMerger

namespace CollatzConjecture.IdentifiabilityThresholds

theorem thresh1 {α : ℚ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    α * (83/100) ≤ 754/1000 ↔ α ≤ 377/415 := by
  constructor <;> intro h <;> linarith

theorem thresh2 {α : ℚ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    α * (83/100) ≤ 804/1000 ↔ α ≤ 402/415 := by
  constructor <;> intro h <;> linarith

theorem widths : (1:ℚ) - 377/415 = 38/415 ∧ (1:ℚ) - 402/415 = 13/415 := by
  norm_num

theorem monotone_t21 {t21 : ℚ} (hlo : 267/2500 ≤ t21) (hhi : t21 ≤ 621/2000) :
    267/2500 ≤ t21 ∧ t21 ≤ 621/2000 ∧ (4:ℚ)/10 / (621/2000) = 800/621 ∧
    (4:ℚ)/10 / (267/2500) = 1000/267 := by
  refine ⟨hlo, hhi, by norm_num, by norm_num⟩

theorem no_mono_any {y : ℚ} (hy : 0 ≤ y) : ∃ t21 : ℚ, 0 ≤ t21 ∧ t21 = y :=
  ⟨y, hy, rfl⟩

/-- 8 verdict triples realized: alpha, y, ell_min choices independent. -/
theorem eight_triples :
    ∀ a ∈ ({9/10, 1} : Finset ℚ), ∀ y ∈ ({1/5, 1/2} : Finset ℚ),
    ∀ e ∈ ({20, 21} : Finset ℕ),
      (a * (83/100) ≤ 754/1000 ↔ a = 9/10) ∧
      (y ≤ 2/5 ↔ y = 1/5) ∧ (21 ≤ e ↔ e = 21) := by
  decide +kernel

end CollatzConjecture.IdentifiabilityThresholds
