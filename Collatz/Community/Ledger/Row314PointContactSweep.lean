import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.Row314PointContactSweep

open Function
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def fastStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3*n+1)/2

private theorem fastStep_eq (n : ℕ) : fastStep n = shortcutStep n := by
  simp [fastStep, shortcutStep, Nat.even_iff]

private def hitsOne : ℕ → ℕ → Bool
  | 0, n => decide (n = 1)
  | k+1, n => if n = 1 then true else hitsOne k (fastStep n)

private theorem hitsOne_sound (k n : ℕ) (hit : hitsOne k n = true) :
    ∃ i ≤ k, shortcutStep^[i] n = 1 := by
  induction k generalizing n with
  | zero =>
    exact ⟨0, Nat.le_refl 0, by simpa [hitsOne] using hit⟩
  | succ k ih =>
    by_cases h : n = 1
    · exact ⟨0, Nat.zero_le _, by simpa using h⟩
    · have next : hitsOne k (fastStep n) = true := by simpa [hitsOne,h] using hit
      obtain ⟨i,le,eq⟩ := ih _ next
      exact ⟨i+1,Nat.succ_le_succ le,by simpa [iterate_succ_apply,fastStep_eq] using eq⟩

private theorem lower_check : ∀ h : Fin 1280, hitsOne 210 (82+288*h.val) = true := by decide +kernel
private theorem upper_check : ∀ h : Fin 1280, hitsOne 237 (9*(82+288*h.val)-1) = true := by decide +kernel

theorem all_lower (h : ℕ) (hh : h < 1280) : ∃ i ≤ 210, shortcutStep^[i] (82+288*h) = 1 :=
  hitsOne_sound _ _ (lower_check ⟨h,hh⟩)

theorem all_upper (h : ℕ) (hh : h < 1280) : ∃ i ≤ 237, shortcutStep^[i] (9*(82+288*h)-1) = 1 :=
  hitsOne_sound _ _ (upper_check ⟨h,hh⟩)

theorem donor_lower : shortcutStep^[46] 1460530 = 1 := by decide +kernel

theorem donor_upper : shortcutStep^[130] 13144769 = 1 := by decide +kernel

#print axioms all_lower
#print axioms all_upper
#print axioms donor_lower
#print axioms donor_upper
end CollatzConjecture.Row314PointContactSweep
