import Mathlib
import Collatz.Community.Ledger.CycleWordShortExclusion
import Collatz.Community.Ledger.CycleBoundsVerifiedTwoPow68

/-! # Integral cycle words under a verification certificate

`IntegralCycleWordExclusion` (`CycleBridge`) asks that every positive word with positive
denominator and integral root have root `1`. Given a `CycleCertificate.Certificate B N K`, a
word with a nontrivial integral root obeys the product window at level `B + 1` (`window`), has at
least `N` odd steps and more than `K` divisions (`length_ge_and_sum_gt`), so
`IntegralCycleWordExclusion` reduces to such words (`integralCycleWordExclusion_of_certificate`).
This is `CycleWordShortExclusion` with the level as a parameter; `of_verified_two_pow_68` is the
instance conditional on verification up to `2^68`. -/

namespace CollatzConjecture.CycleCertificateWords

open CollatzConjecture CycleCertificate

variable {B N K : ℕ}

/-- The realized cycle of a nontrivial integral root lies above `B`, so the word obeys the
product window at `m = B + 1`. -/
theorem window (c : Certificate B N K) {w : List ℕ} (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) (hroot : cycleRoot w ≠ 1) :
    2 ^ w.sum * (B + 1) ^ w.length ≤ (3 * (B + 1) + 1) ^ w.length := by
  have hx := cycleValue_pos hd hi
  have hodd := cycleValue_not_even hd hi ha
  have hw := affineWord_of_integral_root hd hi
  have hper := iterate_of_affineWord hw ha
  have hne : w ≠ [] := by
    intro h
    subst h
    simp [cycleDenominator] at hd
  have hk : 0 < w.length + w.sum := by
    have : 0 < w.length := List.length_pos_iff.mpr hne
    omega
  have hbad : ¬ReachesOne (cycleValue w) := fun hr => by
    obtain ⟨j, hj⟩ := (reachesOne_iff_shortcut _).mp hr
    obtain ⟨i, hi'⟩ := NoShortCollatzCycle.shortcut_in_orbit _ j
    rcases CollatzCycleAboveMillion.of_reaches hk hper (hi' ▸ hj) with h | h | h
    · exact hroot (by simp [cycleRoot_eq_cycleValue hd hi, h])
    · exact hodd (h ▸ (by decide : Even (2 : ℕ)))
    · exact hodd (h ▸ (by decide : Even (4 : ℕ)))
  have hgt := collatz_gt c hx hbad
  have hprod := CycleWordShortExclusion.affineWord_prod (B + 1) hw ha fun i => hgt i
  refine Nat.le_of_mul_le_mul_right ?_ hx
  calc 2 ^ w.sum * (B + 1) ^ w.length * cycleValue w
      = 2 ^ w.sum * cycleValue w * (B + 1) ^ w.length := by ring
    _ ≤ _ := hprod

/-- A word with a nontrivial integral root has at least `N` odd steps and more than `K`
divisions. -/
theorem length_ge_and_sum_gt (c : Certificate B N K) {w : List ℕ} (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) (hroot : cycleRoot w ≠ 1) :
    N ≤ w.length ∧ K < w.sum := by
  have hwin := window c ha hd hi hroot
  have h3 : (3 : ℕ) ^ w.length < 2 ^ w.sum := by exact_mod_cast (sub_pos.mp hd)
  have hne : w ≠ [] := by
    intro h
    subst h
    simp [cycleDenominator] at hd
  have h0 : 0 < w.length := List.length_pos_iff.mpr hne
  have hN : N ≤ w.length := by
    by_contra hlt
    exact absurd hwin (not_le.2 (c.excl _ _ h0 (by omega) h3))
  exact ⟨hN, c.period _ _ hN h3⟩

/-- `IntegralCycleWordExclusion` reduces to words with at least `N` odd steps and more than `K`
divisions inside the product window at level `B + 1`. -/
theorem integralCycleWordExclusion_of_certificate (c : Certificate B N K)
    (hlong : ∀ w : List ℕ, N ≤ w.length → K < w.sum → (∀ a ∈ w, 0 < a) →
      3 ^ w.length < 2 ^ w.sum →
      2 ^ w.sum * (B + 1) ^ w.length ≤ (3 * (B + 1) + 1) ^ w.length →
      0 < cycleDenominator w → (cycleRoot w).den = 1 → cycleRoot w = 1) :
    IntegralCycleWordExclusion := by
  intro w _ ha hd hi
  by_contra hroot
  obtain ⟨hN, hK⟩ := length_ge_and_sum_gt c ha hd hi hroot
  exact hroot (hlong w hN hK ha (by exact_mod_cast (sub_pos.mp hd)) (window c ha hd hi hroot)
    hd hi)

/-- Conditional on verification up to `2^68`, `IntegralCycleWordExclusion` reduces to words with
at least `72057431991` odd steps and at least `114208327604` divisions. -/
theorem of_verified_two_pow_68 (hB : ∀ x, 0 < x → x ≤ 2 ^ 68 → ReachesOne x)
    (hlong : ∀ w : List ℕ, 72057431991 ≤ w.length → 114208327603 < w.sum → (∀ a ∈ w, 0 < a) →
      3 ^ w.length < 2 ^ w.sum → 0 < cycleDenominator w → (cycleRoot w).den = 1 →
      cycleRoot w = 1) : IntegralCycleWordExclusion :=
  integralCycleWordExclusion_of_certificate (EliahouTable.level68 hB)
    fun w hN hK ha h3 _ hd hi => hlong w hN hK ha h3 hd hi

end CollatzConjecture.CycleCertificateWords
