-- Last-step recurrence for K24Grade.Hit, child-Band monotonicity, and the
-- ternary obstruction (3 | z forces odd count 0), per notes n-9d4d882d49
-- and n-8b5fae158b. Hit/Band are the landed K24Grade definitions:
--   Hit t m v z := shortcutStep^[t] v = z ∧ odds t v = m
--   Band t m v z := 3^m*(v+1) ≤ 2^t*z+2^m ∧ 2^t*(z+1) ≤ 3^m*(v+2^(t-m))
-- The one-step decomposition is on the LAST shortcut: the predecessor of z
-- is 2z with the same odd count (even last step), or (2z-1)/3 with one
-- fewer odd input when z ≡ 2 (mod 3) (odd last step); both branches may
-- coexist. The iterated finite-union-of-windows pruning construction is
-- not formalized here (no landed window-list definition exists to state
-- it against); the recurrence, its Band monotonicity, and the ternary
-- obstruction below are the substantive kernel it would iterate.
import Collatz.Community.Ledger.K24Grade
import Collatz.Community.Ledger.MersenneAscentE
import Collatz.Community.Ledger.PhiReachBound
import Mathlib

namespace CollatzConjecture.K24HitRecurrence

open K24Delta (odds bit)
open PhiReachBound (step_even step_odd)

-- Last-step decomposition of the odd count: odds counts odd inputs among
-- the first t iterates, so peeling the last iterate adds bit (T^[t] v).
theorem odds_succ_last (t v : ℕ) :
    odds (t + 1) v = odds t v + bit (shortcutStep^[t] v) := by
  induction t generalizing v with
  | zero => simp [odds]
  | succ t ih =>
    have e1 : odds (t + 2) v = bit v + odds (t + 1) (shortcutStep v) := by
      simp only [odds]
    have e2 : odds (t + 1) v = bit v + odds t (shortcutStep v) := by
      simp only [odds]
    rw [e1, e2, ih, Function.iterate_succ_apply]
    omega

-- The Hit recurrence at the last step.
theorem hit_succ_iff {t m v z : ℕ} :
    K24Grade.Hit (t + 1) m v z ↔
      (m ≤ t ∧ K24Grade.Hit t m v (2 * z)) ∨
      (0 < m ∧ z % 3 = 2 ∧ K24Grade.Hit t (m - 1) v ((2 * z - 1) / 3)) := by
  constructor
  · intro h
    obtain ⟨hT, ho⟩ := h
    rw [Function.iterate_succ_apply'] at hT
    have ho' : odds (t + 1) v = odds t v + bit (shortcutStep^[t] v) :=
      odds_succ_last t v
    rcases Nat.even_or_odd (shortcutStep^[t] v) with hy | hy
    · have hbit : bit (shortcutStep^[t] v) = 0 := by simp [bit, hy]
      have h2 : shortcutStep^[t] v % 2 = 0 := Nat.even_iff.mp hy
      have hs1 : shortcutStep (shortcutStep^[t] v)
          = shortcutStep^[t] v / 2 := step_even h2
      have hyz : shortcutStep^[t] v = 2 * z := by omega
      have hHit : K24Grade.Hit t m v (2 * z) := ⟨hyz, by omega⟩
      exact Or.inl ⟨(K24Grade.bounds hHit).1, hHit⟩
    · have hbit : bit (shortcutStep^[t] v) = 1 := by
        simp [bit, Nat.not_even_iff_odd.mpr hy]
      have h2 : shortcutStep^[t] v % 2 = 1 := Nat.odd_iff.mp hy
      have hs1 : shortcutStep (shortcutStep^[t] v)
          = (3 * shortcutStep^[t] v + 1) / 2 := step_odd h2
      have hz3 : z % 3 = 2 := by omega
      have hm : 0 < m := by omega
      have hoddsm : odds t v = m - 1 := by omega
      refine Or.inr ⟨hm, hz3, ⟨?_, hoddsm⟩⟩
      omega
  · rintro (⟨-, hHit⟩ | ⟨hm, hz3, hHit⟩)
    · obtain ⟨hT, ho⟩ := hHit
      have h2z : Even (2 * z) := ⟨z, two_mul z⟩
      have hbit : bit (2 * z) = 0 := by simp [bit, h2z]
      refine ⟨?_, ?_⟩
      · rw [Function.iterate_succ_apply', hT]
        exact MersenneAscentE.step_double z
      · rw [odds_succ_last, hT, hbit, ho]
        simp
    · obtain ⟨hT, ho⟩ := hHit
      have hwodd : Odd ((2 * z - 1) / 3) := by
        obtain ⟨s, hs⟩ : ∃ s, z = 3 * s + 2 := ⟨z / 3, by omega⟩
        exact ⟨s, by omega⟩
      have hTw : shortcutStep ((2 * z - 1) / 3) = z := by
        obtain ⟨s, hs⟩ := hwodd
        rw [hs, MersenneAscentE.step_double_add_one]
        omega
      have hbit : bit ((2 * z - 1) / 3) = 1 := by
        simp [bit, Nat.not_even_iff_odd.mpr hwodd]
      refine ⟨?_, ?_⟩
      · rw [Function.iterate_succ_apply', hT]
        exact hTw
      · rw [odds_succ_last, hT, hbit, ho]
        omega

-- Ternary obstruction: if 3 | z then no odd step can be last (its output
-- is 2 mod 3), so peeling last steps all the way down forces m = 0.
theorem hit_m_zero_of_three_dvd : ∀ {t m v z : ℕ},
    K24Grade.Hit t m v z → 3 ∣ z → m = 0 := by
  intro t
  induction t with
  | zero =>
    intro m v z h _
    exact h.2.symm
  | succ t ih =>
    intro m v z h hz3
    rcases hit_succ_iff.mp h with ⟨-, hHit⟩ | ⟨-, hz2, -⟩
    · exact ih hHit (dvd_mul_of_dvd_right hz3 2)
    · obtain ⟨s, hs⟩ := hz3
      omega

-- Child Band implies parent Band, even branch: same count m, last step
-- halving 2z to z; the displacement window only tightens.
theorem band_child_even {t m v z : ℕ} (hm : m ≤ t)
    (h : K24Grade.Band t m v (2 * z)) : K24Grade.Band (t + 1) m v z := by
  obtain ⟨h1, h2⟩ := h
  have hp1 : (2 : ℕ) ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ']
  have hp2 : (2 : ℕ) ^ (t + 1 - m) = 2 * 2 ^ (t - m) := by
    have e : t + 1 - m = (t - m) + 1 := by omega
    rw [e, pow_succ']
  have hAC : 2 ^ t ≤ 3 ^ m * 2 ^ (t - m) := by
    calc (2 : ℕ) ^ t = 2 ^ m * 2 ^ (t - m) := by
          rw [← pow_add, Nat.add_sub_cancel' hm]
      _ ≤ 3 ^ m * 2 ^ (t - m) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) m) le_rfl
  refine ⟨?_, ?_⟩
  · rw [hp1]
    nlinarith [h1]
  · rw [hp1, hp2]
    nlinarith [h2, hAC]

-- Child Band implies parent Band, odd branch: count drops by one,
-- z ≡ 2 (mod 3), predecessor (2z-1)/3; the parent lower endpoint moves
-- up and the upper endpoint is unchanged.
theorem band_child_odd {t m v z : ℕ} (hm : 0 < m) (hmle : m ≤ t + 1)
    (hz : z % 3 = 2) (h : K24Grade.Band t (m - 1) v ((2 * z - 1) / 3)) :
    K24Grade.Band (t + 1) m v z := by
  obtain ⟨h1, h2⟩ := h
  have hm' : m - 1 + 1 = m := by omega
  have hp3 : (3 : ℕ) ^ m = 3 * 3 ^ (m - 1) := by
    conv_lhs => rw [← hm']
    rw [pow_succ']
  have hp2m : (2 : ℕ) ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [← hm']
    rw [pow_succ']
  have hp2 : (2 : ℕ) ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ']
  have hpe : t + 1 - m = t - (m - 1) := by omega
  have hw : 2 * z = 3 * ((2 * z - 1) / 3) + 1 := by omega
  have hpow : (2 : ℕ) ^ (m - 1) ≤ 2 ^ t :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hw1 : (2 * 2 ^ t) * z = 2 ^ t * (3 * ((2 * z - 1) / 3) + 1) := by
    calc (2 * 2 ^ t) * z = 2 ^ t * (2 * z) := by ring
      _ = 2 ^ t * (3 * ((2 * z - 1) / 3) + 1) := by congr 1
  have hw2 : (2 * 2 ^ t) * (z + 1) = 3 * (2 ^ t * (((2 * z - 1) / 3) + 1)) := by
    have h2z2 : 2 * z + 2 = 3 * ((2 * z - 1) / 3) + 3 := by omega
    calc (2 * 2 ^ t) * (z + 1) = 2 ^ t * (2 * z + 2) := by ring
      _ = 2 ^ t * (3 * ((2 * z - 1) / 3) + 3) := by rw [h2z2]
      _ = 3 * (2 ^ t * (((2 * z - 1) / 3) + 1)) := by ring
  refine ⟨?_, ?_⟩
  · rw [hp3, hp2, hp2m, hw1]
    nlinarith [h1, hpow]
  · rw [hp3, hp2, hpe, hw2]
    nlinarith [h2]

#print axioms odds_succ_last
#print axioms hit_succ_iff
#print axioms hit_m_zero_of_three_dvd
#print axioms band_child_even
#print axioms band_child_odd

end CollatzConjecture.K24HitRecurrence
