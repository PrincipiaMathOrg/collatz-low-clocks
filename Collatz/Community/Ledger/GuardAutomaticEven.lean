import Mathlib.Tactic

namespace CollatzConjecture.GuardAutomaticEven

theorem guard_arith {h : ℕ} (heven : h % 2 = 0) :
    ¬ (64 ∣ 46 + 162 * h) ∧ ¬ (128 ∣ 56 + 216 * h) ∧
    3 * (82 + 288 * h) - 278 = 32 * (27 * h - 1) := by
  obtain ⟨k, hk⟩ : ∃ k, h = 2 * k := ⟨h / 2, by omega⟩
  subst hk
  refine ⟨?_, ?_, by ring_nf; omega⟩
  · rintro ⟨m, hm⟩; omega
  · rintro ⟨m, hm⟩; omega

theorem v2_factor {h : ℕ} (heven : h % 2 = 0) (hpos : 0 < h) :
    (27 * h - 1) % 2 = 1 := by omega

end CollatzConjecture.GuardAutomaticEven
