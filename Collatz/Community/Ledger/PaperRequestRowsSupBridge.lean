import Mathlib
import Collatz.Community.Ledger.PaperRequestRows

/- Sup/max-ratio bridge (lean-d, delegate from lean-5833f2eb395c).
above4/above2/above87 are exact cross-multiplied Nat forms; here they
are identified with the rational max-endpoint-ratio thresholds.
Positivity of source fields is an explicit hypothesis. -/

namespace CollatzConjecture.PaperRequestRows

private theorem cross_iff {a b : ℕ} (hb : 0 < b) {r : Ray}
    (hs : 0 < r.sourceBase) (ht : 0 < r.sourceStride) :
    (a * r.sourceBase < b * r.parentBase ∨
      a * r.sourceStride < b * r.parentStride) ↔
    (a : ℚ) / b < max (r.parentBase / r.sourceBase : ℚ)
      (r.parentStride / r.sourceStride : ℚ) := by
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb
  have hsq : (0 : ℚ) < r.sourceBase := by exact_mod_cast hs
  have htq : (0 : ℚ) < r.sourceStride := by exact_mod_cast ht
  have key : ∀ (p s : ℕ), (0 : ℚ) < s →
      ((a : ℚ) / b < p / s ↔ a * s < b * p) := by
    intro p s hs
    constructor
    · intro h
      have h1 := (div_lt_iff₀ hbq).mp h
      rw [div_mul_eq_mul_div] at h1
      have h2 := (lt_div_iff₀ hs).mp h1
      have h3 : (a : ℚ) * s < b * p := by
        have := h2; ring_nf at this ⊢; linarith [this]
      exact_mod_cast h3
    · intro h
      have h3 : (a : ℚ) * s < b * p := by exact_mod_cast h
      have h2 : (a : ℚ) < p * b / s := by
        rw [lt_div_iff₀ hs]; ring_nf at h3 ⊢; linarith [h3]
      have h1 : (a : ℚ) < p / s * b := by
        rw [div_mul_eq_mul_div]; exact h2
      exact (div_lt_iff₀ hbq).mpr h1
  have key1 := key r.parentBase r.sourceBase hsq
  have key2 := key r.parentStride r.sourceStride htq
  constructor
  · rintro (h | h)
    · exact lt_max_of_lt_left (key1.mpr h)
    · exact lt_max_of_lt_right (key2.mpr h)
  · intro h
    rcases lt_max_iff.mp h with h | h
    · exact Or.inl (key1.mp h)
    · exact Or.inr (key2.mp h)

theorem above4_iff {r : Ray} (hs : 0 < r.sourceBase)
    (ht : 0 < r.sourceStride) :
    above4 r ↔ (196609 / 4 : ℚ) <
      max (r.parentBase / r.sourceBase : ℚ)
        (r.parentStride / r.sourceStride : ℚ) :=
  by unfold above4; norm_num only [Nat.cast_ofNat]; exact cross_iff (by norm_num) hs ht

theorem above2_iff {r : Ray} (hs : 0 < r.sourceBase)
    (ht : 0 < r.sourceStride) :
    above2 r ↔ (196609 / 2 : ℚ) <
      max (r.parentBase / r.sourceBase : ℚ)
        (r.parentStride / r.sourceStride : ℚ) :=
  by unfold above2; norm_num only [Nat.cast_ofNat]; exact cross_iff (by norm_num) hs ht

theorem above87_iff {r : Ray} (hs : 0 < r.sourceBase)
    (ht : 0 < r.sourceStride) :
    above87 r ↔ (1376263 / 8 : ℚ) <
      max (r.parentBase / r.sourceBase : ℚ)
        (r.parentStride / r.sourceStride : ℚ) :=
  by unfold above87; norm_num only [Nat.cast_ofNat]; exact cross_iff (by norm_num) hs ht

end CollatzConjecture.PaperRequestRows
