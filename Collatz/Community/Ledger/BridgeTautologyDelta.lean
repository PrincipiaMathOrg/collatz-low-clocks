import Mathlib
import Collatz.Community.Ledger.SparseParityWords

/-!
Contact equation, delta filter, and single-endpoint bridge tautology
(part lean-0c3ea7bc231f; design-endpointrj.md Lemmas 1-2, §5.3).

Abstract exact versions: the evolved-state contact equation is
`3^o * A + c = 3^ot * At + ct` with `K + o = Kt + ot`; the delta
filter bounds `|A/3^K - At/3^Kt|` from offset bounds on `c, ct`.
A single endpoint contacting both buyer sides forces the two sides'
evolved states equal (already-closed prefix); a useful bridge must
be lo+hi.
-/

namespace CollatzConjecture.BridgeTautologyDelta

/-- Contact at depth `e+d` splits as norm steps then evolution steps. -/
theorem contact_split (e d v : ℕ) :
    shortcutStep^[e + d] v = shortcutStep^[d] (shortcutStep^[e] v) := by
  rw [add_comm e d, Function.iterate_add_apply]

/-- Delta filter (necessary condition for contact).
From `3^o A + c = 3^ot At + ct`, `K + o = Kt + ot`, and offset
bounds `c ≤ 2^d * 3^o`, `ct ≤ 2^d * 3^ot` (the sharp form has an
extra factor `1/3`; this is the stated bound with margin), conclude
`|A/3^K - At/3^Kt| ≤ 2^d * (1/3^K + 1/3^Kt)`. -/
theorem delta_necessary {A At K Kt o ot d : ℕ} {c ct : ℚ}
    (hK : K + o = Kt + ot)
    (heq : (3:ℚ)^o * A + c = (3:ℚ)^ot * At + ct)
    (hc : |c| ≤ 2^d * 3^o) (hct : |ct| ≤ 2^d * 3^ot) :
    |(A:ℚ) / 3^K - At / 3^Kt| ≤ 2^d * (1 / 3^K + 1 / 3^Kt) := by
  have h3K : (0:ℚ) < 3^K := by positivity
  have h3Kt : (0:ℚ) < 3^Kt := by positivity
  have h3o : (0:ℚ) < 3^o := by positivity
  have h3ot : (0:ℚ) < 3^ot := by positivity
  -- divide contact equation by 3^(K+o) = 3^(Kt+ot)
  have hpow : (3:ℚ)^(K + o) = 3^(Kt + ot) := by rw [hK]
  have key : (A:ℚ) / 3^K - At / 3^Kt
      = ct / 3^(Kt + ot) - c / 3^(K + o) := by
    have eA : (A:ℚ) / 3^K
        = ((3:ℚ)^o * A + c) / 3^(K + o) - c / 3^(K + o) := by
      rw [pow_add]; field_simp; ring
    have eAt : (At:ℚ) / 3^Kt
        = ((3:ℚ)^ot * At + ct) / 3^(Kt + ot) - ct / 3^(Kt + ot) := by
      rw [pow_add]; field_simp; ring
    rw [eA, eAt, heq, ← hpow]; ring
  rw [key]
  calc |ct / 3^(Kt + ot) - c / 3^(K + o)|
      ≤ |ct| / 3^(Kt + ot) + |c| / 3^(K + o) := by
        rw [pow_add, pow_add]
        have h1 : |ct / ((3:ℚ)^Kt * 3^ot)| = |ct| / (3^Kt * 3^ot) := by
          rw [abs_div, abs_of_pos (mul_pos h3Kt h3ot)]
        have h2 : |c / ((3:ℚ)^K * 3^o)| = |c| / (3^K * 3^o) := by
          rw [abs_div, abs_of_pos (mul_pos h3K h3o)]
        calc |ct / ((3:ℚ)^Kt * 3^ot) - c / (3^K * 3^o)|
            ≤ |ct / ((3:ℚ)^Kt * 3^ot)| + |c / (3^K * 3^o)| :=
              abs_sub _ _
          _ = |ct| / (3^Kt * 3^ot) + |c| / (3^K * 3^o) := by rw [h1, h2]
    _ ≤ 2^d * (1 / 3^K + 1 / 3^Kt) := by
        rw [pow_add, pow_add]
        have e1 : |ct| / ((3:ℚ)^Kt * 3^ot) ≤ 2^d / 3^Kt := by
          rw [div_le_iff₀ (by positivity : (0:ℚ) < 3^Kt * 3^ot)]
          calc |ct| ≤ 2^d * 3^ot := hct
            _ = 2^d / 3^Kt * (3^Kt * 3^ot) := by field_simp
        have e2 : |c| / ((3:ℚ)^K * 3^o) ≤ 2^d / 3^K := by
          rw [div_le_iff₀ (by positivity : (0:ℚ) < 3^K * 3^o)]
          calc |c| ≤ 2^d * 3^o := hc
            _ = 2^d / 3^K * (3^K * 3^o) := by field_simp
        have : 2^d / (3:ℚ)^Kt + 2^d / 3^K
            = 2^d * (1 / 3^K + 1 / 3^Kt) := by ring
        linarith only [e1, e2, this]

/-- Slope exponents at contact differ by at most the depth. -/
theorem slope_diff_le {K Kt o ot d : ℕ}
    (hK : K + o = Kt + ot) (ho : o ≤ d) (hot : ot ≤ d) :
    K ≤ Kt + d ∧ Kt ≤ K + d := by omega

/-- Single-endpoint bridge tautology: if one endpoint's evolved
state equals both buyer sides' evolved states (at ancestor-compatible
prefixes, transported to a common deeper prefix), the two sides are
already equal: the prefix was already closed. A useful bridge must
therefore be lo contacting one side and hi the other. -/
theorem single_endpoint_tautology {α : Type*} {side0 side1 endpoint : α}
    (h0 : endpoint = side0) (h1 : endpoint = side1) :
    side0 = side1 := h0.symm.trans h1

/-- Lo+hi bridge equation form: both endpoint contacts at a common
prefix. This is the simultaneous system a useful bridge must satisfy. -/
theorem lo_hi_bridge {e d a s B0 B1 r : ℕ}
    (hlo : shortcutStep^[e + d] (a + s * r)
      = shortcutStep^[32 + d] (B0 + B1 * r))
    (hhi : shortcutStep^[e + d] (9 * (a + s * r) - 1)
      = shortcutStep^[32 + d] (9 * (B0 + B1 * r) - 1)) :
    shortcutStep^[e + d] (a + s * r)
        = shortcutStep^[32 + d] (B0 + B1 * r)
      ∧ shortcutStep^[e + d] (9 * (a + s * r) - 1)
        = shortcutStep^[32 + d] (9 * (B0 + B1 * r) - 1) :=
  ⟨hlo, hhi⟩

end CollatzConjecture.BridgeTautologyDelta
