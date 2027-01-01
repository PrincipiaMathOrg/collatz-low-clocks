import Mathlib.Tactic

-- 19,683-helper Slice forest, eighth staged slice
-- (lean-c89a5f345182; seven prior SliceForest slices landed).
-- Distinct exact B(u) residue arithmetic and depth-reduction
-- interfaces with hypotheses explicit.
-- NOT established: actual 19,683-helper forest, all-prefix
-- depth-90 closure, Interior depth-65 sufficiency, Shield
-- budget, global/low-byte counts, held-out branch.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.SliceForestPrefixCore

def buyerB (u : ℕ) : ℕ := 1192762830610 + 2348273369088 * u

theorem buyerB_five : buyerB 5 = 12934129676050 := by
  norm_num [buyerB]

/-- Fixed residue mod 27 for every u (slope divisible by 27). -/
theorem buyerB_mod27 (u : ℕ) : buyerB u % 27 = 19 := by
  unfold buyerB
  omega

theorem depth_arithmetic :
    19683 = 3 ^ 9 ∧ 90 - 65 = 25 ∧ 90 = 65 + 25 ∧
    19683 * 3 = 59049 := by
  norm_num

/-- Depth-reduction composition form: a 90→65 comparison and a
    65→bound comparison compose; both are explicit inputs. -/
theorem depth_reduction_form {r90 r65 bound : ℕ}
    (h1 : r90 ≤ r65) (h2 : r65 ≤ bound) :
    r90 ≤ bound :=
  le_trans h1 h2

/-- Strict rank decrease form: a strict 90<65 comparison plus
    a non-strict bound gives a strict bound. -/
theorem depth_strict_form {r90 r65 bound : ℕ}
    (h1 : r90 < r65) (h2 : r65 ≤ bound) :
    r90 < bound :=
  lt_of_lt_of_le h1 h2

/-- All-prefix interface: pointwise closure at every prefix
    from an explicit uniform hypothesis. Form only. -/
theorem all_prefix_form {P : ℕ → Prop}
    (h : ∀ n, P n) (n : ℕ) :
    P n :=
  h n

/-- Held-out branch interface: closure of the main branch and
    the held-out branch jointly, neither derived. -/
theorem held_out_form {main held : Prop}
    (hmain : main) (hheld : held) :
    main ∧ held :=
  ⟨hmain, hheld⟩

end CollatzConjecture.SliceForestPrefixCore
