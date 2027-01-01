import Mathlib.Tactic

/-!
Gate-hit t-separation, conditional interface form.

The part goal states: the H=0 family meets C(1,11) iff `t ≥ 11`, or
shallow with `t ≥ s_min` and a unit congruence; fraction bounds `1/162`
etc., interfaces explicit.

The definition bodies for gate-hit / H=0 family / meets / C(1,11) /
`s_min` are not present in the part goal or its linked notes
(missing-interface note n-7852e246d1), so they are NOT invented here.
Instead `Meets` is an abstract proposition and the criterion itself is
an explicit hypothesis `hcrit`.  Everything below is proved from that
hypothesis alone: the t-separation consequences and the `1/162`
fraction arithmetic.  Discharging `hcrit` for the concrete family
remains the unproved input.
-/

namespace GateHitTSeparation

/-- Deep case: `t ≥ 11` meets, given the criterion hypothesis. -/
theorem meets_of_t_ge_11 {Meets : Prop} {t sMin r m : ℕ}
    (hcrit : Meets ↔ 11 ≤ t ∨ (sMin ≤ t ∧ t % m = r))
    (ht : 11 ≤ t) : Meets :=
  hcrit.mpr (Or.inl ht)

/-- Shallow case: `t ≥ s_min` with the unit congruence meets. -/
theorem meets_of_shallow {Meets : Prop} {t sMin r m : ℕ}
    (hcrit : Meets ↔ 11 ≤ t ∨ (sMin ≤ t ∧ t % m = r))
    (hs : sMin ≤ t) (hc : t % m = r) : Meets :=
  hcrit.mpr (Or.inr ⟨hs, hc⟩)

/-- Separation below both thresholds: `t < 11` and `t < s_min` cannot meet. -/
theorem not_meets_of_lt_both {Meets : Prop} {t sMin r m : ℕ}
    (hcrit : Meets ↔ 11 ≤ t ∨ (sMin ≤ t ∧ t % m = r))
    (ht : t < 11) (hs : t < sMin) : ¬ Meets := by
  intro h
  rcases hcrit.mp h with h1 | ⟨h2, -⟩
  · omega
  · omega

/-- Separation by congruence: shallow-range `t < 11` failing the unit
congruence cannot meet. -/
theorem not_meets_of_congruence_fail {Meets : Prop} {t sMin r m : ℕ}
    (hcrit : Meets ↔ 11 ≤ t ∨ (sMin ≤ t ∧ t % m = r))
    (ht : t < 11) (hc : t % m ≠ r) : ¬ Meets := by
  intro h
  rcases hcrit.mp h with h1 | ⟨-, h2⟩
  · omega
  · exact hc h2

/-- Contrapositive packaging: non-meeting forces `t < 11` and
(`t < s_min` or the congruence fails). -/
theorem t_lt_11_and_sep_of_not_meets {Meets : Prop} {t sMin r m : ℕ}
    (hcrit : Meets ↔ 11 ≤ t ∨ (sMin ≤ t ∧ t % m = r))
    (h : ¬ Meets) : t < 11 ∧ (t < sMin ∨ t % m ≠ r) := by
  constructor
  · by_contra ht
    exact h (meets_of_t_ge_11 hcrit (Nat.le_of_not_lt ht))
  · by_cases hs : sMin ≤ t
    · right
      intro hc
      exact h (meets_of_shallow hcrit hs hc)
    · left
      omega

/-- Meeting with `t < 11` forces the shallow data. -/
theorem shallow_of_meets_lt_11 {Meets : Prop} {t sMin r m : ℕ}
    (hcrit : Meets ↔ 11 ≤ t ∨ (sMin ≤ t ∧ t % m = r))
    (h : Meets) (ht : t < 11) : sMin ≤ t ∧ t % m = r := by
  rcases hcrit.mp h with h1 | h2
  · omega
  · exact h2

/-- Fraction bound arithmetic: a `1/162` cap leaves `161/162` complement. -/
theorem complement_of_cap {x : ℝ} (hx : x ≤ 1 / 162) :
    161 / 162 ≤ 1 - x := by linarith

/-- Two `1/162`-capped pieces total at most `1/81`. -/
theorem two_caps {x y : ℝ} (hx : x ≤ 1 / 162) (hy : y ≤ 1 / 162) :
    x + y ≤ 1 / 81 := by linarith

/-- Eleven `1/162`-capped pieces total at most `11/162 < 1/14`. -/
theorem eleven_caps {x : ℝ} (hx : x ≤ 11 * (1 / 162)) :
    x ≤ 11 / 162 ∧ x < 1 / 14 := by
  constructor <;> linarith

/-- The `1/162` scale in lowest terms against the deep threshold 11:
`11/162` is the shallow window share when each of 11 classes is capped. -/
theorem scale_identities :
    (1 : ℝ) / 162 + 161 / 162 = 1 ∧ (2 : ℝ) / 162 = 1 / 81 ∧
      (11 : ℝ) / 162 < 1 / 14 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end GateHitTSeparation

#print axioms GateHitTSeparation.meets_of_t_ge_11
#print axioms GateHitTSeparation.not_meets_of_lt_both
#print axioms GateHitTSeparation.t_lt_11_and_sep_of_not_meets
