import Mathlib.Tactic

/-!
Intercept bound / excess-odds congruence, conditional form.

Source note n-2e0df1d605 states only: "Intercept tangent cap1e-5,
excess odds merger E<=0 subsidy residual", toward a StepOnS merger
certificate.  The Lemmas 1-3 / H20 bridge definitions are absent from
the goal and note, so the bridge conclusion is an explicit hypothesis
`hbridge`, not invented.  Proved here from the stated caps alone:
intercept-cap consequences, excess-odds subsidy sign arithmetic, and
the congruence interface packaging.
-/

namespace InterceptExcessOdds

/-- Lemma 1 (intercept cap): `|a| ≤ 1/100000` bounds `a` both ways and
its square by `1/10^10`. -/
theorem intercept_cap {a : ℝ} (ha : |a| ≤ 1 / 100000) :
    -(1 / 100000) ≤ a ∧ a ≤ 1 / 100000 ∧ a ^ 2 ≤ 1 / 10000000000 := by
  rw [abs_le] at ha
  refine ⟨ha.1, ha.2, ?_⟩
  nlinarith [sq_nonneg (a - 1 / 100000), sq_nonneg (a + 1 / 100000)]

/-- Two capped intercepts sum to at most `2/100000 = 1/50000` in
absolute value. -/
theorem intercept_cap_add {a b : ℝ}
    (ha : |a| ≤ 1 / 100000) (hb : |b| ≤ 1 / 100000) :
    |a + b| ≤ 1 / 50000 := by
  calc |a + b| ≤ |a| + |b| := abs_add_le a b
    _ ≤ 1 / 100000 + 1 / 100000 := add_le_add ha hb
    _ = 1 / 50000 := by norm_num

/-- Lemma 2 (excess odds): `E ≤ 0` makes the subsidy `-E` nonnegative
and exactly cancelling. -/
theorem excess_odds_subsidy {E : ℝ} (hE : E ≤ 0) :
    0 ≤ -E ∧ E + (-E) = 0 := ⟨by linarith, by ring⟩

/-- Nonnegative price times nonpositive excess odds is nonpositive:
the merger term needs no positive subsidy beyond `-E`. -/
theorem excess_odds_priced {E p : ℝ} (hE : E ≤ 0) (hp : 0 ≤ p) :
    p * E ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos hp hE

/-- If the priced excess is covered by a subsidy `s` and `E ≤ 0`,
then `E + s ≤ s`: excess odds never increase the required subsidy. -/
theorem excess_odds_no_increase {E s : ℝ} (hE : E ≤ 0) :
    E + s ≤ s := by linarith

/-- Lemma 3 (congruence interface): an excess count `e` in a fixed
residue class `e % m = r` with `r < m` and `e ≤ r` must equal `r`;
below the residue representative there is no smaller member. -/
theorem congruence_minimal {e m r : ℕ} (hm : 0 < m) (hr : r < m)
    (hc : e % m = r) (he : e ≤ r) : e = r := by
  rcases Nat.lt_or_ge e m with h | h
  · rw [Nat.mod_eq_of_lt h] at hc
    omega
  · omega

/-- Congruence members are separated: distinct members of one residue
class differ by at least the modulus. -/
theorem congruence_separation {e f m r : ℕ} (hm : 0 < m)
    (he : e % m = r) (hf : f % m = r) (hlt : e < f) :
    e + m ≤ f := by
  have h1 : e ≡ f [MOD m] := by show e % m = f % m; rw [he, hf]
  have h2 : m ∣ f - e := (Nat.modEq_iff_dvd' (Nat.le_of_lt hlt)).mp h1
  rcases h2 with ⟨k, hk⟩
  rcases k with _ | k
  · simp at hk; omega
  · rw [Nat.mul_succ] at hk; omega

/-- H20 bridge packaging: from the intercept cap, excess-odds sign,
and an explicit bridge hypothesis, the bridge conclusion follows.
Discharging `hbridge` for the concrete merger remains unproved. -/
theorem bridge_of_caps {a E : ℝ} {Bridge : Prop}
    (ha : |a| ≤ 1 / 100000) (hE : E ≤ 0)
    (hbridge : |a| ≤ 1 / 100000 → E ≤ 0 → Bridge) : Bridge :=
  hbridge ha hE

end InterceptExcessOdds
