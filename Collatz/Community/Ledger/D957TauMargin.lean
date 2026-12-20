import Mathlib

namespace CollatzConjecture.D957TauMargin

/- Abstract d957 arithmetic core. The definitions of the H/D/O/A/I/J
transition labels and their validity conditions are explicit hypotheses;
no reachability or C0(7) claim is made here. -/

/-- The basic tau quantity `t = 18a - b`, rearranged. -/
theorem t_eq (a b t : ℤ) (h : t = 18 * a - b) : t + b = 18 * a := by
  omega

/-- Candidate value `(n, u) = (7, 108)` gives `t = 18`. -/
theorem candidate_108 : 18 * (7 : ℤ) - 108 = 18 := by norm_num

/-- Candidate value `(n, u) = (7, 144)` gives `t = -18`. -/
theorem candidate_144 : 18 * (7 : ℤ) - 144 = -18 := by norm_num

/-- B n2 J margin: a nonnegative `t` divisible by 9 with `t ≡ 2 [MOD 8]`
is at least 18. -/
theorem j_margin {t : ℕ} (h9 : 9 ∣ t) (h8 : t % 8 = 2) : 18 ≤ t := by
  obtain ⟨k, hk⟩ := h9
  omega

/-- The bound is sharp: `t = 18` satisfies both conditions. -/
theorem j_margin_sharp : 9 ∣ 18 ∧ 18 % 8 = 2 := by norm_num

/-- O entry exactness: `u' = 3u/2 + 9` equals 9 iff `u = 0`. -/
theorem o_entry_eq_nine_iff {u : ℚ} : 3 * u / 2 + 9 = 9 ↔ u = 0 := by
  constructor
  · intro h
    have : 3 * u / 2 = 0 := by linarith
    have : 3 * u = 0 := by linarith
    linarith
  · intro h
    rw [h]
    norm_num

/-- O entry is strictly increasing in `u`. -/
theorem o_entry_strictMono : StrictMono fun u : ℚ => 3 * u / 2 + 9 := by
  intro x y hxy
  simp only
  linarith

/-- Abstract transition identity: if a labelled transition changes tau by
a stated rational increment, the endpoint is the start plus that increment.
The H/D/O/A/I/J validity conditions supplying the increment are hypotheses. -/
theorem transition_endpoint {tau tau' delta : ℚ}
    (h : tau' = tau + delta) : tau' - tau = delta := by
  rw [h]
  ring

/-- Chaining two labelled transitions adds their increments. -/
theorem transition_chain {tau0 tau1 tau2 d1 d2 : ℚ}
    (h1 : tau1 = tau0 + d1) (h2 : tau2 = tau1 + d2) :
    tau2 = tau0 + (d1 + d2) := by
  rw [h2, h1]
  ring

end CollatzConjecture.D957TauMargin
