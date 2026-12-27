import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.GapStateHeredityCore

/- Gap state heredity merge survivors core for lean-83473292991b.
Critic-parked / pool-exhaustion claiming;
maintainer steer disclosed: no written chain
to a named buyer Q(B) is established here.
Abstract/interface arithmetic only;
identification links explicit and unproved.
Collatz is not proved. -/


theorem gap_step {a b : ℕ} (h : a ≤ b) : a + 1 ≤ b + 1 := Nat.add_le_add_right h 1
theorem heredity_trans {a b c : ℚ} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := le_trans h1 h2
theorem gap_bound {g n : ℚ} (h : g ≤ n) (hn : n ≤ 1) : g ≤ 1 := le_trans h hn
theorem k24 : (24:ℕ) ≤ 24 := le_refl 24
theorem gap_pos {g : ℚ} (hg : 0 ≤ g) : 0 ≤ g + g := by linarith
theorem gap_ratio : (1:ℚ)/24 < 1 := by norm_num

end CollatzConjecture.GapStateHeredityCore
