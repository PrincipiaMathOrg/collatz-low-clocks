import Mathlib

namespace CollatzConjecture.CoveredDisjunctObstruction

/-- Witness obstruction core: if a live witness `w` lies below the
owner bound `B` and its fee is at least the owner fee, the Covered
universal `∀ c, Live c → c < B → fee c < fee B` cannot hold. -/
theorem covered_cannot_fire {Live : ℕ → Prop} {fee : ℕ → ℕ}
    {w B : ℕ} (hw : Live w) (hwB : w < B) (hfee : fee B ≤ fee w) :
    ¬ ∀ c : ℕ, Live c → c < B → fee c < fee B := by
  intro h
  have := h w hw hwB
  omega

/-- Fee comparison instance shape: owner fee `2^65` is at most
witness fee `2^807`, exact by monotonicity of powers of two. -/
theorem fee_pow_le : 2 ^ 65 ≤ 2 ^ 807 :=
  Nat.pow_le_pow_right (by norm_num) (by norm_num)

/-- Packaged form with the fee values as explicit hypotheses:
witness fee `2^807`, owner fee `2^65`, witness live and below
owner, hence Covered cannot fire at the owner. -/
theorem covered_cannot_fire_of_fees {Live : ℕ → Prop} {fee : ℕ → ℕ}
    {w B : ℕ} (hw : Live w) (hwB : w < B)
    (hfw : fee w = 2 ^ 807) (hfB : fee B = 2 ^ 65) :
    ¬ ∀ c : ℕ, Live c → c < B → fee c < fee B := by
  apply covered_cannot_fire hw hwB
  rw [hfw, hfB]
  exact fee_pow_le

end CollatzConjecture.CoveredDisjunctObstruction
