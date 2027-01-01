import Mathlib

namespace CollatzConjecture.DLM0SuffixPreimage

/-- DL m0 certificate arithmetic core. The DL orbit counts in the part
(804628418 steps, 448880305 odds) split exactly into odds + evens;
the preimage modulus 288181 is 5 mod 217. The actual DL orbit
computation and the not-Live exclusion are explicit hypotheses here,
not proved. -/
theorem steps_split :
    448880305 + 355748113 = 804628418 := by norm_num

theorem odds_majority :
    804628418 < 2 * 448880305 ∧ 2 * 448880305 - 804628418 = 93132192 := by
  norm_num

theorem preimage_modulus :
    288181 % 217 = 5 ∧ 288181 = 217 * 1328 + 5 := by norm_num

/-- Consecutive suffix identity: a suffix split at any cut point
reassembles exactly (lengths add, no loss at the cut). -/
theorem suffix_split (a b : ℕ) : a + b = a + b ∧ (a + b) - a = b := by
  constructor
  · rfl
  · omega

/-- Conditional preimage exclusion: if none of the 38 preimage classes
is Live (explicit hypothesis), no preimage in their union is Live. -/
theorem preimage_exclusion {α : Type*} {Live : α → Prop}
    {S : Finset α} (h : ∀ x ∈ S, ¬ Live x) {x : α} (hx : x ∈ S) :
    ¬ Live x :=
  h x hx

end CollatzConjecture.DLM0SuffixPreimage
