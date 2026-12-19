import Mathlib

/-!
Flat-share factorization identity
(lean-9627f11de2e7, source thinking-c dfd7 n-4a21780bf7).

Up channel (a, b) = (0, 1) from the pool cell o = omin + 1,
op = o: the o-coordinate lands on the new boundary o = omin'
iff omin' = omin + 1, and for odd e the next e-coordinate
e2 = (3e + 1) / 2 is even iff e = 1 mod 4.  The mass identity
flat mass = P * A1 with flat share P * (A1 / A) * (A / M) is
pure field algebra under A, M nonzero.  Identification of
P, A1, A, M with DP masses is an explicit hypothesis of the
consumer, not asserted here.
-/

namespace FlatShareFactorization

/-- Pool cell o = omin + 1 lands on the new boundary o = omin'
iff omin jumps by exactly one: omin' = omin + 1. -/
theorem pool_lands_boundary_iff_jump (o omin omin' : ℤ)
    (ho : o = omin + 1) :
    o = omin' ↔ omin' = omin + 1 := by omega

/-- Up channel (0, 1) from op = o: op2 = op + 1 = o + 1, and
the gap d2 = op2 - o2 with o2 = o equals 1. -/
theorem up_channel_gap (o op : ℤ) (hop : op = o) :
    op + 1 = o + 1 ∧ (op + 1) - o = 1 := by omega

/-- For odd e, e2 = (3e + 1) / 2 is even iff e = 1 mod 4.
Stated with e = 2t + 1 and e2 = 3t + 2 to avoid division. -/
theorem e2_even_iff_e_one_mod_four (t : ℤ) :
    Even (3 * t + 2) ↔ (2 * t + 1) % 4 = 1 := by
  constructor
  · rintro ⟨s, hs⟩
    omega
  · intro h
    have ht2 : t % 2 = 0 := by omega
    obtain ⟨s, hs⟩ : (2 : ℤ) ∣ t := Int.dvd_of_emod_eq_zero ht2
    exact ⟨3 * s + 1, by omega⟩

/-- Division form: for odd e, (3e + 1) / 2 even iff e % 4 = 1,
where the division is exact since 3e + 1 is even. -/
theorem e2_div_even_iff (e : ℤ) (he : Odd e) :
    Even ((3 * e + 1) / 2) ↔ e % 4 = 1 := by
  obtain ⟨t, ht⟩ := he
  have h1 : (3 * e + 1) / 2 = 3 * t + 2 := by omega
  have h2 : e % 4 = 1 ↔ (2 * t + 1) % 4 = 1 := by omega
  rw [h1, h2]
  exact e2_even_iff_e_one_mod_four t

/-- Flat-share factorization: P * A1 / M = P * (A1 / A) * (A / M)
for A, M nonzero.  With flat mass = P * A1 this separates the
settled ratio A1 / A from the drift ratio A / M. -/
theorem flat_share_factorization (P A1 A M : ℝ)
    (hA : A ≠ 0) (hM : M ≠ 0) :
    P * A1 / M = P * (A1 / A) * (A / M) := by
  field_simp

/-- Named form: if flatMass = P * A1 then the flat share
flatMass / M equals P * (A1 / A) * (A / M). -/
theorem flat_share_of_mass (flatMass P A1 A M : ℝ)
    (hmass : flatMass = P * A1) (hA : A ≠ 0) (hM : M ≠ 0) :
    flatMass / M = P * (A1 / A) * (A / M) := by
  rw [hmass]
  exact flat_share_factorization P A1 A M hA hM

#print axioms pool_lands_boundary_iff_jump
#print axioms up_channel_gap
#print axioms e2_even_iff_e_one_mod_four
#print axioms e2_div_even_iff
#print axioms flat_share_factorization
#print axioms flat_share_of_mass

end FlatShareFactorization
