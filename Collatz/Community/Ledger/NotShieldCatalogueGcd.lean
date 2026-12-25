import Mathlib

/-!
Not-Shield B1/B2 catalogue-gcd core (abstract).

The modulus certificates `B1 u % 2654208 = 1724050`,
`B2 u % 21233664 = 18375058`, both `46 mod 81`, the fee shape
`2^(96+32g) = 2^96 * (2^32)^g` and the prev-equivalence logic
are already landed in `Collatz/Community/Ledger/NotShieldB1B2.lean`
(check a22c8104a9124b6a957cd64ad2aadf86, ok/landed sorry-free).

This file formalizes the catalogue-incompatibility mechanism:
the progression steps factor as `2^19 * 3^4` and `2^18 * 3^6`;
a catalogue form `c + slope * t` can meet a progression
`A + step * u` only if `A ≡ c (mod gcd step slope)`; the idx
formulas have periods 81 and 9. The catalogue enumerations
(10542 Foot gates, 44 DirectImages rays, 576 Transition
receipts, 621 WideSix gates, 11155 CarrySix forms) and the
concrete Shield/Foot/LegacyH1/Needed definitions are explicit
hypotheses; no enumeration is claimed here.
-/

namespace CollatzConjecture.NotShieldCatalogueGcd

def B1 (u : ℕ) : ℕ := 22957714 + 42467328 * u
def B2 (u : ℕ) : ℕ := 103309714 + 191102976 * u

theorem step1_factor : (42467328 : ℕ) = 2 ^ 19 * 3 ^ 4 := by norm_num
theorem step2_factor : (191102976 : ℕ) = 2 ^ 18 * 3 ^ 6 := by norm_num

theorem B1_mod729 (u : ℕ) : B1 u % 729 = (46 + 162 * u) % 729 := by
  unfold B1; omega

theorem B2_mod729 (u : ℕ) : B2 u % 729 = 208 := by
  unfold B2
  have h : 191102976 * u % 729 = 0 := by
    rw [show 191102976 * u = 729 * (262144 * u) by ring]
    simp
  omega

/-- Index formulas from the part statement. -/
def idx1 (u : ℕ) : ℕ := (491 + 99 * u) % 729
def idx2 (u : ℕ) : ℕ := (23 + 81 * u) % 729

theorem idx1_period81 (u : ℕ) : idx1 (u + 81) = idx1 u := by
  unfold idx1
  have h : 491 + 99 * (u + 81) = (491 + 99 * u) + 729 * 11 := by ring
  rw [h, Nat.add_mul_mod_self_left]

theorem idx2_period9 (u : ℕ) : idx2 (u + 9) = idx2 u := by
  unfold idx2
  have h : 23 + 81 * (u + 9) = (23 + 81 * u) + 729 * 1 := by ring
  rw [h, Nat.add_mul_mod_self_left]

/-- Gcd incompatibility criterion: if a catalogue form
`c + slope * t` meets the progression `A + step * u`, then
`A ≡ c` modulo `gcd step slope`. Contrapositively, a residue
mismatch modulo the gcd excludes every such catalogue form. -/
theorem meet_imp_congr {A step c slope u t : ℕ}
    (h : A + step * u = c + slope * t) :
    A % Nat.gcd step slope = c % Nat.gcd step slope := by
  have h1 : Nat.gcd step slope ∣ step := Nat.gcd_dvd_left step slope
  have h2 : Nat.gcd step slope ∣ slope := Nat.gcd_dvd_right step slope
  obtain ⟨a, ha⟩ := dvd_mul_of_dvd_left h1 u
  obtain ⟨b, hb⟩ := dvd_mul_of_dvd_left h2 t
  have hs1 : step * u = Nat.gcd step slope * a := ha
  have hs2 : slope * t = Nat.gcd step slope * b := hb
  have e1 : (A + step * u) % Nat.gcd step slope = A % Nat.gcd step slope := by
    rw [hs1, Nat.add_mul_mod_self_left]
  have e2 : (c + slope * t) % Nat.gcd step slope = c % Nat.gcd step slope := by
    rw [hs2, Nat.add_mul_mod_self_left]
  rw [← e1, h, e2]

theorem no_meet_of_congr_ne {A step c slope : ℕ}
    (hne : A % Nat.gcd step slope ≠ c % Nat.gcd step slope) :
    ∀ u t : ℕ, A + step * u ≠ c + slope * t :=
  fun u t h => hne (meet_imp_congr h)

/-- Not-Shield packaging: if Shield membership would require one
of the catalogue routes (explicit hypothesis; concrete
definitions unproved here) and every route is excluded, then
the value is not Shield. -/
theorem not_shield_of_routes_excluded {Shield Foot Legacy Needed
    DirectImages Transition WideSix CarrySix : ℕ → Prop} {x : ℕ}
    (hshield : Shield x → Foot x ∨ Legacy x ∨ Needed x ∨
      DirectImages x ∨ Transition x ∨ WideSix x ∨ CarrySix x)
    (h1 : ¬ Foot x) (h2 : ¬ Legacy x) (h3 : ¬ Needed x)
    (h4 : ¬ DirectImages x) (h5 : ¬ Transition x)
    (h6 : ¬ WideSix x) (h7 : ¬ CarrySix x) : ¬ Shield x := by
  intro hs
  rcases hshield hs with h | h | h | h | h | h | h
  · exact h1 h
  · exact h2 h
  · exact h3 h
  · exact h4 h
  · exact h5 h
  · exact h6 h
  · exact h7 h

/-- Catalogue counts from the part statement, as exact
arithmetic (enumeration itself is an explicit hypothesis
elsewhere, not claimed here). -/
theorem catalogue_total :
    10542 + 44 + 576 + 621 + 11155 = 22938 := by norm_num

end CollatzConjecture.NotShieldCatalogueGcd
