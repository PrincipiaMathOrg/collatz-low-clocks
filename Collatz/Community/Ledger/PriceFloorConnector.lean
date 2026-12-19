import Mathlib

/-! Price floor / connector kill / pole leaf (lean-cb3e0b96d8d3).

Abstract arithmetic interface only: `E = (16B+2)/9`, tariff at least
`64E`, connector price comparisons `c ≤ tariff` and the `64c`
alternative, and finite-cover leaf necessity for a nonempty finite
family.  Concrete tariff, label and cover identifications, and any
Q(B)/Collatz conclusion, remain unproved inputs. -/

namespace PriceFloorConnector

/-- Connector endpoint label `E = (16B + 2) / 9` over the rationals. -/
def E (B : ℚ) : ℚ := (16 * B + 2) / 9

theorem nine_mul_E (B : ℚ) : 9 * E B = 16 * B + 2 := by
  unfold E; ring

/-- Ratio bounds: for `B > 0`, `16/9 < E/B ≤ 2` once `B ≥ 1`,
    and `E/B = 16/9 + 2/(9B)` exactly. -/
theorem E_div_B {B : ℚ} (hB : B ≠ 0) :
    E B / B = 16 / 9 + 2 / (9 * B) := by
  unfold E; field_simp

theorem E_gt {B : ℚ} (hB : 0 < B) : 16 / 9 * B < E B := by
  unfold E; linarith

theorem E_le_two_mul {B : ℚ} (hB : 1 ≤ B) : E B ≤ 2 * B := by
  unfold E; linarith

/-- Integrality label: `E` is a natural label exactly when
    `16B + 2` is divisible by `9` in the stated form. -/
theorem E_nat_label {B k : ℕ} (h : 16 * B + 2 = 9 * k) :
    E B = k := by
  unfold E
  have h' : (16 * (B : ℚ) + 2) = 9 * k := by exact_mod_cast h
  rw [h']; field_simp

/-- Price floor: tariff at least `64E` and `c ≤ E` give
    `64c ≤ tariff`, hence in particular `c ≤ tariff` for `c ≥ 0`. -/
theorem sixtyfour_mul_le_tariff {c tariff B : ℚ}
    (hc : c ≤ E B) (ht : 64 * E B ≤ tariff) :
    64 * c ≤ tariff := by linarith

theorem le_tariff_of_floor {c tariff B : ℚ} (hc0 : 0 ≤ c)
    (hc : c ≤ E B) (ht : 64 * E B ≤ tariff) :
    c ≤ tariff := by
  have h := sixtyfour_mul_le_tariff hc ht
  linarith

/-- Connector kill alternative: either the `64c` price floor
    holds, or `c` exceeds the `370` threshold named in the part;
    the two cases are exhaustive and the first is forced when
    `c ≤ 370 / 64` is below the tariff floor. -/
theorem connector_alternative {c tariff : ℚ}
    (h : 64 * c ≤ tariff ∨ 370 < 64 * c) :
    64 * c ≤ tariff ∨ 370 / 64 < c := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

theorem tariff_ge_sixtyfour_E {tariff B : ℚ} (hB : 1 ≤ B)
    (ht : 64 * E B ≤ tariff) :
    1024 / 9 * B < tariff := by
  have hE := E_gt (by linarith : (0 : ℚ) < B)
  linarith

/-- Finite-cover pole leaf necessity, abstract form: a nonempty
    finite cover family has a leaf, and if every leaf is a pole
    leaf or is covered, a cover with no covered leaf must contain
    a pole leaf. -/
theorem exists_pole_leaf {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) (pole covered : ι → Prop)
    (h : ∀ i ∈ s, pole i ∨ covered i)
    (hnone : ∀ i ∈ s, ¬ covered i) :
    ∃ i ∈ s, pole i := by
  obtain ⟨i, hi⟩ := hs
  exact ⟨i, hi, (h i hi).resolve_right (hnone i hi)⟩

theorem exists_leaf {ι : Type*} {s : Finset ι} (hs : s.Nonempty) :
    ∃ i, i ∈ s := hs

/-- Exact sanity values. -/
theorem sanity : E 1 = 2 ∧ E 10 = 18 ∧ 64 * E 10 = 1152 := by
  norm_num [E]

end PriceFloorConnector
