import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Threshold-4 surplus-frequency spec (lean-505793b5e5d2).

Conditional interface only. The frequency bound
`R ≤ 0.10 * G`, `D ≤ 0.20 * G` is an explicit hypothesis and is
NOT asserted here. The accounting identity
`S = L * (G + R) + D - rho - boundary + cleanup`
(with `L` standing for `log₂ 3`, bounded by `1.59` as a hypothesis)
is likewise an explicit input, following notes n-858525d558.
Identification of `R, D, S` with the threshold-4 strategy quantities,
the frequency bound for both cosets `c₀ ∈ {1, 2}`, and the callbacks
to `noDivergentOrbit` / `noNontrivialCycle` remain unproved links.
-/

namespace Threshold4SurplusSpec

/-- The unproved surplus-frequency hypothesis, stated for all `G`.
This is a definition of the hypothesis, not an assertion of it. -/
def FrequencyBound (R D : ℕ → ℝ) : Prop :=
  ∀ G : ℕ, R G ≤ (G : ℝ) / 10 ∧ D G ≤ (G : ℝ) / 5

/-- Conditional merger bound: frequency bound plus accounting identity
implies `S ≤ 2 * G + 62`, including a cleanup term of at most `62`. -/
theorem merger_le {G R D S L rho boundary cleanup : ℝ}
    (hG : 0 ≤ G) (hR0 : 0 ≤ R)
    (hR : R ≤ G / 10) (hD : D ≤ G / 5)
    (hL0 : 0 ≤ L) (hL : L ≤ 159 / 100)
    (hrb : 0 ≤ rho + boundary) (hclean : cleanup ≤ 62)
    (hid : S = L * (G + R) + D - rho - boundary + cleanup) :
    S ≤ 2 * G + 62 := by
  have hGR : G + R ≤ G + G / 10 := by linarith
  have hprod : L * (G + R) ≤ (159 / 100) * (G + G / 10) :=
    mul_le_mul hL hGR (by linarith) (by norm_num)
  rw [hid]
  linarith

/-- All-`G` form: under the (unasserted) frequency bound and the
accounting identity at each `G`, the merger bound holds at each `G`. -/
theorem merger_le_of_frequencyBound {R D S : ℕ → ℝ} {L : ℝ}
    (hfreq : FrequencyBound R D)
    (hL0 : 0 ≤ L) (hL : L ≤ 159 / 100)
    (hR0 : ∀ G : ℕ, 0 ≤ R G)
    (hid : ∀ G : ℕ, ∃ rho boundary cleanup : ℝ,
      0 ≤ rho + boundary ∧ cleanup ≤ 62 ∧
      S G = L * ((G : ℝ) + R G) + D G - rho - boundary + cleanup) :
    ∀ G : ℕ, S G ≤ 2 * (G : ℝ) + 62 := by
  intro G
  obtain ⟨hR, hD⟩ := hfreq G
  obtain ⟨rho, boundary, cleanup, hrb, hclean, hSG⟩ := hid G
  exact merger_le (by positivity) (hR0 G) hR hD hL0 hL hrb hclean hSG

#print axioms merger_le
#print axioms merger_le_of_frequencyBound

end Threshold4SurplusSpec
