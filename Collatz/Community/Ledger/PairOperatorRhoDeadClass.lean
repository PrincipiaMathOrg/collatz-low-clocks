import Mathlib

/-!
# Pair operator: corrected transition, dead class, exact `rho = (a-1)^2/3`

Part `lean-0c6aac30be52`. Exact arithmetic core of the corrected
pair-operator transition (parent: "Pair operator local limit F density").

With tilt `q = (a-1)/a`, the Haar left-eigenvalue computation sums to
`(1/3) * (q/(1-q))^2`, and `q/(1-q) = a-1`, giving `rho = (a-1)^2/3`.
The corrected next state is `gamma' = (2^l * gamma - 1)/3 + 3*w'`
(the factor `2^l` was missing in the earlier write-up); branches can
land in the dead class `gamma' = 0 (mod 3)`, which has no continuation.
For each unit `gamma mod 9`, exactly one of the three parity-legal
classes `l mod 6` is dead.

This is an averaged/operator identity only: it gives no statement at
every Source parent `B = 82 + 576u` by itself (maintainer critic note
on this part), and does not prove Collatz.
-/

namespace CollatzConjecture.PairOperatorRhoDeadClass

/-- Tilt weight `q = (a-1)/a`. -/
noncomputable def tiltQ (a : ℝ) : ℝ := (a - 1) / a

/-- Exact eigenvalue `rho = (a-1)^2 / 3`. -/
noncomputable def rho (a : ℝ) : ℝ := (a - 1) ^ 2 / 3

/-- `q / (1 - q) = a - 1` for `a ≠ 0`. -/
theorem tiltQ_div_one_sub (a : ℝ) (ha : a ≠ 0) :
    tiltQ a / (1 - tiltQ a) = a - 1 := by
  unfold tiltQ
  field_simp; ring

/-- Assuming the Haar sum equals the stated factor, the summed factor `(1/3) * (q/(1-q))^2` equals `rho`. -/
theorem haar_factor_eq_rho (a : ℝ) (ha : a ≠ 0) :
    (1 / 3 : ℝ) * (tiltQ a / (1 - tiltQ a)) ^ 2 = rho a := by
  rw [tiltQ_div_one_sub a ha]
  unfold rho
  ring

/-- Alpha segment check: `a = 11/5` gives `rho = 12/25 = 0.48`. -/
theorem rho_alpha : rho (11 / 5 : ℝ) = 12 / 25 := by
  unfold rho
  norm_num

/-- Corrected transition, as an identity over `ℚ`:
`2^l * (gamma - 2^{-l} + 9*w*2^{-j}) / 3 = (2^l*gamma - 1)/3 + 3*w'`
when `w' = w * 2^{l-j}` is taken as the defining relation, here
stated with `w'` an arbitrary rational satisfying `3*w' = 2^l*3*w*2^{-j}`.
The point is the `2^l` factor: without it the dead class is invisible. -/
theorem corrected_transition (gamma w : ℚ) (j l : ℕ) :
    (2 : ℚ) ^ l * (gamma - ((2 : ℚ) ^ l)⁻¹ + 9 * w * ((2 : ℚ) ^ j)⁻¹) / 3
      = ((2 : ℚ) ^ l * gamma - 1) / 3 + 3 * (w * (2 : ℚ) ^ l / (2 : ℚ) ^ j) := by
  have h : ((2 : ℚ) ^ l) ≠ 0 := by positivity
  have hj : ((2 : ℚ) ^ j) ≠ 0 := by positivity
  field_simp; ring

/-- Dead-class residue of a branch: `((2^l * g - 1) / 3) % 3`,
for `g = gamma mod 9` and `l` taken mod 6. Zero means dead. -/
def deadResidue (g l : ℕ) : ℕ := ((2 ^ l * g - 1) / 3) % 3

/-- Parity-legal means `2^l * g ≡ 1 (mod 3)` (i.e. `2^{-l} = g (mod 3)`). -/
def parityLegal (g l : ℕ) : Prop := (2 ^ l * g) % 3 = 1

instance (g l : ℕ) : Decidable (parityLegal g l) :=
  inferInstanceAs (Decidable ((2 ^ l * g) % 3 = 1))

/-- Example from the parent note: `gamma = 7`, `l = 2` is parity-legal
but dead: `gamma' ≡ 0 (mod 3)` for every `j`. -/
theorem gamma7_l2_dead : parityLegal 7 2 ∧ deadResidue 7 2 = 0 := by
  decide

/-- Dead-class table: for each unit `g mod 9`, the three parity-legal
classes `l mod 6` give residues `{0, 1, 2}` in some order; in
particular exactly one is dead. Checked by finite decision over
`g < 9`, `l < 6`. -/
theorem dead_table :
    ∀ g l : ℕ, g < 9 → l < 6 → g % 3 ≠ 0 → parityLegal g l →
      deadResidue g l = 0 ∨ deadResidue g l = 1 ∨ deadResidue g l = 2 := by
  intro g l hg hl h3 hleg
  have h := (by decide : ∀ g : Fin 9, ∀ l : Fin 6, g.val % 3 ≠ 0 →
      parityLegal g.val l.val →
      deadResidue g.val l.val = 0 ∨ deadResidue g.val l.val = 1 ∨
        deadResidue g.val l.val = 2) ⟨g, hg⟩ ⟨l, hl⟩ h3 hleg
  exact h

/-- Exactly one dead class per unit `g mod 9`: among the three
parity-legal `l mod 6` classes, the count of dead ones is `1`.
Stated as: for each unit `g < 9` there is a parity-legal `l < 6`
with `deadResidue g l = 0`, and any two such `l₁ l₂ < 6` are equal. -/
theorem exactly_one_dead :
    ∀ g : ℕ, g < 9 → g % 3 ≠ 0 →
      (∃ l : ℕ, l < 6 ∧ parityLegal g l ∧ deadResidue g l = 0) ∧
      (∀ l₁ l₂ : ℕ, l₁ < 6 → l₂ < 6 → parityLegal g l₁ → parityLegal g l₂ →
        deadResidue g l₁ = 0 → deadResidue g l₂ = 0 → l₁ = l₂) := by
  intro g hg h3
  have h := (by decide : ∀ g : Fin 9, g.val % 3 ≠ 0 →
      (∃ l : Fin 6, parityLegal g.val l.val ∧ deadResidue g.val l.val = 0) ∧
      (∀ l₁ l₂ : Fin 6, parityLegal g.val l₁.val → parityLegal g.val l₂.val →
        deadResidue g.val l₁.val = 0 → deadResidue g.val l₂.val = 0 →
        l₁.val = l₂.val)) ⟨g, hg⟩ h3
  obtain ⟨⟨l, hlleg, hldead⟩, huniq⟩ := h
  refine ⟨⟨l.val, l.isLt, hlleg, hldead⟩, ?_⟩
  intro l₁ l₂ hl₁ hl₂ hleg₁ hleg₂ hd₁ hd₂
  exact huniq ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ hleg₁ hleg₂ hd₁ hd₂

/-- The dead `l mod 6` for `g = 1, 4, 7, 2, 5, 8` is `0, 4, 2, 5, 1, 3`
respectively (parent note table). -/
theorem dead_classes_table :
    (parityLegal 1 0 ∧ deadResidue 1 0 = 0) ∧
    (parityLegal 4 4 ∧ deadResidue 4 4 = 0) ∧
    (parityLegal 7 2 ∧ deadResidue 7 2 = 0) ∧
    (parityLegal 2 5 ∧ deadResidue 2 5 = 0) ∧
    (parityLegal 5 1 ∧ deadResidue 5 1 = 0) ∧
    (parityLegal 8 3 ∧ deadResidue 8 3 = 0) := by
  decide

/-- The three parity-legal residues are distinct (so, with
`exactly_one_dead`, they are a permutation of `{0,1,2}`). -/
theorem legal_residues_distinct :
    ∀ g l₁ l₂ : ℕ, g < 9 → l₁ < 6 → l₂ < 6 → g % 3 ≠ 0 →
      parityLegal g l₁ → parityLegal g l₂ →
      deadResidue g l₁ = deadResidue g l₂ → l₁ = l₂ := by
  intro g l₁ l₂ hg hl₁ hl₂ h3 hleg₁ hleg₂ heq
  have h := (by decide : ∀ g : Fin 9, ∀ l₁ l₂ : Fin 6, g.val % 3 ≠ 0 →
      parityLegal g.val l₁.val → parityLegal g.val l₂.val →
      deadResidue g.val l₁.val = deadResidue g.val l₂.val →
      l₁.val = l₂.val) ⟨g, hg⟩ ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ h3 hleg₁ hleg₂ heq
  exact h

/-- Periodicity in `l`: shifting `l` by `6` does not change the dead
residue, under parity-legality. Bridge from `l mod 6` to all `l`. -/
theorem deadResidue_periodic_l (g l : ℕ) (h : parityLegal g l) :
    deadResidue g (l + 6) = deadResidue g l := by
  unfold deadResidue parityLegal at *
  have hpow : 2 ^ (l + 6) * g = 64 * (2 ^ l * g) := by ring
  rw [hpow]
  omega

/-- Periodicity in `g`: shifting `g` by `9` does not change the dead
residue. Bridge from `gamma mod 9` to all `gamma`. -/
theorem deadResidue_periodic_g (g l : ℕ) (h : parityLegal g l) :
    deadResidue (g + 9) l = deadResidue g l := by
  unfold deadResidue parityLegal at *
  have : 2 ^ l * (g + 9) = 2 ^ l * g + 9 * 2 ^ l := by ring
  rw [this]
  omega

end CollatzConjecture.PairOperatorRhoDeadClass
