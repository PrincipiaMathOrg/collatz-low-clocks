import Mathlib

namespace WrapZSandwichGamma

/-- Z sandwich: aligned bounds pin Z between the two sides. -/
theorem z_sandwich {a Z b : ℝ} (h1 : a ≤ Z) (h2 : Z ≤ b) : a ≤ b ∧ a ≤ Z ∧ Z ≤ b :=
  ⟨le_trans h1 h2, h1, h2⟩

/-- Wrap correction: complement of a wrapped quantity. -/
theorem wrap_complement {x w : ℝ} : (x + w) - w = x := by ring

theorem wrap_complement_le {x w c : ℝ} (h : x + w ≤ c) : x ≤ c - w := by linarith

/-- Gamma reduction: a bound at gamma* transfers to any larger gamma
    under an explicit monotonicity hypothesis. -/
theorem gamma_reduction {γ γstar bound : ℝ} {P : ℝ → Prop}
    (hmono : ∀ g, γstar ≤ g → P γstar → P g)
    (hstar : P γstar) (hγ : γstar ≤ γ) : P γ :=
  hmono γ hγ hstar

/-- Combined conditional: sandwich + wrap correction give the aligned bound. -/
theorem sandwich_wrap {a Z b w c : ℝ} (h1 : a ≤ Z) (h2 : Z + w ≤ c) :
    a ≤ c - w := by linarith

end WrapZSandwichGamma
