import Mathlib.Tactic

namespace CollatzConjecture.ReachableQ31

/-- The reachable q31 affine embedding `u ↦ 21 + 96u`. -/
def embed (u : ℕ) : ℕ := 21 + 96 * u

/-- The abstract affine digit `e + 2d`. -/
def digit (e d : ℕ) : ℕ := e + 2 * d

theorem embed_injective : Function.Injective embed := by
  intro a b h
  simp only [embed] at h
  omega

theorem embed_ge_of_ge_one {u : ℕ} (hu : 1 ≤ u) : 117 ≤ embed u := by
  simp only [embed]; omega

theorem embed_mod_96 (u : ℕ) : embed u % 96 = 21 := by
  simp [embed, Nat.add_mul_mod_self_left]

theorem embed_div_three (u : ℕ) : embed u / 3 = 7 + 32 * u := by
  simp only [embed]; omega

theorem embed_mod_three (u : ℕ) : embed u % 3 = 0 := by
  simp only [embed]; omega

/-- Exact range characterization on the domain `u ≥ 1`. -/
theorem mem_range_iff {y : ℕ} :
    (∃ u : ℕ, 1 ≤ u ∧ embed u = y) ↔ y % 96 = 21 ∧ 117 ≤ y := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨embed_mod_96 u, embed_ge_of_ge_one hu⟩
  · rintro ⟨hmod, hge⟩
    refine ⟨(y - 21) / 96, by omega, ?_⟩
    simp only [embed]
    omega

/-- The embedding as an equivalence onto its exact range subtype. -/
def embedEquiv : {u : ℕ // 1 ≤ u} ≃ {y : ℕ // y % 96 = 21 ∧ 117 ≤ y} where
  toFun u := ⟨embed u.1, embed_mod_96 u.1, embed_ge_of_ge_one u.2⟩
  invFun y := ⟨(y.1 - 21) / 96, by have := y.2; omega⟩
  left_inv u := by
    apply Subtype.ext
    simp only [embed]
    omega
  right_inv y := by
    apply Subtype.ext
    simp only [embed]
    have h := y.2
    omega

/-- Corrected mod-81 class: `21 + 96u ≡ 21 + 15u (mod 81)`. -/
theorem embed_mod_81 (u : ℕ) : embed u % 81 = (21 + 15 * u) % 81 := by
  simp only [embed]
  omega

/-- The mod-81 class has period 27 in `u`. -/
theorem embed_mod_81_period (u : ℕ) : embed (u + 27) % 81 = embed u % 81 := by
  simp only [embed]
  omega

/-- Distinct residues mod 27 give the attainable mod-81 classes, all `≡ 0 mod 3`
    after the factor from `embed_div_three`; in particular every value is
    divisible by 3. -/
theorem three_dvd_embed (u : ℕ) : 3 ∣ embed u := by
  exact Nat.dvd_of_mod_eq_zero (embed_mod_three u)

theorem digit_parity (e d : ℕ) : digit e d % 2 = e % 2 := by
  simp [digit, Nat.add_mul_mod_self_left]

theorem digit_injective_left (d : ℕ) : Function.Injective (fun e => digit e d) := by
  intro a b h
  simp only [digit] at h
  omega

theorem digit_eq_iff {e₁ e₂ d : ℕ} : digit e₁ d = digit e₂ d ↔ e₁ = e₂ := by
  simp only [digit]; omega

end CollatzConjecture.ReachableQ31
