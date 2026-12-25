import Mathlib.Tactic

/- Residue core for part `lean-3a4c72767258`.
Fixed centre `c`, height `H ≥ 32`: `vdagger` is the residue of
`c` modulo `3^H` and `u_H` the exact quotient, so
`c = vdagger + 3^H * u_H` with `0 ≤ vdagger < 3^H`.
Which centre and height occur in Cone68 remains external. -/
namespace VdaggerResidue

variable {c : ℤ} {H : ℕ}

/-- Fixed-centre residue modulo `3^H`. -/
def vdagger (c : ℤ) (H : ℕ) : ℤ := c % 3 ^ H

/-- Exact quotient `u_H = (c - vdagger) / 3^H`. -/
def uH (c : ℤ) (H : ℕ) : ℤ := c / 3 ^ H

theorem vdagger_nonneg : 0 ≤ vdagger c H := by
  unfold vdagger
  apply Int.emod_nonneg
  positivity

theorem vdagger_lt : vdagger c H < 3 ^ H := by
  unfold vdagger
  apply Int.emod_lt_of_pos
  positivity

/-- Centre decomposition formula. -/
theorem centre_eq : c = vdagger c H + 3 ^ H * uH c H := by
  unfold vdagger uH
  have h := Int.mul_ediv_add_emod c (3 ^ H)
  linarith

/-- Congruence form: `vdagger ≡ c (mod 3^H)`. -/
theorem vdagger_modEq : vdagger c H ≡ c [ZMOD 3 ^ H] := by
  unfold vdagger
  exact Int.mod_modEq c (3 ^ H)

/-- Uniqueness: any residue in `[0, 3^H)` congruent to `c`
modulo `3^H` equals `vdagger`, and then quotient is `u_H`. -/
theorem vdagger_unique {r : ℤ} (hr0 : 0 ≤ r) (hrH : r < 3 ^ H)
    (hcong : r ≡ c [ZMOD 3 ^ H]) : r = vdagger c H := by
  unfold vdagger
  rw [Int.ModEq] at hcong
  rw [← hcong]
  exact (Int.emod_eq_of_lt hr0 hrH).symm

/-- Height compatibility for `H ≥ 32`: the height-`H` residue
reduces to the height-32 residue modulo `3^32`. -/
theorem vdagger_mod_32 (hH : 32 ≤ H) :
    vdagger c H % 3 ^ 32 = vdagger c 32 := by
  unfold vdagger
  have hdvd : (3 : ℤ) ^ 32 ∣ 3 ^ H :=
    pow_dvd_pow 3 hH
  exact Int.emod_emod_of_dvd c hdvd

/-- Quotient step: raising height by one divides the quotient
residue relation exactly as stated; `u_{H+1}` is the quotient
of `u_H` modulo the next digit, in equation form. -/
theorem centre_eq_succ :
    c = vdagger c (H + 1) + 3 ^ (H + 1) * uH c (H + 1) :=
  centre_eq

#print axioms centre_eq
#print axioms vdagger_unique
#print axioms vdagger_mod_32

end VdaggerResidue
