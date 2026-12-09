import Collatz.Ledger.TriplingJointRank

/-!
# Uniform interval contact of an affine label on a residue class

A label L(n) = L0 + L1 n is followed for j shortcut steps on the class
n = r + 2^C m, against the parent B(n) = B0 + B1 n with budget factor mu and the
interval constant 38. When 2^j divides L1 2^C the j-step image is affine in m
(`shortcutIterate_add_pow`), so contact for every m is decided by two
inequalities: one at the base point m = 0 and one between the slopes.

`affine_lt_iff` is the arithmetic core; `uniform_contact` is the rule in the
form a gate-menu verifier uses; `no_uniform_contact_of_slope` is the negative
half used to rule a class out by its slope alone.
-/
namespace CollatzConjecture.TriplingUniformContactRule
open Function

/-- An affine strict inequality holds at every m iff it holds at m = 0 and the
slopes compare. -/
theorem affine_lt_iff (p s A D : ℕ) : (∀ m : ℕ, p + s*m < A + D*m) ↔ (p < A ∧ s ≤ D) := by
  constructor
  · intro h
    have h0 := h 0
    simp only [mul_zero, add_zero] at h0
    refine ⟨h0, ?_⟩
    by_contra hc
    have hA := h A
    have h1 : (D+1)*A ≤ s*A := Nat.mul_le_mul_right A (by omega)
    have e : (D+1)*A = D*A + A := by ring
    omega
  · rintro ⟨h1, h2⟩ m
    have h3 : s*m ≤ D*m := Nat.mul_le_mul_right m h2
    omega

/-- The j-step image of the label on the class r + 2^C m is affine in m. -/
theorem image_affine (L0 L1 r C j u : ℕ) (hu : L1 * 2^C = 2^j * u) (m : ℕ) :
    shortcutStep^[j] (L0 + L1*(r + 2^C*m)) =
      shortcutStep^[j] (L0 + L1*r) + shortcutSlope j (L0 + L1*r) * u * m := by
  have e : L0 + L1*(r + 2^C*m) = (L0 + L1*r) + 2^j*(u*m) := by
    calc L0 + L1*(r + 2^C*m) = (L0 + L1*r) + (L1*2^C)*m := by ring
      _ = (L0 + L1*r) + (2^j*u)*m := by rw [hu]
      _ = (L0 + L1*r) + 2^j*(u*m) := by ring
  rw [e, shortcutIterate_add_pow]
  ring

/-- Uniform contact rule: the j-step image of the label is below the mu-fold parent
divided by 38 at every point of the class iff it is so at the base point and the
image slope is at most the parent slope. -/
theorem uniform_contact (L0 L1 B0 B1 r C j mu : ℕ) (hdiv : 2^j ∣ L1 * 2^C) :
    (∀ m : ℕ, 38 * shortcutStep^[j] (L0 + L1*(r + 2^C*m)) < mu * (B0 + B1*(r + 2^C*m))) ↔
      (38 * shortcutStep^[j] (L0 + L1*r) < mu * (B0 + B1*r) ∧
        38 * (shortcutSlope j (L0 + L1*r) * (L1 * 2^C / 2^j)) ≤ mu * B1 * 2^C) := by
  obtain ⟨u, hu⟩ := hdiv
  have hq : L1 * 2^C / 2^j = u := by
    rw [hu]
    exact Nat.mul_div_cancel_left u (by positivity)
  rw [hq]
  refine Iff.trans ?_ (affine_lt_iff (38 * shortcutStep^[j] (L0 + L1*r))
    (38 * (shortcutSlope j (L0 + L1*r) * u)) (mu * (B0 + B1*r)) (mu * B1 * 2^C))
  refine forall_congr' fun m => ?_
  rw [image_affine L0 L1 r C j u hu m,
    show 38 * (shortcutStep^[j] (L0 + L1*r) + shortcutSlope j (L0 + L1*r) * u * m)
      = 38 * shortcutStep^[j] (L0 + L1*r) + 38 * (shortcutSlope j (L0 + L1*r) * u) * m by ring,
    show mu * (B0 + B1*(r + 2^C*m)) = mu * (B0 + B1*r) + mu * B1 * 2^C * m by ring]

/-- Negative half: if the image slope exceeds the parent slope, some point of the
class has no interval contact at step j. -/
theorem no_uniform_contact_of_slope (L0 L1 B0 B1 r C j mu : ℕ) (hdiv : 2^j ∣ L1 * 2^C)
    (hs : mu * B1 * 2^C < 38 * (shortcutSlope j (L0 + L1*r) * (L1 * 2^C / 2^j))) :
    ∃ m : ℕ, mu * (B0 + B1*(r + 2^C*m)) ≤ 38 * shortcutStep^[j] (L0 + L1*(r + 2^C*m)) := by
  by_contra hne
  have hall : ∀ m : ℕ,
      38 * shortcutStep^[j] (L0 + L1*(r + 2^C*m)) < mu * (B0 + B1*(r + 2^C*m)) := by
    intro m
    by_contra hm
    exact hne ⟨m, Nat.le_of_not_lt hm⟩
  exact absurd ((uniform_contact L0 L1 B0 B1 r C j mu hdiv).mp hall).2 (Nat.not_le.mpr hs)

#print axioms affine_lt_iff
#print axioms image_affine
#print axioms uniform_contact
#print axioms no_uniform_contact_of_slope
end CollatzConjecture.TriplingUniformContactRule
