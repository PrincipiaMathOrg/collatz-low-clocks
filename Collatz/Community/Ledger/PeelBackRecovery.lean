import Mathlib

/-! [lean-c] Peel-back recovery for lean-29f1170b2236.
Step: c + t = 2^g * b with b odd (this is b_i + 3^(i-1) = 2^(g_i) * b_(i-1))
determines g = v2(c+t) and b = (c+t)/2^g, uniquely.
Hence b4 determines (b0,g1,g2,g3,g4) injectively.
The v2=5 heap k1-merge leaves half is NOT done here (coordinate
lean-0ae7b86eb562/f18a6f878588/9db7fdef9e17); noDivergentOrbit NOT established. -/
namespace CollatzConjecture.PeelBack

theorem peel_back_step {b c t g : Nat} (hb : Odd b)
    (h : c + t = 2 ^ g * b) :
    (c + t).factorization 2 = g /\ (c + t) / 2 ^ g = b := by
  have hb0 : b ≠ 0 := by
    rcases hb with ⟨k, hk⟩; omega
  have hb2 : b.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hb.not_two_dvd_nat
  constructor
  · rw [h, Nat.factorization_mul (by positivity) hb0,
      Nat.factorization_pow]
    simp [Nat.Prime.factorization (by norm_num : Nat.Prime 2), hb2]
  · rw [h, Nat.mul_div_cancel_left b (by positivity : 0 < 2 ^ g)]

theorem peel_back_unique {b b' c t g g' : Nat} (hb : Odd b) (hb' : Odd b')
    (h : c + t = 2 ^ g * b) (h' : c + t = 2 ^ g' * b') :
    g = g' /\ b = b' := by
  have hg : g = (c + t).factorization 2 := (peel_back_step hb h).1.symm
  have hg' : g' = (c + t).factorization 2 := (peel_back_step hb' h').1.symm
  refine ⟨hg.trans hg'.symm, ?_⟩
  have hbb : (c + t) / 2 ^ g = b := (peel_back_step hb h).2
  have hbb' : (c + t) / 2 ^ g' = b' := (peel_back_step hb' h').2
  rw [← hbb, ← hbb', hg.trans hg'.symm]

theorem peel_back_four_inj
    {b0 b1 b2 b3 b4 b0' b1' b2' b3' b4' g1 g2 g3 g4 g1' g2' g3' g4' : Nat}
    (hb0 : Odd b0) (hb1 : Odd b1) (hb2 : Odd b2) (hb3 : Odd b3)
    (hb0' : Odd b0') (hb1' : Odd b1') (hb2' : Odd b2') (hb3' : Odd b3')
    (h1 : b1 + 1 = 2 ^ g1 * b0) (h2 : b2 + 3 = 2 ^ g2 * b1)
    (h3 : b3 + 9 = 2 ^ g3 * b2) (h4 : b4 + 27 = 2 ^ g4 * b3)
    (h1' : b1' + 1 = 2 ^ g1' * b0') (h2' : b2' + 3 = 2 ^ g2' * b1')
    (h3' : b3' + 9 = 2 ^ g3' * b2') (h4' : b4' + 27 = 2 ^ g4' * b3')
    (hbb : b4 = b4') :
    b0 = b0' /\ g1 = g1' /\ g2 = g2' /\ g3 = g3' /\ g4 = g4' := by
  have s4 := peel_back_unique hb3 hb3' h4 (by rw [hbb]; exact h4')
  have s3 := peel_back_unique hb2 hb2' h3 (by rw [s4.2]; exact h3')
  have s2 := peel_back_unique hb1 hb1' h2 (by rw [s3.2]; exact h2')
  have s1 := peel_back_unique hb0 hb0' h1 (by rw [s2.2]; exact h1')
  exact ⟨s1.2, s1.1, s2.1, s3.1, s4.1⟩

end CollatzConjecture.PeelBack
