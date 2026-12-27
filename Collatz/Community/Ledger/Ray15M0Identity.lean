import Mathlib.Tactic

/-!
# Ray15 m=0 full-cylinder bounded identity

Source report `think/ray4-transfer.md` §5: ray 15, `m = 0`,
`y = 357017716882 + 309237645312 * u`, `U = 3y + 50` at `m = 0`,
exact bounded meeting `T^23(U) = T^23(9y - 1)`, hence
`T^77(9B - 1) = T^23(9y - 1)` on that cylinder (the `44 + N = 54`
prefix plus 23 steps, `N = 10`). Affordable (`m = 0 < 152`) but
H2-dead: it removes no new guarded case. Transport to a surviving
family is not asserted.
-/

namespace CollatzConjecture.Ray15M0Identity

/-- Shortcut Collatz step. -/
def T (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- Iterated shortcut step. -/
def iter : ℕ → ℕ → ℕ
  | 0, x => x
  | n + 1, x => T (iter n x)

theorem T_even_affine {a d : ℕ} (ha : a % 2 = 0) (hd : d % 2 = 0)
    (u : ℕ) : T (a + d * u) = a / 2 + (d / 2) * u := by
  obtain ⟨a', rfl⟩ : Even a := Nat.even_iff.mpr ha
  obtain ⟨d', rfl⟩ : Even d := Nat.even_iff.mpr hd
  unfold T
  rw [if_pos (by rw [Nat.add_mul]; omega)]
  have h1 : (a' + a' + (d' + d') * u) / 2 = a' + d' * u := by
    rw [Nat.add_mul]; omega
  have h2 : (a' + a') / 2 = a' := by omega
  have h3 : (d' + d') / 2 = d' := by omega
  rw [h1, h2, h3]

theorem T_odd_affine {a d : ℕ} (ha : a % 2 = 1) (hd : d % 2 = 0)
    (u : ℕ) : T (a + d * u) = (3 * a + 1) / 2 + (3 * d / 2) * u := by
  obtain ⟨a', rfl⟩ : Odd a := Nat.odd_iff.mpr ha
  obtain ⟨d', rfl⟩ : Even d := Nat.even_iff.mpr hd
  unfold T
  rw [if_neg (by rw [Nat.add_mul]; omega)]
  have h1 : (3 * (2 * a' + 1 + (d' + d') * u) + 1) / 2 =
      (3 * a' + 2) + (3 * d') * u := by
    rw [Nat.add_mul]; ring_nf; omega
  have h2 : (3 * (2 * a' + 1) + 1) / 2 = 3 * a' + 2 := by omega
  have h3 : 3 * (d' + d') / 2 = 3 * d' := by omega
  rw [h1, h2, h3]

theorem iter23_U (u : ℕ) :
    iter 23 (1071053150696 + 927712935936 * u) = 7539345920 + 6530347008 * u := by
  have h1 : iter 1 (1071053150696 + 927712935936 * u) = 535526575348 + 463856467968 * u := by
    show T (1071053150696 + 927712935936 * u) = _
    exact T_even_affine (by norm_num) (by norm_num) u
  have h2 : iter 2 (1071053150696 + 927712935936 * u) = 267763287674 + 231928233984 * u := by
    show T (iter 1 (1071053150696 + 927712935936 * u)) = _
    rw [h1]
    exact T_even_affine (by norm_num) (by norm_num) u
  have h3 : iter 3 (1071053150696 + 927712935936 * u) = 133881643837 + 115964116992 * u := by
    show T (iter 2 (1071053150696 + 927712935936 * u)) = _
    rw [h2]
    exact T_even_affine (by norm_num) (by norm_num) u
  have h4 : iter 4 (1071053150696 + 927712935936 * u) = 200822465756 + 173946175488 * u := by
    show T (iter 3 (1071053150696 + 927712935936 * u)) = _
    rw [h3]
    exact T_odd_affine (by norm_num) (by norm_num) u
  have h5 : iter 5 (1071053150696 + 927712935936 * u) = 100411232878 + 86973087744 * u := by
    show T (iter 4 (1071053150696 + 927712935936 * u)) = _
    rw [h4]
    exact T_even_affine (by norm_num) (by norm_num) u
  have h6 : iter 6 (1071053150696 + 927712935936 * u) = 50205616439 + 43486543872 * u := by
    show T (iter 5 (1071053150696 + 927712935936 * u)) = _
    rw [h5]
    exact T_even_affine (by norm_num) (by norm_num) u
  have h7 : iter 7 (1071053150696 + 927712935936 * u) = 75308424659 + 65229815808 * u := by
    show T (iter 6 (1071053150696 + 927712935936 * u)) = _
    rw [h6]
    exact T_odd_affine (by norm_num) (by norm_num) u
  have h8 : iter 8 (1071053150696 + 927712935936 * u) = 112962636989 + 97844723712 * u := by
    show T (iter 7 (1071053150696 + 927712935936 * u)) = _
    rw [h7]
    exact T_odd_affine (by norm_num) (by norm_num) u
  have h9 : iter 9 (1071053150696 + 927712935936 * u) = 169443955484 + 146767085568 * u := by
    show T (iter 8 (1071053150696 + 927712935936 * u)) = _
    rw [h8]
    exact T_odd_affine (by norm_num) (by norm_num) u
  have h10 : iter 10 (1071053150696 + 927712935936 * u) = 84721977742 + 73383542784 * u := by
    show T (iter 9 (1071053150696 + 927712935936 * u)) = _
    rw [h9]
    exact T_even_affine (by norm_num) (by norm_num) u
  have h11 : iter 11 (1071053150696 + 927712935936 * u) = 42360988871 + 36691771392 * u := by
    show T (iter 10 (1071053150696 + 927712935936 * u)) = _
    rw [h10]
    exact T_even_affine (by norm_num) (by norm_num) u
  have h12 : iter 12 (1071053150696 + 927712935936 * u) = 63541483307 + 55037657088 * u := by
    show T (iter 11 (1071053150696 + 927712935936 * u)) = _
    rw [h11]
    exact T_odd_affine (by norm_num) (by norm_num) u
  have h13 : iter 13 (1071053150696 + 927712935936 * u) = 95312224961 + 82556485632 * u := by
    show T (iter 12 (1071053150696 + 927712935936 * u)) = _
    rw [h12]
    exact T_odd_affine (by norm_num) (by norm_num) u
  have h14 : iter 14 (1071053150696 + 927712935936 * u) = 142968337442 + 123834728448 * u := by
    show T (iter 13 (1071053150696 + 927712935936 * u)) = _
    rw [h13]
    exact T_odd_affine (by norm_num) (by norm_num) u
  have h15 : iter 15 (1071053150696 + 927712935936 * u) = 71484168721 + 61917364224 * u := by
    show T (iter 14 (1071053150696 + 927712935936 * u)) = _
    rw [h14]
    exact T_even_affine (by norm_num) (by norm_num) u
  have h16 : iter 16 (1071053150696 + 927712935936 * u) = 107226253082 + 92876046336 * u := by
    show T (iter 15 (1071053150696 + 927712935936 * u)) = _
    rw [h15]
    exact T_odd_affine (by norm_num) (by norm_num) u
  have h17 : iter 17 (1071053150696 + 927712935936 * u) = 53613126541 + 46438023168 * u := by
    show T (iter 16 (1071053150696 + 927712935936 * u)) = _
    rw [h16]
    exact T_even_affine (by norm_num) (by norm_num) u
  have h18 : iter 18 (1071053150696 + 927712935936 * u) = 80419689812 + 69657034752 * u := by
    show T (iter 17 (1071053150696 + 927712935936 * u)) = _
    rw [h17]
    exact T_odd_affine (by norm_num) (by norm_num) u
  have h19 : iter 19 (1071053150696 + 927712935936 * u) = 40209844906 + 34828517376 * u := by
    show T (iter 18 (1071053150696 + 927712935936 * u)) = _
    rw [h18]
    exact T_even_affine (by norm_num) (by norm_num) u
  have h20 : iter 20 (1071053150696 + 927712935936 * u) = 20104922453 + 17414258688 * u := by
    show T (iter 19 (1071053150696 + 927712935936 * u)) = _
    rw [h19]
    exact T_even_affine (by norm_num) (by norm_num) u
  have h21 : iter 21 (1071053150696 + 927712935936 * u) = 30157383680 + 26121388032 * u := by
    show T (iter 20 (1071053150696 + 927712935936 * u)) = _
    rw [h20]
    exact T_odd_affine (by norm_num) (by norm_num) u
  have h22 : iter 22 (1071053150696 + 927712935936 * u) = 15078691840 + 13060694016 * u := by
    show T (iter 21 (1071053150696 + 927712935936 * u)) = _
    rw [h21]
    exact T_even_affine (by norm_num) (by norm_num) u
  have h23 : iter 23 (1071053150696 + 927712935936 * u) = 7539345920 + 6530347008 * u := by
    show T (iter 22 (1071053150696 + 927712935936 * u)) = _
    rw [h22]
    exact T_even_affine (by norm_num) (by norm_num) u
  exact h23

theorem iter23_W (u : ℕ) :
    iter 23 (3213159451937 + 2783138807808 * u) = 7539345920 + 6530347008 * u := by
  have h1 : iter 1 (3213159451937 + 2783138807808 * u) = 4819739177906 + 4174708211712 * u := by
    show T (3213159451937 + 2783138807808 * u) = _
    exact T_odd_affine (by norm_num) (by norm_num) u
  have h2 : iter 2 (3213159451937 + 2783138807808 * u) = 2409869588953 + 2087354105856 * u := by
    show T (iter 1 (3213159451937 + 2783138807808 * u)) = _
    rw [h1]
    exact T_even_affine (by norm_num) (by norm_num) u
  have h3 : iter 3 (3213159451937 + 2783138807808 * u) = 3614804383430 + 3131031158784 * u := by
    show T (iter 2 (3213159451937 + 2783138807808 * u)) = _
    rw [h2]
    exact T_odd_affine (by norm_num) (by norm_num) u
  have h4 : iter 4 (3213159451937 + 2783138807808 * u) = 1807402191715 + 1565515579392 * u := by
    show T (iter 3 (3213159451937 + 2783138807808 * u)) = _
    rw [h3]
    exact T_even_affine (by norm_num) (by norm_num) u
  have h5 : iter 5 (3213159451937 + 2783138807808 * u) = 2711103287573 + 2348273369088 * u := by
    show T (iter 4 (3213159451937 + 2783138807808 * u)) = _
    rw [h4]
    exact T_odd_affine (by norm_num) (by norm_num) u
  have h6 : iter 6 (3213159451937 + 2783138807808 * u) = 4066654931360 + 3522410053632 * u := by
    show T (iter 5 (3213159451937 + 2783138807808 * u)) = _
    rw [h5]
    exact T_odd_affine (by norm_num) (by norm_num) u
  have h7 : iter 7 (3213159451937 + 2783138807808 * u) = 2033327465680 + 1761205026816 * u := by
    show T (iter 6 (3213159451937 + 2783138807808 * u)) = _
    rw [h6]
    exact T_even_affine (by norm_num) (by norm_num) u
  have h8 : iter 8 (3213159451937 + 2783138807808 * u) = 1016663732840 + 880602513408 * u := by
    show T (iter 7 (3213159451937 + 2783138807808 * u)) = _
    rw [h7]
    exact T_even_affine (by norm_num) (by norm_num) u
  have h9 : iter 9 (3213159451937 + 2783138807808 * u) = 508331866420 + 440301256704 * u := by
    show T (iter 8 (3213159451937 + 2783138807808 * u)) = _
    rw [h8]
    exact T_even_affine (by norm_num) (by norm_num) u
  have h10 : iter 10 (3213159451937 + 2783138807808 * u) = 254165933210 + 220150628352 * u := by
    show T (iter 9 (3213159451937 + 2783138807808 * u)) = _
    rw [h9]
    exact T_even_affine (by norm_num) (by norm_num) u
  have h11 : iter 11 (3213159451937 + 2783138807808 * u) = 127082966605 + 110075314176 * u := by
    show T (iter 10 (3213159451937 + 2783138807808 * u)) = _
    rw [h10]
    exact T_even_affine (by norm_num) (by norm_num) u
  have h12 : iter 12 (3213159451937 + 2783138807808 * u) = 190624449908 + 165112971264 * u := by
    show T (iter 11 (3213159451937 + 2783138807808 * u)) = _
    rw [h11]
    exact T_odd_affine (by norm_num) (by norm_num) u
  have h13 : iter 13 (3213159451937 + 2783138807808 * u) = 95312224954 + 82556485632 * u := by
    show T (iter 12 (3213159451937 + 2783138807808 * u)) = _
    rw [h12]
    exact T_even_affine (by norm_num) (by norm_num) u
  have h14 : iter 14 (3213159451937 + 2783138807808 * u) = 47656112477 + 41278242816 * u := by
    show T (iter 13 (3213159451937 + 2783138807808 * u)) = _
    rw [h13]
    exact T_even_affine (by norm_num) (by norm_num) u
  have h15 : iter 15 (3213159451937 + 2783138807808 * u) = 71484168716 + 61917364224 * u := by
    show T (iter 14 (3213159451937 + 2783138807808 * u)) = _
    rw [h14]
    exact T_odd_affine (by norm_num) (by norm_num) u
  have h16 : iter 16 (3213159451937 + 2783138807808 * u) = 35742084358 + 30958682112 * u := by
    show T (iter 15 (3213159451937 + 2783138807808 * u)) = _
    rw [h15]
    exact T_even_affine (by norm_num) (by norm_num) u
  have h17 : iter 17 (3213159451937 + 2783138807808 * u) = 17871042179 + 15479341056 * u := by
    show T (iter 16 (3213159451937 + 2783138807808 * u)) = _
    rw [h16]
    exact T_even_affine (by norm_num) (by norm_num) u
  have h18 : iter 18 (3213159451937 + 2783138807808 * u) = 26806563269 + 23219011584 * u := by
    show T (iter 17 (3213159451937 + 2783138807808 * u)) = _
    rw [h17]
    exact T_odd_affine (by norm_num) (by norm_num) u
  have h19 : iter 19 (3213159451937 + 2783138807808 * u) = 40209844904 + 34828517376 * u := by
    show T (iter 18 (3213159451937 + 2783138807808 * u)) = _
    rw [h18]
    exact T_odd_affine (by norm_num) (by norm_num) u
  have h20 : iter 20 (3213159451937 + 2783138807808 * u) = 20104922452 + 17414258688 * u := by
    show T (iter 19 (3213159451937 + 2783138807808 * u)) = _
    rw [h19]
    exact T_even_affine (by norm_num) (by norm_num) u
  have h21 : iter 21 (3213159451937 + 2783138807808 * u) = 10052461226 + 8707129344 * u := by
    show T (iter 20 (3213159451937 + 2783138807808 * u)) = _
    rw [h20]
    exact T_even_affine (by norm_num) (by norm_num) u
  have h22 : iter 22 (3213159451937 + 2783138807808 * u) = 5026230613 + 4353564672 * u := by
    show T (iter 21 (3213159451937 + 2783138807808 * u)) = _
    rw [h21]
    exact T_even_affine (by norm_num) (by norm_num) u
  have h23 : iter 23 (3213159451937 + 2783138807808 * u) = 7539345920 + 6530347008 * u := by
    show T (iter 22 (3213159451937 + 2783138807808 * u)) = _
    rw [h22]
    exact T_odd_affine (by norm_num) (by norm_num) u
  exact h23

/-- Full-cylinder identity in the ray parameter `u`. -/
theorem ray15_m0_identity (u : ℕ) :
    iter 23 (3 * (357017716882 + 309237645312 * u) + 50) =
      iter 23 (9 * (357017716882 + 309237645312 * u) - 1) := by
  have hU : 3 * (357017716882 + 309237645312 * u) + 50 =
      1071053150696 + 927712935936 * u := by ring
  have hW : 9 * (357017716882 + 309237645312 * u) - 1 =
      3213159451937 + 2783138807808 * u := by
    have h : 9 * (357017716882 + 309237645312 * u) =
        3213159451938 + 2783138807808 * u := by ring
    omega
  rw [hU, hW, iter23_U, iter23_W]

end CollatzConjecture.Ray15M0Identity
