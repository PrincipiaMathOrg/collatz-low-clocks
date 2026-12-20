import Mathlib

/- Word-pair truncation/profile abstract cores (lean-ccb391e4363a stage 1).
Abstract exact arithmetic only. Established here:
(1) (2:ℕ)^m = 3^n implies m = 0 and n = 0.
(2) Mixed-truncation equation 2^(L-2) = 3^(oa-1) forces L = 2 and
    oa = 1 (so it is impossible when L >= 3 or oa >= 2; the bare
    equation alone does NOT rule out the boundary L=2, oa=1).
(3) 3^(d+oa-1) = 2^(L-2) with d >= 1, oa >= 1 is impossible.
(4) Profile identity: if Cb - Ca = 3^oa * (3^d - 1) (reals) and
    ob = oa + d then Ca / 3^oa - 1 = 3^d * (Cb / 3^ob - 1).
NOT established: word/C(w) definitions, truncation class transfer,
suffix splitting/v3 bounds, profile bounds, identification with the
Step-on-S clock, mu/Gamma. -/

namespace WordPairStage1

theorem pow_two_eq_pow_three {m n : ℕ} (h : 2 ^ m = 3 ^ n) :
    m = 0 ∧ n = 0 := by
  constructor
  · by_contra hm
    have h2 : 2 ∣ 3 ^ n := h ▸ dvd_pow_self 2 hm
    have : 2 ∣ 3 := Nat.prime_two.dvd_of_dvd_pow h2
    norm_num at this
  · by_contra hn
    have h3 : 3 ∣ 2 ^ m := h.symm ▸ dvd_pow_self 3 hn
    have : 3 ∣ 2 := (by norm_num : Nat.Prime 3).dvd_of_dvd_pow h3
    norm_num at this

theorem mixed_truncation_boundary {L oa : ℕ}
    (h : 2 ^ (L - 2) = 3 ^ (oa - 1)) (hL : 2 ≤ L) (hoa : 1 ≤ oa) :
    L = 2 ∧ oa = 1 := by
  obtain ⟨h1, h2⟩ := pow_two_eq_pow_three h
  constructor <;> omega

theorem mixed_truncation_impossible {L oa d : ℕ}
    (h : 3 ^ (d + oa - 1) = 2 ^ (L - 2)) (hd : 1 ≤ d) (hoa : 1 ≤ oa) :
    False := by
  obtain ⟨h1, h2⟩ := pow_two_eq_pow_three h.symm
  omega

theorem profile_identity {Ca Cb : ℝ} {oa d ob : ℕ}
    (hob : ob = oa + d)
    (h : Cb - Ca = 3 ^ oa * (3 ^ d - 1)) :
    Ca / 3 ^ oa - 1 = 3 ^ d * (Cb / 3 ^ ob - 1) := by
  have h3oa : (3 : ℝ) ^ oa ≠ 0 := pow_ne_zero oa (by norm_num)
  have h3d : (3 : ℝ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
  rw [hob, pow_add]
  field_simp [h3oa, h3d]
  linear_combination -h

end WordPairStage1
