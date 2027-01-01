import Mathlib

/-!
`b₁` residue classification (thinking-n run46, abstract finite algebra).

For odd `b₀` and `b₁ + 1 = 2^g₁ * b₀`: `g₁ = v₂(b₁+1)`, the residue
`b₁ mod 128` determines `(g₁, b₀ mod 2^(7-g₁))` for odd residues with
`v₂(r+1) < 7`, `b₁ ≡ 63 (mod 128) ↔ g₁ = 6`, `b₁ ≡ 127 (mod 128) ↔ g₁ ≥ 7`,
the general identity `gᵢ = v₂(bᵢ + 3^(i-1))`, and the mod-3 parity forcing.
No missing-residue, census, or Step claim is made.
-/

namespace B1ResidueClassification

theorem padic_eq_mult {n : ℕ} (hn : n ≠ 0) :
    padicValNat 2 n = multiplicity 2 n := by
  unfold padicValNat
  simp [hn]

/-- Exact 2-adic factorisation of a nonzero natural. -/
theorem factor_two (n : ℕ) (hn : n ≠ 0) :
    ∃ u, Odd u ∧ n = 2 ^ multiplicity 2 n * u := by
  refine ⟨n / 2 ^ multiplicity 2 n, ?_, ?_⟩
  · by_contra hodd
    rw [Nat.not_odd_iff_even] at hodd
    obtain ⟨w, hw⟩ := hodd
    have hdvd : 2 ^ multiplicity 2 n ∣ n := pow_multiplicity_dvd 2 n
    have hmul : n = 2 ^ multiplicity 2 n * (n / 2 ^ multiplicity 2 n) :=
      (Nat.mul_div_cancel' hdvd).symm
    have hdvd2 : 2 ^ (multiplicity 2 n + 1) ∣ n := by
      refine ⟨w, ?_⟩
      conv_lhs => rw [hmul, hw]
      rw [pow_succ]
      ring
    haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    have hle : multiplicity 2 n + 1 ≤ multiplicity 2 n := by
      rcases (multiplicity_dvd_iff (multiplicity 2 n + 1) n).mp hdvd2 with h0 | hle
      · exact absurd h0 hn
      · exact hle
    omega
  · exact (Nat.mul_div_cancel' (pow_multiplicity_dvd 2 n)).symm

/-- Uniqueness of the exact 2-adic factorisation. -/
theorem padicValNat_eq_of_factor {n k u : ℕ} (hn : n ≠ 0) (hu : Odd u)
    (h : n = 2 ^ k * u) : padicValNat 2 n = k := by
  rw [padic_eq_mult hn]
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    have hdvd : 2 ^ (k + 1) ∣ n :=
      (multiplicity_dvd_iff (k + 1) n).mpr (Or.inr hlt)
    obtain ⟨w, hw⟩ := hdvd
    rw [h] at hw
    have h2 : u = 2 * w := by
      have hpos : 0 < 2 ^ k := pow_pos (by norm_num) k
      apply Nat.mul_left_cancel hpos
      calc 2 ^ k * u = 2 ^ (k + 1) * w := hw
        _ = 2 ^ k * (2 * w) := by ring
    obtain ⟨t, ht⟩ := hu
    omega
  · have hdvd : 2 ^ k ∣ n := ⟨u, h⟩
    haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    rcases (multiplicity_dvd_iff k n).mp hdvd with h0 | hle
    · exact absurd h0 hn
    · exact hle

/-- (a) `g₁ = v₂(b₁+1)` and `b₀ = (b₁+1)/2^g₁`. -/
theorem v2_succ_eq {b0 b1 g : ℕ} (hb0 : Odd b0) (h : b1 + 1 = 2 ^ g * b0) :
    padicValNat 2 (b1 + 1) = g ∧ b0 = (b1 + 1) / 2 ^ g := by
  constructor
  · exact padicValNat_eq_of_factor (by omega) hb0 h
  · rw [h]
    exact (Nat.mul_div_cancel_left b0 (pow_pos (by norm_num) g)).symm

/-- (a) Odd-residue classification mod 128 for `v₂(r+1) = g < 7`. -/
theorem residue_iff {b0 b1 g1 r g : ℕ} (hb0 : Odd b0)
    (h : b1 + 1 = 2 ^ g1 * b0) (hr : r < 128)
    (hg : padicValNat 2 (r + 1) = g) (hg7 : g < 7) :
    b1 % 128 = r ↔
      g1 = g ∧ b0 % 2 ^ (7 - g) = ((r + 1) / 2 ^ g) % 2 ^ (7 - g) := by
  obtain ⟨q, hqodd, hq⟩ := factor_two (r + 1) (by omega)
  rw [← padic_eq_mult (show r + 1 ≠ 0 by omega), hg] at hq
  have hqeq : q = (r + 1) / 2 ^ g := by
    rw [hq]
    exact (Nat.mul_div_cancel_left q (pow_pos (by norm_num) g)).symm
  have h128 : (128 : ℕ) = 2 ^ g * 2 ^ (7 - g) := by
    have he : g + (7 - g) = 7 := by omega
    rw [← pow_add, he]
    norm_num
  have hMpos : 0 < 2 ^ (7 - g) := pow_pos (by norm_num) _
  have hMeven : Even (2 ^ (7 - g)) := by
    obtain ⟨e, he⟩ : ∃ e, 7 - g = e + 1 := ⟨6 - g, by omega⟩
    rw [he, pow_succ]
    exact ⟨2 ^ e, by ring⟩
  have hqlt : q < 2 ^ (7 - g) := by
    by_contra hle
    push Not at hle
    have h1 : 2 ^ g * 2 ^ (7 - g) ≤ 2 ^ g * q :=
      Nat.mul_le_mul_left _ hle
    rw [← h128, ← hq] at h1
    have h2 : q = 2 ^ (7 - g) := by
      by_contra hne
      have : 2 ^ (7 - g) < q := lt_of_le_of_ne hle (Ne.symm hne)
      have h3 : 2 ^ g * 2 ^ (7 - g) < 2 ^ g * q :=
        (Nat.mul_lt_mul_left (pow_pos (by norm_num) g)).mpr this
      rw [← h128, ← hq] at h3
      omega
    rw [h2] at hqodd
    obtain ⟨t, ht⟩ := hqodd
    obtain ⟨s, hs⟩ := hMeven
    omega
  constructor
  · intro hres
    obtain ⟨k, hk⟩ : ∃ k, b1 = 128 * k + r := ⟨b1 / 128, by omega⟩
    have hfact : b1 + 1 = 2 ^ g * (q + 2 ^ (7 - g) * k) := by
      rw [hk]
      have : r + 1 = 2 ^ g * q := hq
      calc 128 * k + r + 1 = (r + 1) + 128 * k := by ring
        _ = 2 ^ g * q + (2 ^ g * 2 ^ (7 - g)) * k := by rw [this, h128]
        _ = 2 ^ g * (q + 2 ^ (7 - g) * k) := by ring
    have hodd : Odd (q + 2 ^ (7 - g) * k) := by
      obtain ⟨t, ht⟩ := hqodd
      obtain ⟨s, hs⟩ := hMeven
      exact ⟨t + s * k, by rw [ht, hs]; ring⟩
    have hg1 : g1 = g := by
      have e1 := (v2_succ_eq hb0 h).1
      have e2 := padicValNat_eq_of_factor (show b1 + 1 ≠ 0 by omega) hodd hfact
      omega
    refine ⟨hg1, ?_⟩
    have hb0eq : b0 = q + 2 ^ (7 - g) * k := by
      apply Nat.mul_left_cancel (pow_pos (show (0:ℕ) < 2 by norm_num) g)
      rw [← hfact, h, hg1]
    rw [hb0eq, ← hqeq]
    rw [Nat.add_mul_mod_self_left]
  · rintro ⟨hg1, hmod⟩
    rw [← hqeq, Nat.mod_eq_of_lt hqlt] at hmod
    obtain ⟨k, hk⟩ : ∃ k, b0 = 2 ^ (7 - g) * k + q :=
      ⟨b0 / 2 ^ (7 - g), by have hd := Nat.mod_add_div b0 (2 ^ (7 - g)); omega⟩
    have : b1 + 1 = (r + 1) + 128 * k := by
      rw [h, hg1, hk, hq, h128]
      ring
    omega

/-- (a) `b₁ ≡ 63 (mod 128) ↔ g₁ = 6`. -/
theorem residue63_iff {b0 b1 g1 : ℕ} (hb0 : Odd b0)
    (h : b1 + 1 = 2 ^ g1 * b0) : b1 % 128 = 63 ↔ g1 = 6 := by
  have hg : padicValNat 2 (63 + 1) = 6 :=
    padicValNat_eq_of_factor (n := 63 + 1) (k := 6) (u := 1) (by norm_num) ⟨0, by norm_num⟩ (by norm_num)
  have hiff := residue_iff hb0 h (show 63 < 128 by norm_num) hg (by norm_num)
  constructor
  · intro hr
    exact (hiff.mp hr).1
  · intro hg1
    apply hiff.mpr
    refine ⟨hg1, ?_⟩
    obtain ⟨t, ht⟩ := hb0
    norm_num
    omega

/-- (a) `b₁ ≡ 127 (mod 128) ↔ g₁ ≥ 7`. -/
theorem residue127_iff {b0 b1 g1 : ℕ} (hb0 : Odd b0)
    (h : b1 + 1 = 2 ^ g1 * b0) : b1 % 128 = 127 ↔ 7 ≤ g1 := by
  constructor
  · intro hr
    by_contra hlt
    push Not at hlt
    have hdvd : 128 ∣ b1 + 1 := by omega
    haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    have hle : 7 ≤ multiplicity 2 (b1 + 1) := by
      have h128 : (128 : ℕ) = 2 ^ 7 := by norm_num
      rw [h128] at hdvd
      rcases (multiplicity_dvd_iff 7 (b1 + 1)).mp hdvd with h0 | hle
      · omega
      · exact hle
    have e1 := (v2_succ_eq hb0 h).1
    rw [padic_eq_mult (show b1 + 1 ≠ 0 by omega)] at e1
    omega
  · intro hg1
    obtain ⟨e, he⟩ : ∃ e, g1 = 7 + e := ⟨g1 - 7, by omega⟩
    have hdvd : 128 ∣ b1 + 1 := by
      rw [h, he, pow_add]
      exact ⟨2 ^ e * b0, by ring⟩
    omega

/-- (b) General step: `gᵢ = v₂(bᵢ + 3^(i-1))` for odd `bᵢ₋₁`. -/
theorem general_gi {bp bi g i : ℕ} (hbp : Odd bp)
    (h : 2 ^ g * bp = bi + 3 ^ (i - 1)) :
    padicValNat 2 (bi + 3 ^ (i - 1)) = g := by
  apply padicValNat_eq_of_factor _ hbp h.symm
  have : 0 < bp := by obtain ⟨t, ht⟩ := hbp; omega
  positivity

theorem two_pow_mod_three (g : ℕ) :
    2 ^ g % 3 = if Even g then 1 else 2 := by
  rcases Nat.even_or_odd g with hev | hodd
  · rw [if_pos hev]
    obtain ⟨t, ht⟩ := hev
    have : 2 ^ g = 4 ^ t := by rw [ht, ← two_mul, pow_mul]; norm_num
    rw [this, Nat.pow_mod]
    norm_num
  · rw [if_neg (Nat.not_even_iff_odd.mpr hodd)]
    obtain ⟨t, ht⟩ := hodd
    have : 2 ^ g = 2 * 4 ^ t := by
      have h42 : (4 : ℕ) ^ t = 2 ^ (2 * t) := by
        show (2 ^ 2) ^ t = 2 ^ (2 * t)
        rw [← pow_mul]
      rw [ht, pow_succ, h42]
      ring
    rw [this]
    have h4 : 4 ^ t % 3 = 1 := by rw [Nat.pow_mod]; norm_num
    omega

/-- (c) Mod-3 parity forcing when `3 ∤ b₁`. -/
theorem mod3_parity {b0 b1 g : ℕ} (h : b1 + 1 = 2 ^ g * b0)
    (h3 : ¬ 3 ∣ b1) :
    (b0 % 3 = 1 → Odd g) ∧ (b0 % 3 = 2 → Even g) := by
  have hmod : (b1 + 1) % 3 = (2 ^ g % 3) * (b0 % 3) % 3 := by
    rw [h, Nat.mul_mod]
  have h2 := two_pow_mod_three g
  constructor
  · intro hb
    by_contra hodd
    rw [Nat.not_odd_iff_even] at hodd
    rw [if_pos hodd] at h2
    rw [h2, hb] at hmod
    norm_num at hmod
    apply h3
    omega
  · intro hb
    by_contra hev
    rw [Nat.not_even_iff_odd] at hev
    rw [if_neg (Nat.not_even_iff_odd.mpr hev)] at h2
    rw [h2, hb] at hmod
    norm_num at hmod
    apply h3
    omega

end B1ResidueClassification
