import Collatz.Ledger.TriplingTernaryIntervalRetime

namespace CollatzConjecture

open Function

private theorem separatedOddMixer_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {i a x : ℕ} (h : shortcutStep^[i] a = x) : P a ↔ P x := by
  subst x
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem separatedOddMixer_upperBlock {j z : ℕ} (hz : 0 < z) :
    shortcutStep^[j] (9 * (2 ^ j * z) - 1) = 3 ^ (j + 2) * z - 1 := by
  have h := adaptive_odd_shift j (9 * z) (by positivity)
  rw [show (2 : ℕ) ^ j * (9 * z) = 9 * (2 ^ j * z) by ring,
    show (3 : ℕ) ^ j * (9 * z) = 3 ^ (j + 2) * z by rw [pow_add]; norm_num; ring] at h
  exact h

theorem triplingAgreement_of_separatedOddMixerPhaseTwoUpper {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    {C j z : ℕ} (hz : 0 < z) (hshape : 1024 * C = 3 ^ (j + 5) * z + 323) :
    P (9 * (2 ^ j * z) - 1) ↔ P (4 * C - 1) := by
  let Y := 3 ^ (j + 2) * z - 1
  have hlin : 27 * Y + 350 = 1024 * C := by
    rw [show (3 : ℕ) ^ (j + 5) = 27 * 3 ^ (j + 2) by rw [show j + 5 = j + 2 + 3 by omega, pow_add]; norm_num; ring,
      mul_assoc] at hshape
    have hpos : 0 < 3 ^ (j + 2) * z := by positivity
    dsimp only [Y]
    omega
  let k := Y / 256
  have hform : Y = 6 + 2 ^ 8 * k := by
    clear * - hlin
    dsimp only [k]
    norm_num
    omega
  have hT : shortcutStep^[8] Y = 4 * C - 1 := by
    rw [hform, shortcutIterate_add_pow, show shortcutStep^[8] 6 = 1 by decide,
      show shortcutSlope 8 6 = 27 by decide]
    rw [hform] at hlin
    clear * - hlin
    norm_num at hlin
    omega
  exact (separatedOddMixer_label hp (separatedOddMixer_upperBlock (j := j) hz)).trans
    (separatedOddMixer_label hp hT)

private theorem separatedOddMixer_upperThree {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {C j z : ℕ} (hz : 0 < z) (hshape : 512 * C = 3 ^ (j + 4) * z + 89) :
    P (9 * (2 ^ j * z) - 1) ↔ P (4 * C - 1) := by
  let Y := 3 ^ (j + 2) * z - 1
  have hlin : 9 * Y + 98 = 512 * C := by
    rw [show (3 : ℕ) ^ (j + 4) = 9 * 3 ^ (j + 2) by rw [show j + 4 = j + 2 + 2 by omega, pow_add]; norm_num; ring,
      mul_assoc] at hshape
    have hpos : 0 < 3 ^ (j + 2) * z := by positivity
    dsimp only [Y]
    omega
  let k := Y / 512
  have hform : Y = 46 + 2 ^ 9 * k := by
    clear * - hlin
    dsimp only [k]
    norm_num
    omega
  have hT : shortcutStep^[9] Y = 9 * C - 1 := by
    rw [hform, shortcutIterate_add_pow, show shortcutStep^[9] 46 = 8 by decide,
      show shortcutSlope 9 46 = 81 by decide]
    rw [hform] at hlin
    clear * - hlin
    norm_num at hlin
    omega
  have hC : 0 < C := by omega
  have hQ : shortcutStep^[2] (4 * C - 1) = 9 * C - 1 := by
    simpa using adaptive_odd_shift 2 C hC
  exact (separatedOddMixer_label hp (separatedOddMixer_upperBlock (j := j) hz)).trans
    ((separatedOddMixer_label hp hT).trans (separatedOddMixer_label hp hQ).symm)

private theorem separatedOddMixer_yOdd {b p z k : ℕ} (hk : k % 2 = 1)
    (h : 512 * b = 3 ^ p * z + k) : Odd z := by
  have hp : (3 : ℕ) ^ p % 2 = 1 := Nat.odd_iff.mp ((by decide : Odd (3 : ℕ)).pow)
  have hm : (3 ^ p * z) % 2 = 1 := by omega
  rw [Nat.mul_mod, hp, one_mul, Nat.mod_mod] at hm
  exact Nat.odd_iff.mpr hm

private theorem separatedOddMixer_light {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {j z : ℕ} (hj : 4 ≤ j) (hj' : j < 40) (hz : Odd z)
    (h1 : (2 ^ j * z) % 4782969 ≠ 1) (h17 : (2 ^ j * z) % 4782969 ≠ 4782952) :
    W (2 ^ j * z) = 2 ^ j * z := by
  let a := 2 ^ j * z
  change W a = a
  have avoid {m n r : ℕ} (hm : n ∣ m) (hr : a % n ≠ r % n) : a % m ≠ r := by
    intro he
    apply hr
    rw [← he, Nat.mod_mod_of_dvd a hm]
  have h16 : a % 16 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (pow_dvd_pow 2 hj) z)
  have h2 : a % 2 = 0 := by rw [← Nat.mod_mod_of_dvd a (by decide : 2 ∣ 16), h16]
  have h4 : a % 4 ≠ 1 := avoid (n := 2) (by decide) (by omega)
  have hzero : a % 1099511627776 ≠ 0 := by
    have hm : a % 2 ^ (j + 1) = 2 ^ j := by
      obtain ⟨t, ht⟩ := hz
      have hform : a = 2 ^ j + 2 ^ (j + 1) * t := by dsimp only [a]; rw [ht, pow_succ]; ring
      have hlt : (2 : ℕ) ^ j < 2 ^ (j + 1) := by
        rw [pow_succ]
        have : 0 < (2 : ℕ) ^ j := by positivity
        omega
      rw [hform, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _), add_zero, Nat.mod_mod,
        Nat.mod_eq_of_lt hlt]
    exact avoid (pow_dvd_pow 2 (show j + 1 ≤ 40 by omega)) (by rw [hm, Nat.zero_mod]; positivity)
  have hw : extendedTriplingWeight a = a := by
    change a % 4782969 ≠ 1 at h1
    change a % 4782969 ≠ 4782952 at h17
    simp only [extendedTriplingWeight, hzero, h1, h17,
      avoid (m := 8192) (n := 2) (r := 2031) (by decide) (by omega),
      avoid (m := 16) (n := 2) (r := 1) (by decide) (by omega),
      avoid (m := 1099511627776) (n := 2) (r := 1099511627759) (by decide) (by omega),
      avoid (m := 1099511627776) (n := 16) (r := 1099511627768) (by decide) (by omega),
      avoid (m := 1099511627776) (n := 2) (r := 1099511627775) (by decide) (by omega), ite_false, one_mul]
  exact le_antisymm (hW.2.2 a hw (Or.inl h4) (avoid (n := 2) (by decide) (by omega)))
    ((extendedTriplingWeight_ge a).trans (hW.1 a))

private theorem separatedOddMixer_scaledPrice {b j e n z k f : ℕ}
    (hn : n ≤ j) (hscale : 512 * f * 2 ^ n ≤ 3 ^ (n + e)) (hk : 0 < k)
    (h : 512 * b = 3 ^ (j + e) * z + k) : f * (2 ^ j * z) < b := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hpow : (3 : ℕ) ^ (n + t + e) = 3 ^ (n + e) * 3 ^ t := by
    rw [show n + t + e = n + e + t by omega, pow_add]
  have hmul : 512 * (f * (2 ^ (n + t) * z)) ≤ 3 ^ (n + t + e) * z := by
    rw [hpow, pow_add]
    calc
      _ = (512 * f * 2 ^ n) * 2 ^ t * z := by ring
      _ ≤ _ := Nat.mul_le_mul_right z
        (Nat.mul_le_mul hscale (Nat.pow_le_pow_left (by decide : (2 : ℕ) ≤ 3) t))
  exact Nat.lt_of_mul_lt_mul_left (by omega : 512 * (f * (2 ^ (n + t) * z)) < 512 * b)

def TriplingSeparatedOddMixerCovered (b : ℕ) : Prop :=
  ∃ d D g u v j z : ℕ, 6 ≤ d ∧ 2 ≤ g ∧ b = 2 ^ d * u ∧ 3 ^ D * u = 1 + 2 ^ g * v ∧
    (2 ^ j * z) % 9 = 1 ∧
    (40 ≤ j ∨ ((2 ^ j * z) % 4782969 ≠ 1 ∧ (2 ^ j * z) % 4782969 ≠ 4782952)) ∧
    ((D = d + 2 ∧ 4 ≤ j ∧ 512 * b = 3 ^ (j + 5) * z + 323) ∨
      (D = d + 3 ∧ 5 ≤ j ∧ 512 * b = 3 ^ (j + 4) * z + 89))

set_option maxHeartbeats 800000 in
/-- Two reference words with separated odd inverses pay for a helper of arbitrary
eligible dyadic exponent. At larger exponents even the full charged price fits. -/
theorem triplingAgreement_of_separatedOddMixerCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingSeparatedOddMixerCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, g, u, v, j, z, hd, hg, rfl, hshape, h9, hguard, hcase⟩ := h
  let b := 2 ^ d * u
  let C := 2 ^ (D - 3) * u
  have hu : 0 < u := by
    by_contra! he
    simp [show u = 0 by omega] at hshape
    omega
  have hphase : D = d + 2 ∨ D = d + 3 := hcase.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hD : 3 ≤ D := by rcases hphase with h | h <;> omega
  have hLb : b ≤ W b := (extendedTriplingWeight_ge _).trans (hW.1 _)
  have hlu : 38 * u < W b := by
    refine (Nat.mul_lt_mul_of_pos_right ?_ hu).trans_le hLb
    exact (show 38 < (2 : ℕ) ^ 6 by decide).trans_le (Nat.pow_le_pow_right (by decide) hd)
  have hleft := (separatedOddMixer_label hp (shortcutFork_halvings d u)).trans
    (TriplingInitialInterval38.initial_interval hp hW hbelow hu hlu)
  suffices hex : Odd z ∧ 38 * z < b ∧ W (2 ^ j * z) < b ∧
      (P (9 * (2 ^ j * z) - 1) ↔ P (4 * C - 1)) by
    obtain ⟨hz, hl, ha, hQ⟩ := hex
    exact triplingAgreement_of_ternaryIntervalWithReplay hp hW hu hg hD hphase hshape hleft
      (by have := hz.pos; positivity) h9 (ha.trans_le hLb) (shortcutFork_halvings j z) hz.pos
      (hl.trans_le hLb) hQ hbelow
  have prices {n e k : ℕ} (hj : 4 ≤ j) (hn : n ≤ j) (he : 4 ≤ e) (hnine : 9 ≤ j + e)
      (hodd : k % 2 = 1) (hcoeff : 512 * 1 * 2 ^ n ≤ 3 ^ (n + e))
      (hlin : 512 * b = 3 ^ (j + e) * z + k) :
      Odd z ∧ 38 * z < b ∧ W (2 ^ j * z) < b := by
    have hk : 0 < k := by omega
    have hz := separatedOddMixer_yOdd hodd hlin
    have hl : 38 * z < b := by
      have hm : 512 * (38 * z) ≤ 3 ^ (j + e) * z := by
        calc
          _ = (512 * 38) * z := by ring
          _ ≤ _ := Nat.mul_le_mul_right z
            ((show 512 * 38 ≤ (3 : ℕ) ^ 9 by decide).trans (Nat.pow_le_pow_right (by decide) hnine))
      exact Nat.lt_of_mul_lt_mul_left (by omega : 512 * (38 * z) < 512 * b)
    refine ⟨hz, hl, ?_⟩
    by_cases hbig : 40 ≤ j
    · have hc : 512 * 1048576 * (2 : ℕ) ^ 40 ≤ 3 ^ (40 + e) :=
        (show 512 * 1048576 * (2 : ℕ) ^ 40 ≤ 3 ^ (40 + 4) by decide).trans
          (Nat.pow_le_pow_right (by decide) (by omega))
      exact (hW.2.1 _).trans_lt (separatedOddMixer_scaledPrice hbig hc hk hlin)
    · obtain hs | ⟨h1, h17⟩ := hguard
      · exact False.elim (hbig hs)
      · rw [separatedOddMixer_light hW hj (by omega) hz h1 h17]
        simpa using separatedOddMixer_scaledPrice hn hcoeff hk hlin
  rcases hcase with ⟨he, hj, hlin⟩ | ⟨he, hj, hlin⟩
  · change 512 * b = 3 ^ (j + 5) * z + 323 at hlin
    obtain ⟨hz, hl, ha⟩ := prices (n := 4) hj hj (by decide) (by omega) (by decide) (by decide) hlin
    have hCb : b = 2 * C := by
      dsimp only [b, C]
      rw [show d = D - 3 + 1 by omega, pow_succ]
      ring
    have hlinC : 1024 * C = 3 ^ (j + 5) * z + 323 := by rwa [hCb, ← mul_assoc] at hlin
    exact ⟨hz, hl, ha, triplingAgreement_of_separatedOddMixerPhaseTwoUpper hp hz.pos hlinC⟩
  · change 512 * b = 3 ^ (j + 4) * z + 89 at hlin
    obtain ⟨hz, hl, ha⟩ := prices (n := 5) (by omega) hj (by decide) (by omega) (by decide) (by decide) hlin
    have hCb : b = C := by dsimp only [b, C]; rw [show D - 3 = d by omega]
    exact ⟨hz, hl, ha, separatedOddMixer_upperThree hp hz.pos (hCb ▸ hlin)⟩

theorem triplingSeparatedOddMixer_of_residue {d D g u v : ℕ}
    (hd : 6 ≤ d) (hg : 2 ≤ g) (hshape : 3 ^ D * u = 1 + 2 ^ g * v)
    (h : (D = d + 2 ∧ (2 ^ (D - 3) * u) % 1594323 = 1495274) ∨
      (D = d + 3 ∧ (2 ^ (D - 3) * u) % 1594323 = 1313110)) :
    TriplingSeparatedOddMixerCovered (2 ^ d * u) := by
  let b := 2 ^ d * u
  let C := 2 ^ (D - 3) * u
  have protect {a : ℕ} (h81 : a % 81 = 10) :
      a % 9 = 1 ∧ a % 4782969 ≠ 1 ∧ a % 4782969 ≠ 4782952 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← Nat.mod_mod_of_dvd a (by decide : 9 ∣ 81), h81]
    · intro ha
      rw [← Nat.mod_mod_of_dvd a (by decide : 81 ∣ 4782969), ha] at h81
      norm_num at h81
    · intro ha
      rw [← Nat.mod_mod_of_dvd a (by decide : 81 ∣ 4782969), ha] at h81
      norm_num at h81
  rcases h with ⟨he, hC⟩ | ⟨he, hC⟩
  · change C % 1594323 = 1495274 at hC
    have hform : C = 1495274 + 1594323 * (C / 1594323) := by
      simpa [hC] using (Nat.mod_add_div C 1594323).symm
    have hb : b = 2 * C := by
      dsimp only [b, C]
      rw [show d = D - 3 + 1 by omega, pow_succ]
      ring
    let z := 77791 + 82944 * (C / 1594323)
    have h81 : (2 ^ 4 * z) % 81 = 10 := by dsimp only [z]; norm_num; omega
    have hs : 512 * b = 3 ^ (4 + 5) * z + 323 := by
      rw [hb]
      clear * - hform
      dsimp only [z]
      norm_num
      omega
    exact ⟨d, D, g, u, v, 4, z, hd, hg, rfl, hshape, (protect h81).1, Or.inr (protect h81).2,
      Or.inl ⟨he, le_rfl, hs⟩⟩
  · change C % 1594323 = 1313110 at hC
    have hform : C = 1313110 + 1594323 * (C / 1594323) := by
      simpa [hC] using (Nat.mod_add_div C 1594323).symm
    have hb : b = C := by dsimp only [b, C]; rw [show D - 3 = d by omega]
    let z := 34157 + 41472 * (C / 1594323)
    have h81 : (2 ^ 5 * z) % 81 = 10 := by dsimp only [z]; norm_num; omega
    have hs : 512 * b = 3 ^ (5 + 4) * z + 89 := by
      rw [hb]
      clear * - hform
      dsimp only [z]
      norm_num
      omega
    exact ⟨d, D, g, u, v, 5, z, hd, hg, rfl, hshape, (protect h81).1, Or.inr (protect h81).2,
      Or.inr ⟨he, le_rfl, hs⟩⟩

#print axioms triplingAgreement_of_separatedOddMixerCovered
#print axioms triplingAgreement_of_separatedOddMixerPhaseTwoUpper
#print axioms triplingSeparatedOddMixer_of_residue

end CollatzConjecture
