import Collatz.Ledger.TriplingSeparatedOddMixer
import Collatz.Ledger.TriplingTernaryIntervalLowerReplay

namespace CollatzConjecture

open Function

private theorem separatedThird_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {i a x : ℕ} (h : shortcutStep^[i] a = x) : P a ↔ P x := by
  subst x
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The index-three lower reference reaches one in fifteen shortcuts.
Its eight odd inputs cancel the eight ternary factors in the denominator. -/
theorem triplingSeparatedPhaseTwo_thirdReplay {z t : ℕ}
    (h : 6561 * z + 323 = 32768 * t) :
    shortcutStep^[15] z = 1 + t := by
  have hc : (6561 : ℤ) * (z : ℤ) + 323 = 32768 * (t : ℤ) := by exact_mod_cast h
  have hshape : (3 : ℤ) ^ 8 * (z : ℤ) = -323 + 2 ^ (15 + 2 * 0) * (t : ℤ) := by
    norm_num
    omega
  simpa using triplingRationalReference_landOneThenCycles (p := 8) (k := 15) (e := 8) (m := 0)
    (a := -323) (by decide) hshape (by decide) (by decide)

def TriplingSeparatedPhaseTwoThirdCovered (b : ℕ) : Prop :=
  ∃ d g u v z : ℕ, 6 ≤ d ∧ 2 ≤ g ∧ b = 2 ^ d * u ∧
    3 ^ (d + 2) * u = 1 + 2 ^ g * v ∧ 512 * b = 6561 * z + 323 ∧
    (8 * z) % 9 = 1 ∧ (8 * z) % 4782969 ≠ 1 ∧ (8 * z) % 4782969 ≠ 4782952

private theorem separatedThird_helperWeight {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {z : ℕ} (hz : z % 4 = 1) (h1 : (8 * z) % 4782969 ≠ 1) (h17 : (8 * z) % 4782969 ≠ 4782952) :
    W (8 * z) = 8 * z := by
  let a := 8 * z
  change W a = a
  have ha2 : a % 2 = 0 := by dsimp only [a]; omega
  have ha32 : a % 32 = 8 := by dsimp only [a]; omega
  have avoid {m n r : ℕ} (hm : n ∣ m) (hr : a % n ≠ r % n) : a % m ≠ r := by
    intro he
    apply hr
    rw [← he, Nat.mod_mod_of_dvd a hm]
  have he : extendedTriplingWeight a = a := by
    change a % 4782969 ≠ 1 at h1
    change a % 4782969 ≠ 4782952 at h17
    simp only [extendedTriplingWeight, h1, h17,
      avoid (m := 8192) (n := 2) (r := 2031) (by decide) (by omega),
      avoid (m := 16) (n := 2) (r := 1) (by decide) (by omega),
      avoid (m := 1099511627776) (n := 2) (r := 1099511627759) (by decide) (by omega),
      avoid (m := 1099511627776) (n := 32) (r := 1099511627768) (by decide) (by omega),
      avoid (m := 1099511627776) (n := 2) (r := 1099511627775) (by decide) (by omega),
      avoid (m := 1099511627776) (n := 32) (r := 0) (by decide) (by omega), ite_false, one_mul]
  exact le_antisymm (hW.2.2 a he (Or.inl (avoid (n := 2) (by decide) (by omega)))
      (avoid (n := 2) (by decide) (by omega))) ((extendedTriplingWeight_ge a).trans (hW.1 a))

private theorem separatedThird_lower {z t : ℕ} (h : 6561 * z + 323 = 32768 * t) :
    shortcutStep^[18] (8 * z) = 1 + t := by
  calc
    shortcutStep^[18] (8 * z) = shortcutStep^[15] (shortcutStep^[3] (8 * z)) := by
      exact iterate_add_apply shortcutStep 15 3 (8 * z)
    _ = shortcutStep^[15] z := congrArg _ (by
      simpa only [show (2 : ℕ) ^ 3 = 8 by decide] using shortcutFork_halvings 3 z)
    _ = 1 + t := triplingSeparatedPhaseTwo_thirdReplay h

set_option maxHeartbeats 1200000 in
theorem triplingAgreement_of_separatedPhaseTwoThirdAtPrice {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {d g u v z : ℕ} (hd : 6 ≤ d) (hg : 2 ≤ g)
    (hshape : 3 ^ (d + 2) * u = 1 + 2 ^ g * v)
    (hz : 512 * (2 ^ d * u) = 6561 * z + 323) (h9 : (8 * z) % 9 = 1)
    (ha : W (8 * z) < W (2 ^ d * u))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let b := 2 ^ d * u
  let C := 2 ^ (d - 1) * u
  let t := 2 ^ (d - 6) * u
  have hbc : b = 2 * C := by
    dsimp only [b, C]
    conv_lhs => rw [show d = d - 1 + 1 by omega, pow_succ]
    ring
  have hbt : b = 64 * t := by
    dsimp only [b, t]
    conv_lhs => rw [show d = d - 6 + 6 by omega, pow_add]
    norm_num
    ring
  have hzn : 512 * b = 6561 * z + 323 := hz
  have hzpos : 0 < z := by
    clear * - hzn
    omega
  have hu : 0 < u := by
    by_cases hu : u = 0
    · have h0 : b = 0 := (congrArg (fun x : ℕ => 2 ^ d * x) hu).trans (Nat.mul_zero _)
      clear * - h0 hzn
      omega
    · exact Nat.pos_of_ne_zero hu
  have hlin : 6561 * z + 323 = 32768 * t := by
    calc
      6561 * z + 323 = 512 * b := hzn.symm
      _ = 512 * (64 * t) := congrArg (fun x : ℕ => 512 * x) hbt
      _ = 32768 * t := (Nat.mul_assoc 512 64 t).symm
  have ht : 2 ≤ t := by clear * - hlin; omega
  have hstep := separatedThird_lower hlin
  have hbound : b ≤ W b := (extendedTriplingWeight_ge _).trans (hW.1 _)
  have hleftPrice : 38 * u < b :=
    Nat.mul_lt_mul_of_pos_right ((show 38 < (2 : ℕ) ^ 6 by decide).trans_le
      (Nat.pow_le_pow_right (by decide) hd)) hu
  have hrightPrice : 38 * (1 + t) < b := by clear * - hbt ht; omega
  have hleft := (separatedThird_label hp (shortcutFork_halvings d u)).trans
    (TriplingInitialInterval38.initial_interval hp hW hbelow hu (hleftPrice.trans_le hbound))
  have hsub : d - 1 = d + 2 - 3 := by clear * - d; omega
  have hCeq : C = 2 ^ (d + 2 - 3) * u := congrArg (fun j : ℕ => 2 ^ j * u) hsub
  have hContact : P (9 * (8 * z) - 1) ↔ P (4 * C - 1) :=
    triplingAgreement_of_separatedOddMixerPhaseTwoUpper hp (j := 3) hzpos (calc
      1024 * C = 512 * (2 * C) := Nat.mul_assoc 512 2 C
      _ = 512 * b := congrArg (fun x : ℕ => 512 * x) hbc.symm
      _ = 6561 * z + 323 := hzn)
  have hD : 3 ≤ d + 2 := by clear * - hd; omega
  have hupper : P (9 * (8 * z) - 1) ↔ P (4 * (2 ^ (d + 2 - 3) * u) - 1) :=
    (congrArg (fun n : ℕ => P (9 * (8 * z) - 1) ↔ P (4 * n - 1)) hCeq).mp hContact
  exact triplingAgreement_of_ternaryIntervalWithReplay hp hW hu hg hD (Or.inl rfl) hshape hleft
    (by positivity : 0 < 8 * z) h9 ha hstep (by positivity) (hrightPrice.trans_le hbound) hupper hbelow

theorem triplingAgreement_of_separatedPhaseTwoThirdCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingSeparatedPhaseTwoThirdCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨d, g, u, v, z, hd, hg, rfl, hshape, hz, h9, h1, h17⟩ := h
  have hz4 : z % 4 = 1 := by clear * - hz; omega
  have hlight := separatedThird_helperWeight hW hz4 h1 h17
  have hcheap : 8 * z < 2 ^ d * u := by clear * - hz; omega
  have hbound := (extendedTriplingWeight_ge (2 ^ d * u)).trans (hW.1 _)
  have hprice : W (8 * z) < W (2 ^ d * u) := by rw [hlight]; exact hcheap.trans_le hbound
  exact triplingAgreement_of_separatedPhaseTwoThirdAtPrice hp hW hd hg hshape hz h9 hprice hbelow

#print axioms triplingSeparatedPhaseTwo_thirdReplay
#print axioms triplingAgreement_of_separatedPhaseTwoThirdAtPrice
#print axioms triplingAgreement_of_separatedPhaseTwoThirdCovered

end CollatzConjecture
