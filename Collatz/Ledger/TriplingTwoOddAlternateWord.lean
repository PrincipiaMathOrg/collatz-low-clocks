import Collatz.Ledger.TriplingUpperTwoOddShallow

namespace CollatzConjecture

open Function

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 700

/-! An upper orbit can have a second affine presentation with more odd
inputs, permitting a cheaper comparison at the same terminal cofactor. -/

/-- The cleared constant for a prescribed shortcut word, with true marking
an odd input. -/
def triplingShortcutWordConstant : List Bool → ℕ
  | [] => 0
  | false :: w => 2 * triplingShortcutWordConstant w
  | true :: w => 3 ^ w.count true + 2 * triplingShortcutWordConstant w

/-- An integer terminal value forces the prescribed parities, so the
cleared equation is sufficient to replay the word. -/
theorem shortcutIterate_of_prescribedWord {w : List Bool} {x y : ℕ}
    (h : 3 ^ w.count true * x + triplingShortcutWordConstant w = 2 ^ w.length * y) :
    shortcutStep^[w.length] x = y := by
  induction w generalizing x with
  | nil => simpa [triplingShortcutWordConstant] using h
  | cons b w ih =>
    let A := if b then 3 * x + 1 else x
    have hform : 3 ^ w.count true * A + 2 * triplingShortcutWordConstant w = 2 * (2 ^ w.length * y) := by
      cases b
      · rw [show (false :: w).count true = w.count true by simp, List.length_cons, pow_succ' 2,
          mul_assoc (2 : ℕ)] at h
        exact h
      · rw [show (true :: w).count true = w.count true + 1 by simp, List.length_cons,
          pow_succ 3, pow_succ' 2, mul_assoc (2 : ℕ)] at h
        change 3 ^ w.count true * 3 * x + (3 ^ w.count true + 2 * triplingShortcutWordConstant w) = _ at h
        change 3 ^ w.count true * (3 * x + 1) + 2 * triplingShortcutWordConstant w = _
        rw [show 3 ^ w.count true * (3 * x + 1) + 2 * triplingShortcutWordConstant w =
          3 ^ w.count true * 3 * x + (3 ^ w.count true + 2 * triplingShortcutWordConstant w) by ring]
        exact h
    have hd : 2 ∣ 3 ^ w.count true * A := by
      have hv : 2 ∣ 3 ^ w.count true * A + 2 * triplingShortcutWordConstant w := by
        rw [hform]
        exact dvd_mul_right _ _
      simpa using Nat.dvd_sub hv (dvd_mul_right (2 : ℕ) (triplingShortcutWordConstant w))
    have hmod : A % 2 = 0 := Nat.mod_eq_zero_of_dvd
      (((by decide : Nat.Coprime 2 3).pow_right _).dvd_of_dvd_mul_left hd)
    have hfirst : 2 * shortcutStep x = A := by
      cases b
      · have he : Even x := Nat.even_iff.mpr hmod
        change 2 * shortcutStep x = x
        rw [shortcutStep, ite_eq_left he]
        have := Nat.even_iff.mp he
        omega
      · change (3 * x + 1) % 2 = 0 at hmod
        have ho : Odd x := Nat.odd_iff.mpr (by omega)
        change 2 * shortcutStep x = 3 * x + 1
        rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
        omega
    have htail : 3 ^ w.count true * shortcutStep x + triplingShortcutWordConstant w = 2 ^ w.length * y := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      calc
        _ = 3 ^ w.count true * (2 * shortcutStep x) + 2 * triplingShortcutWordConstant w := by ring
        _ = _ := by rw [hfirst, hform]
    rw [List.length_cons, iterate_succ_apply]
    exact ih htail

/-- The alternate word starts with two even inputs. Its remaining bits
are certified once for both initial upper phases. -/
structure TriplingTwoOddAlternateProfile (g drop : ℕ) where
  tail : List Bool
  length : tail.length = g
  odds : tail.count true = drop + 2
  constant : 4 * triplingShortcutWordConstant tail = 3 ^ (drop + 2) + triplingTwoOddShallowOffset g

namespace TriplingTwoOddAlternateProfile

def word {g drop : ℕ} (p : TriplingTwoOddAlternateProfile g drop) (phase : Bool) : List Bool :=
  false :: phase :: p.tail

theorem word_length {g drop : ℕ} (p : TriplingTwoOddAlternateProfile g drop) (phase : Bool) :
    (p.word phase).length = g + 2 := by simp [word, p.length]

theorem word_odds {g drop : ℕ} (p : TriplingTwoOddAlternateProfile g drop) (phase : Bool) :
    (p.word phase).count true = drop + 2 + phase.toNat := by cases phase <;> simp [word, p.odds]

theorem word_constant {g drop : ℕ} (p : TriplingTwoOddAlternateProfile g drop) (phase : Bool) :
    triplingShortcutWordConstant (p.word phase) =
      3 ^ (p.word phase).count true + triplingTwoOddShallowOffset g := by
  cases phase
  · rw [p.word_odds false, Bool.toNat_false, Nat.add_zero]
    change 2 * (2 * triplingShortcutWordConstant p.tail) = 3 ^ (drop + 2) + triplingTwoOddShallowOffset g
    rw [← mul_assoc, show (2 : ℕ) * 2 = 4 by decide]
    exact p.constant
  · rw [p.word_odds true, Bool.toNat_true, pow_succ]
    dsimp only [word, triplingShortcutWordConstant]
    rw [p.odds]
    have h := p.constant
    omega

end TriplingTwoOddAlternateProfile

private theorem alternateWordLabel {P : ℕ → Prop} (hp : ∀ a, P a ↔ P (shortcutStep a))
    {a z n : ℕ} (h : shortcutStep^[n] a = z) : P a ↔ P z := by
  subst z
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem alternateWord_upperLabel {P : ℕ → Prop} (hp : ∀ a, P a ↔ P (shortcutStep a))
    {d D u g G X : ℕ} (hu : 0 < u) (hg : 2 ≤ g) (hG : g + 2 ≤ G)
    (hphase : D = d + 2 ∨ D = d + 3)
    (hX : 3 ^ (D + 2) * u + triplingTwoOddShallowOffset g = 2 ^ G * X) :
    P (9 * (2 ^ d * u) - 1) ↔ P X := by
  obtain ⟨v, hv, _, _, hrun, _⟩ := triplingTwoOddShallow_prefix hu hg hG hX
  exact (triplingUpperHalving_upperLabel hp hu hg hphase hv).trans
    ((alternateWordLabel hp hrun).trans (alternateWordLabel hp (shortcutFork_halvings (G - (g + 2)) X)))

/-- A shorter even comparison reaches the original upper endpoint through
the alternate word. Its price is the only rank-specific premise. -/
theorem triplingAgreement_of_twoOddAlternateWithPrice {P : ℕ → Prop}
    (hp : ∀ a, P a ↔ P (shortcutStep a)) {W : ℕ → ℕ}
    {d D u g G X drop : ℕ} (p : TriplingTwoOddAlternateProfile g drop)
    (hd : drop ≤ d) (hd6 : 6 ∣ drop) (hu : 0 < u) (h9 : (2 ^ d * u) % 9 = 1)
    (hg : 2 ≤ g) (hG : g + 2 ≤ G) (hphase : D = d + 2 ∨ D = d + 3)
    (hX : 3 ^ (D + 2) * u + triplingTwoOddShallowOffset g = 2 ^ G * X)
    (hprice : W (2 ^ (d - drop) * u) < W (2 ^ d * u))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let j := d - drop + 2
  let c := 2 ^ (d - drop) * u
  have hcpos : 0 < c := by dsimp [c]; positivity
  have hbc : 2 ^ d * u = 2 ^ drop * c := by
    dsimp only [c]
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hd]
  have hmod : (2 : ℕ) ^ drop ≡ 1 [MOD 9] := by
    obtain ⟨k, hk⟩ := hd6
    rw [hk, pow_mul]
    simpa only [one_pow] using (by decide : (2 : ℕ) ^ 6 ≡ 1 [MOD 9]).pow k
  have hc9 : c % 9 = 1 := by
    have hm := hmod.mul_right c
    rw [← hbc, one_mul] at hm
    change (2 ^ d * u) % 9 = c % 9 at hm
    exact hm.symm.trans h9
  let Y := 2 ^ (G - (g + 2)) * X
  have hY : 2 ^ G * X = 2 ^ (g + 2) * Y := by
    dsimp only [Y]
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hG]
  have hword (phase : Bool) (hj : j + (p.word phase).count true = D + 2) :
      P (3 ^ j * u - 1) ↔ P X := by
    let w := p.word phase
    have hpos : 0 < (3 : ℕ) ^ j * u := by positivity
    have hle : (3 : ℕ) ^ w.count true ≤ 3 ^ w.count true * (3 ^ j * u) :=
      Nat.le_mul_of_pos_right _ hpos
    have hEq : 3 ^ w.count true * (3 ^ j * u - 1) + triplingShortcutWordConstant w =
        2 ^ w.length * Y := calc
      _ = 3 ^ w.count true * (3 ^ j * u) + triplingTwoOddShallowOffset g := by
        rw [Nat.mul_sub, mul_one, p.word_constant phase, ← Nat.add_assoc, Nat.sub_add_cancel hle]
      _ = 3 ^ (D + 2) * u + triplingTwoOddShallowOffset g := by
        rw [← mul_assoc, ← pow_add, show w.count true + j = D + 2 from (Nat.add_comm _ _).trans hj]
      _ = 2 ^ G * X := hX
      _ = _ := by rw [show w.length = g + 2 from p.word_length phase]; exact hY
    exact (alternateWordLabel hp (shortcutIterate_of_prescribedWord hEq)).trans
      (alternateWordLabel hp (shortcutFork_halvings (G - (g + 2)) X))
  have hm : P (3 ^ j * u - 1) ↔ P X := by
    rcases hphase with h | h
    · apply hword false
      rw [p.word_odds false, Bool.toNat_false]
      dsimp [j]
      omega
    · apply hword true
      rw [p.word_odds true, Bool.toNat_true]
      dsimp [j]
      omega
  have hq := adaptive_odd_shift (d - drop) (9 * u) (by positivity)
  have hqL : P (9 * c - 1) ↔ P (3 ^ j * u - 1) := by
    rw [show (2 : ℕ) ^ (d - drop) * (9 * u) = 9 * c by dsimp [c]; ring,
      show (3 : ℕ) ^ (d - drop) * (9 * u) = 3 ^ j * u by dsimp [j]; rw [pow_add]; ring] at hq
    exact alternateWordLabel hp hq
  have hLower := (alternateWordLabel hp (shortcutFork_halvings d u)).trans
    (alternateWordLabel hp (shortcutFork_halvings (d - drop) u)).symm
  have hU := alternateWord_upperLabel hp hu hg hG hphase hX
  exact hLower.trans ((hbelow c hcpos hc9 hprice).trans (hqL.trans (hm.trans hU.symm)))

/-- A drop of at least 21 binary places pays even the full helper cap. -/
theorem triplingAgreement_of_twoOddAlternateWithCap {P : ℕ → Prop}
    (hp : ∀ a, P a ↔ P (shortcutStep a)) {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {d D u g G X drop : ℕ} (p : TriplingTwoOddAlternateProfile g drop)
    (hd : drop ≤ d) (hd6 : 6 ∣ drop) (hdrop : 21 ≤ drop)
    (hu : 0 < u) (h9 : (2 ^ d * u) % 9 = 1)
    (hg : 2 ≤ g) (hG : g + 2 ≤ G) (hphase : D = d + 2 ∨ D = d + 3)
    (hX : 3 ^ (D + 2) * u + triplingTwoOddShallowOffset g = 2 ^ G * X)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let c := 2 ^ (d - drop) * u
  have hcpos : 0 < c := by dsimp [c]; positivity
  have hbc : 2 ^ d * u = 2 ^ drop * c := by
    simp only [c, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hd]
  have hcap : 1048576 < (2 : ℕ) ^ drop :=
    (by decide : 1048576 < 2 ^ 21).trans_le (Nat.pow_le_pow_right (by decide) hdrop)
  have hprice : W c < W (2 ^ d * u) := calc
    _ ≤ 1048576 * c := hW.2.1 _
    _ < 2 ^ drop * c := Nat.mul_lt_mul_of_pos_right hcap hcpos
    _ = 2 ^ d * u := hbc.symm
    _ ≤ _ := (extendedTriplingWeight_ge _).trans (hW.1 _)
  exact triplingAgreement_of_twoOddAlternateWithPrice hp p hd hd6 hu h9 hg hG hphase hX hprice hbelow


/-- The compatibility guards that keep a helper at its numerical price. -/
def TriplingTwoOddAlternateProtected (c : ℕ) : Prop :=
  extendedTriplingWeight c = c ∧ (c % 4 ≠ 1 ∨ (3 * c + 1) % 512 = 128) ∧ c % 262144 ≠ 194543

theorem triplingAgreement_of_twoOddAlternateWithProtected {P : ℕ → Prop}
    (hp : ∀ a, P a ↔ P (shortcutStep a)) {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {d D u g G X drop : ℕ} (p : TriplingTwoOddAlternateProfile g drop)
    (hd : drop ≤ d) (hd6 : 6 ∣ drop) (hdrop : 0 < drop)
    (hu : 0 < u) (h9 : (2 ^ d * u) % 9 = 1)
    (hg : 2 ≤ g) (hG : g + 2 ≤ G) (hphase : D = d + 2 ∨ D = d + 3)
    (hX : 3 ^ (D + 2) * u + triplingTwoOddShallowOffset g = 2 ^ G * X)
    (hprotected : TriplingTwoOddAlternateProtected (2 ^ (d - drop) * u))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let c := 2 ^ (d - drop) * u
  have hcpos : 0 < c := by dsimp [c]; positivity
  have hbc : 2 ^ d * u = 2 ^ drop * c := by
    simp only [c, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hd]
  have hlt : 1 < (2 : ℕ) ^ drop :=
    (by decide : 1 < 2 ^ 1).trans_le (Nat.pow_le_pow_right (by decide) hdrop)
  have hprice : W c < W (2 ^ d * u) := calc
    _ ≤ c := hW.2.2 _ hprotected.1 hprotected.2.1 hprotected.2.2
    _ < 2 ^ drop * c := by
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hlt hcpos
    _ = 2 ^ d * u := hbc.symm
    _ ≤ _ := (extendedTriplingWeight_ge _).trans (hW.1 _)
  exact triplingAgreement_of_twoOddAlternateWithPrice hp p hd hd6 hu h9 hg hG hphase hX hprice hbelow

private def twoOddAlternateTail (g : ℕ) (oddIndices : List ℕ) : List Bool :=
  (List.range g).map (fun i => oddIndices.contains (i + 2))

private def twoOddAlternate17 : TriplingTwoOddAlternateProfile 17 6 :=
  ⟨twoOddAlternateTail 17 [3, 6, 8, 10, 11, 12, 15, 18], by decide, by decide, by decide⟩

private def twoOddAlternate28 : TriplingTwoOddAlternateProfile 28 12 :=
  ⟨twoOddAlternateTail 28 [4, 6, 9, 10, 11, 12, 16, 17, 18, 20, 21, 22, 24, 29], by decide, by decide, by decide⟩

private def twoOddAlternate65 : TriplingTwoOddAlternateProfile 65 24 :=
  ⟨twoOddAlternateTail 65 [5, 7, 8, 12, 13, 15, 19, 23, 28, 30, 32, 34, 37, 38, 40, 41, 44, 45, 47, 51, 52, 56, 60, 62, 63, 66], by decide, by decide, by decide⟩

private def twoOddAlternate70 : TriplingTwoOddAlternateProfile 70 36 :=
  ⟨twoOddAlternateTail 70 [4, 5, 10, 12, 13, 15, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29, 34, 36, 39, 40, 42, 44, 45, 46, 47, 49, 52, 53, 54, 55, 57, 58, 60, 61, 64, 66, 71], by decide, by decide, by decide⟩

/-- Complete upper cofactor families for four favorable constant collisions.
The two larger drops fit under the full cap. -/
def TriplingTwoOddAlternateCovered (b : ℕ) : Prop :=
  ∃ d D u g G X : ℕ, b = 2 ^ d * u ∧ 0 < u ∧ (D = d + 2 ∨ D = d + 3) ∧
    g + 2 ≤ G ∧ Odd X ∧ 3 ^ (D + 2) * u + triplingTwoOddShallowOffset g = 2 ^ G * X ∧
    ((g = 17 ∧ 6 ≤ d ∧ TriplingTwoOddAlternateProtected (2 ^ (d - 6) * u)) ∨
     (g = 28 ∧ 12 ≤ d ∧ TriplingTwoOddAlternateProtected (2 ^ (d - 12) * u)) ∨
     (g = 65 ∧ 24 ≤ d) ∨ (g = 70 ∧ 36 ≤ d))

theorem triplingAgreement_of_twoOddAlternateCovered {P : ℕ → Prop}
    (hp : ∀ a, P a ↔ P (shortcutStep a)) {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hb9 : b % 9 = 1) (h : TriplingTwoOddAlternateCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, u, g, G, X, rfl, hu, hphase, hG, _, hX, hc⟩ := h
  rcases hc with ⟨rfl, hd, hpGuard⟩ | ⟨rfl, hd, hpGuard⟩ | ⟨rfl, hd⟩ | ⟨rfl, hd⟩
  · exact triplingAgreement_of_twoOddAlternateWithProtected hp hW twoOddAlternate17 hd
      (by decide) (by decide) hu hb9 (by decide) hG hphase hX hpGuard hbelow
  · exact triplingAgreement_of_twoOddAlternateWithProtected hp hW twoOddAlternate28 hd
      (by decide) (by decide) hu hb9 (by decide) hG hphase hX hpGuard hbelow
  · exact triplingAgreement_of_twoOddAlternateWithCap hp hW twoOddAlternate65 hd
      (by decide) (by decide) hu hb9 (by decide) hG hphase hX hbelow
  · exact triplingAgreement_of_twoOddAlternateWithCap hp hW twoOddAlternate70 hd
      (by decide) (by decide) hu hb9 (by decide) hG hphase hX hbelow

#print axioms shortcutIterate_of_prescribedWord
#print axioms triplingAgreement_of_twoOddAlternateWithPrice
#print axioms triplingAgreement_of_twoOddAlternateCovered

end CollatzConjecture
