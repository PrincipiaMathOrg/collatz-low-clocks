import Collatz.Ledger.TriplingLowerDepth31Offset6133

namespace CollatzConjecture

open Function

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 600

/-- The initial upper depth of the lower positive reference with the selected phase. -/
def triplingLowerCommonPrefixDepth (D : ℕ) : ℕ :=
  let M := D + D % 2
  if M % 32 = 0 then 7 else if M % 16 = 0 then 6 else if M % 8 = 0 then 5
  else if M % 4 = 0 then 4 else 3

/-- The common word has five odd steps and correction 797 after the initial halvings. -/
def triplingLowerCommonPrefixOffset (a : ℕ) : ℕ := 2 ^ a * 797 - 243

private theorem commonPrefixOffset_add (a : ℕ) :
    triplingLowerCommonPrefixOffset a + 243 = 2 ^ a * 797 := by
  have he : 0 < (2 : ℕ) ^ a := by positivity
  have ha : 243 ≤ (2 : ℕ) ^ a * 797 :=
    (by decide : 243 ≤ 797).trans (by simpa only [one_mul] using Nat.mul_le_mul_right 797 he)
  exact Nat.sub_add_cancel ha

private theorem lowerCommonPrefixLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {n x y : ℕ} (he : shortcutStep^[n] x = y) : P x ↔ P y := by
  subst y
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- Divisibility by the total clock forces the same eight-step word at every phase. -/
theorem triplingLowerCommonPrefix_lift {D u a G X : ℕ}
    (hu : 0 < u) (hG : a + 8 ≤ G)
    (hshape : 3 ^ (D + 5) * u + triplingLowerCommonPrefixOffset a = 2 ^ G * X) :
    ∃ v : ℕ, 3 ^ D * u = 1 + 2 ^ a * v ∧ Odd v ∧
      shortcutStep^[8] v = 2 ^ (G - a - 8) * X := by
  let y := (3 : ℕ) ^ D * u - 1
  have hy : 3 ^ D * u = 1 + y := by
    have hz : 0 < (3 : ℕ) ^ D * u := by positivity
    dsimp [y]
    omega
  have hword : 243 * y + 2 ^ a * 797 = 2 ^ G * X := by
    calc
      _ = 243 * y + (triplingLowerCommonPrefixOffset a + 243) := by rw [commonPrefixOffset_add]
      _ = 243 * (1 + y) + triplingLowerCommonPrefixOffset a := by ring
      _ = _ := by rw [← hy, ← hshape, pow_add]; norm_num; ring
  have hdiv : (2 : ℕ) ^ a ∣ 243 * y := by
    have hmain : (2 : ℕ) ^ a ∣ 243 * y + 2 ^ a * 797 := by
      rw [hword]
      exact (Nat.pow_dvd_pow 2 (by omega : a ≤ G)).trans (dvd_mul_right _ _)
    simpa using Nat.dvd_sub hmain (dvd_mul_right (2 ^ a) 797)
  have hcop : Nat.Coprime (2 ^ a) 243 := (by decide : Nat.Coprime 2 243).pow_left _
  obtain ⟨v, hv⟩ := hcop.dvd_of_dvd_mul_left hdiv
  have hvstep : 243 * v + 797 = 2 ^ (G - a) * X := by
    have hmul : 2 ^ a * (243 * v + 797) = 2 ^ G * X := by
      rw [← hword, hv]
      ring
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2 : ℕ) ^ a)
    rwa [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : a ≤ G)]
  have hvmod : v % 2 ^ 8 = 81 := by
    have he : Nat.ModEq (2 ^ 8) (243 * v + 797) (243 * 81 + 797) := by
      change (243 * v + 797) % 2 ^ 8 = (243 * 81 + 797) % 2 ^ 8
      rw [hvstep, Nat.mod_eq_zero_of_dvd
        ((Nat.pow_dvd_pow 2 (by omega : 8 ≤ G - a)).trans (dvd_mul_right _ _))]
      decide
    exact (Nat.ModEq.add_right_cancel' 797 he).cancel_left_of_coprime (by decide)
  have hvodd : Odd v := by
    rw [Nat.odd_iff, ← Nat.mod_mod_of_dvd v (by decide : 2 ∣ 2 ^ 8), hvmod]
  let q := v / 2 ^ 8
  have hrep : v = 81 + 2 ^ 8 * q := by
    have hpart := Nat.mod_add_div v (2 ^ 8)
    rw [hvmod] at hpart
    exact hpart.symm
  have hw : 2 ^ 8 * shortcutStep^[8] v = 243 * v + 797 := by
    rw [hrep, shortcutIterate_add_pow, show shortcutStep^[8] 81 = 80 by decide,
      show shortcutSlope 8 81 = 243 by decide]
    norm_num
    ring
  have htail : shortcutStep^[8] v = 2 ^ (G - a - 8) * X := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < (2 : ℕ) ^ 8)
    rw [hw, hvstep, ← mul_assoc, ← pow_add, show 8 + (G - a - 8) = G - a by omega]
  exact ⟨v, hy.trans (by rw [hv]), hvodd, htail⟩

/-- A longer actual tail fixes the exact lower width of an odd-cofactor slice. -/
theorem triplingLowerTerminal_exactWidth {M A δ u s t G X : ℕ}
    (hu : u = 3 ^ δ + 2 ^ s * t) (ht : Odd t) (hs : s < G)
    (hshape : 3 ^ M * u + A = 2 ^ G * X) :
    ∃ q : ℕ, Odd q ∧ 3 ^ (M + δ) + A = 2 ^ s * q := by
  let C := (3 : ℕ) ^ (M + δ) + A
  have hsum : C + 2 ^ s * (3 ^ M * t) = 2 ^ s * (2 ^ (G - s) * X) := calc
    _ = 3 ^ M * (3 ^ δ + 2 ^ s * t) + A := by dsimp [C]; rw [pow_add]; ring
    _ = 2 ^ G * X := by rwa [← hu]
    _ = _ := by rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : s ≤ G)]
  have hdiv : 2 ^ s ∣ C + 2 ^ s * (3 ^ M * t) := by rw [hsum]; exact dvd_mul_right _ _
  have hdivC : 2 ^ s ∣ C := by simpa using Nat.dvd_sub hdiv (dvd_mul_right (2 ^ s) (3 ^ M * t))
  obtain ⟨q, hq⟩ := hdivC
  have hrel : q + 3 ^ M * t = 2 ^ (G - s) * X := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2 : ℕ) ^ s)
    rwa [hq, ← mul_add] at hsum
  have hEven : (2 ^ (G - s) * X) % 2 = 0 := Nat.mod_eq_zero_of_dvd
    ((show 2 ∣ (2 : ℕ) ^ (G - s) from Nat.pow_dvd_pow 2 (by omega : 1 ≤ G - s)).trans
      (dvd_mul_right _ _))
  have hOdd : (3 ^ M * t) % 2 = 1 := Nat.odd_iff.mp (((by decide : Odd 3).pow).mul ht)
  rw [← hrel, Nat.add_mod, hOdd] at hEven
  exact ⟨q, Nat.odd_iff.mpr (by omega), hq⟩

private structure LowerCommonPrefixLanding where
  clock : ℕ
  excess : ℕ

private def lowerCommonPrefixSchedule : ℕ → LowerCommonPrefixLanding
  | 2 => ⟨10, 0⟩
  | 3 => ⟨21, 0⟩
  | 4 => ⟨21, 0⟩
  | 5 => ⟨22, 0⟩
  | 6 => ⟨26, 0⟩
  | 7 => ⟨28, 0⟩
  | 8 => ⟨28, 0⟩
  | 9 => ⟨27, 1⟩
  | 10 => ⟨27, 1⟩
  | 11 => ⟨42, 5⟩
  | 12 => ⟨42, 5⟩
  | 13 => ⟨36, 0⟩
  | 14 => ⟨43, 2⟩
  | 15 => ⟨39, 0⟩
  | 16 => ⟨41, 0⟩
  | 17 => ⟨50, 2⟩
  | 18 => ⟨50, 2⟩
  | 19 => ⟨118, 41⟩
  | 20 => ⟨118, 41⟩
  | 21 => ⟨51, 1⟩
  | 22 => ⟨71, 6⟩
  | 23 => ⟨70, 2⟩
  | 24 => ⟨70, 2⟩
  | 25 => ⟨71, 6⟩
  | 26 => ⟨71, 6⟩
  | 27 => ⟨77, 0⟩
  | 28 => ⟨63, 2⟩
  | 29 => ⟨71, 6⟩
  | 30 => ⟨73, 5⟩
  | 31 => ⟨84, 0⟩
  | 32 => ⟨67, 1⟩
  | 33 => ⟨86, 2⟩
  | 34 => ⟨86, 2⟩
  | 35 => ⟨89, 0⟩
  | 36 => ⟨89, 0⟩
  | 37 => ⟨74, 0⟩
  | 38 => ⟨86, 0⟩
  | 39 => ⟨90, 0⟩
  | 40 => ⟨90, 0⟩
  | 41 => ⟨110, 0⟩
  | 42 => ⟨110, 0⟩
  | _ => ⟨0, 0⟩

private def LowerCommonPrefixLanding.Valid (p : LowerCommonPrefixLanding) (D : ℕ) : Prop :=
  let a := triplingLowerCommonPrefixDepth D
  let A := triplingLowerCommonPrefixOffset a
  let M := D + 5
  3 ≤ a ∧ a ≤ 7 ∧
    (shortcutRationalNumeratorStep ((3 : ℤ) ^ M))^[p.clock] (-(A : ℤ)) = 3 ^ M ∧
    shortcutRationalOddCount ((3 : ℤ) ^ M) p.clock (-(A : ℤ)) = M + p.excess ∧
    p.clock ≤ 175 ∧ 13 ≤ (175 - p.clock) / 2 + p.excess - 1 ∧
    triplingPositiveMixedProxy (triplingProtectedUpperTerminalIndex p.clock p.excess (a + 86) 175) 1 < 2 ^ (175 - 36) ∧
    triplingPositiveMixedProxy (triplingProtectedUpperTerminalIndex p.clock p.excess (a + 86) 176) 1 < 2 ^ (176 - 36)

private instance (p : LowerCommonPrefixLanding) (D : ℕ) : Decidable (p.Valid D) := by
  unfold LowerCommonPrefixLanding.Valid
  infer_instance

private theorem lowerCommonPrefixSchedule_valid {D : ℕ} (hmin : 2 ≤ D) (hmax : D ≤ 42) :
    (lowerCommonPrefixSchedule D).Valid D := by
  interval_cases D <;> decide

private theorem lowerCommonPrefixSize {d D a : ℕ} (hd : d ≤ 39) (hD : D ≤ d + 3) (ha : a ≤ 7) :
    (3 : ℕ) ^ (D + 5) + triplingLowerCommonPrefixOffset a < 2 ^ (d + 36) := by
  have hP : (3 : ℕ) ^ (D + 5) * 2 ^ (39 - d) ≤ 3 ^ 47 := calc
    _ ≤ 3 ^ (d + 8) * 3 ^ (39 - d) := Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [← pow_add, show d + 8 + (39 - d) = 47 by omega]
  have hA : triplingLowerCommonPrefixOffset a ≤ 101773 := calc
    _ ≤ 2 ^ 7 * 797 - 243 := Nat.sub_le_sub_right
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ha)) _
    _ = _ := by decide
  have hs : ((3 : ℕ) ^ (D + 5) + triplingLowerCommonPrefixOffset a) * 2 ^ (39 - d) <
      2 ^ (d + 36) * 2 ^ (39 - d) := calc
    _ ≤ 3 ^ 47 + 101773 * 2 ^ 39 := by
      rw [add_mul]
      exact Nat.add_le_add hP (Nat.mul_le_mul hA (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))
    _ < 2 ^ 75 := by decide
    _ = _ := by rw [← pow_add, show d + 36 + (39 - d) = 75 by omega]
  exact Nat.lt_of_mul_lt_mul_right hs

/-- One eight-step upper checkpoint covers an unbounded terminal tail at every shallow phase. -/
def TriplingLowerCommonPrefixCovered (b : ℕ) : Prop :=
  ∃ d D u G X : ℕ, d ≤ 39 ∧ (D = d + 2 ∨ D = d + 3) ∧ b = 2 ^ d * u ∧ 0 < u ∧
    175 ≤ G ∧ Odd X ∧ 3 ^ (D + 5) * u + triplingLowerCommonPrefixOffset (triplingLowerCommonPrefixDepth D) = 2 ^ G * X

theorem triplingAgreement_of_lowerCommonPrefixCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hcovered : TriplingLowerCommonPrefixCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, u, G, X, hd, hphase, rfl, hu, hG, hX, hshape⟩ := hcovered
  let b := (2 : ℕ) ^ d * u
  let a := triplingLowerCommonPrefixDepth D
  let A := triplingLowerCommonPrefixOffset a
  let p := lowerCommonPrefixSchedule D
  have hvalid : p.Valid D := lowerCommonPrefixSchedule_valid (by omega) (by omega)
  obtain ⟨haMin, haMax, hLanding, hCount, hL, hi, hPrice0, hPrice1⟩ := hvalid
  change 3 ≤ a at haMin
  change a ≤ 7 at haMax
  obtain ⟨v, hv, hvOdd, htail⟩ := triplingLowerCommonPrefix_lift hu (by omega : a + 8 ≤ G) hshape
  have hU : P (9 * b - 1) ↔ P X := (triplingUpperHalving_upperLabel hp hu (by omega : 2 ≤ a) hphase hv).trans
    ((lowerCommonPrefixLabel hp htail).trans (lowerCommonPrefixLabel hp (shortcutFork_halvings (G - a - 8) X)))
  have hL' : P b ↔ P u := lowerCommonPrefixLabel hp (shortcutFork_halvings d u)
  have hsize : 2 ^ G * X < 2 ^ 36 * b := calc
    _ = 3 ^ (D + 5) * u + A := hshape.symm
    _ ≤ (3 ^ (D + 5) + A) * u := by
      rw [add_mul]
      exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left A hu) _
    _ < 2 ^ (d + 36) * u := Nat.mul_lt_mul_of_pos_right (lowerCommonPrefixSize hd (by omega) haMax) hu
    _ = _ := by dsimp only [b]; rw [pow_add, mul_comm ((2 : ℕ) ^ d) (2 ^ 36), mul_assoc]
  let Y := (2 : ℕ) ^ (G - (a + 86)) * X
  have hred : 2 ^ (G - a) * X = 3 ^ 5 * v + 797 := by
    have hword : 2 ^ a * (3 ^ 5 * v + 797) = 2 ^ G * X := calc
      _ = 3 ^ 5 * (2 ^ a * v) + (A + 243) := by rw [commonPrefixOffset_add]; ring
      _ = 3 ^ 5 * (3 ^ D * u) + A := by rw [hv]; norm_num; ring
      _ = _ := by rw [← hshape, pow_add, mul_assoc]; ring
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2 : ℕ) ^ a)
    rw [hword, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : a ≤ G)]
  have hmod : Y % 81 = 8 := by
    have hz : (3 ^ 5 * v) % 81 = 0 := Nat.mod_eq_zero_of_dvd
      ((show 81 ∣ (3 : ℕ) ^ 5 by decide).trans (dvd_mul_right _ _))
    have hYe : (2 : ℕ) ^ 86 * Y = 2 ^ (G - a) * X := by
      dsimp only [Y]
      rw [← mul_assoc, ← pow_add, show 86 + (G - (a + 86)) = G - a by omega]
    have he : Nat.ModEq 81 (2 ^ 86 * Y) (2 ^ 86 * 8) := by
      change (2 ^ 86 * Y) % 81 = (2 ^ 86 * 8) % 81
      rw [hYe, hred, Nat.add_mod, hz]
      decide
    exact he.cancel_left_of_coprime (by decide)
  have hsigned : (3 : ℤ) ^ (D + 5) * (u : ℤ) + (A : ℤ) = 2 ^ G * (X : ℤ) := by exact_mod_cast hshape
  exact triplingAgreement_of_protectedUpperTerminalFromBases hp hW hL' hU hX hsigned
    (clock := p.clock) (E := p.excess) (drop := a + 86) (base := 175) (scale := 36)
    hLanding hCount hG hL (by omega) (by omega) hmod hsize hi (by omega) hPrice0 hPrice1 hbelow

#print axioms triplingLowerCommonPrefix_lift
#print axioms triplingLowerTerminal_exactWidth
#print axioms triplingAgreement_of_lowerCommonPrefixCovered

end CollatzConjecture
