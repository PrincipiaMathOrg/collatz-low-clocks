import Collatz.Ledger.TriplingLowerPositiveAffine
import Collatz.Ledger.SignedShortcutClock
import Collatz.Ledger.TriplingLowerPhaseThirtyFour

namespace CollatzConjecture

open Function

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 700

private theorem lowerCofactorLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {n a b : ℕ} (h : shortcutStep^[n] a = b) : P a ↔ P b := by
  subst b
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private structure LowerCofactorTemplate where
  seed : ℕ
  precision : ℕ
  exponent : ℕ
  currentClock : ℕ
  entryClock : ℕ

private def LowerCofactorTemplate.step (a : LowerCofactorTemplate) (bound δ : ℕ) :
    TriplingLowerAffineStep :=
  { helper := ⟨a.seed, 2 ^ (bound - a.precision) * 3 ^ (a.exponent - δ)⟩
    reverse := true
    currentClock := a.currentClock
    entryClock := a.entryClock }

private structure LowerCofactorProfile where
  depth : ℕ
  clock : ℕ
  oddCount : ℕ
  destination : ℕ
  terminalPrecision : ℕ
  terminalExponent : ℕ
  finalLeft : ℕ
  finalRight : ℕ
  path : List LowerCofactorTemplate

private def lowerCofactorSharedPath : List LowerCofactorTemplate :=
  [⟨1795032190, 123, 97, 0, 30⟩, ⟨64705051, 85, 70, 18, 56⟩,
   ⟨107720119, 70, 61, 0, 15⟩, ⟨447821938, 41, 44, 0, 29⟩,
   ⟨3935935, 51, 46, 15, 5⟩, ⟨1166203, 48, 43, 0, 3⟩,
   ⟨38785780, 16, 26, 0, 32⟩, ⟨8181379, 23, 29, 14, 7⟩]

private def lowerCofactorShared (depth clock odds : ℕ) : LowerCofactorProfile :=
  ⟨depth, clock, odds, 647671754, 68, 43, 46, 1, lowerCofactorSharedPath⟩

private def lowerCofactorShort (M depth clock odds : ℕ) : LowerCofactorProfile :=
  ⟨depth, clock, odds, 1, depth + clock, M + odds, 0, 0, []⟩

private def lowerCofactorSchedule : ℕ → LowerCofactorProfile
  | 2 => lowerCofactorShort 2 3 0 0
  | 4 => lowerCofactorShort 4 4 4 1
  | 6 => lowerCofactorShort 6 3 59 33
  | 8 => lowerCofactorShort 8 5 19 7
  | 10 => lowerCofactorShort 10 3 29 10
  | 12 => lowerCofactorShort 12 4 85 44
  | 14 => lowerCofactorShort 14 3 86 42
  | 16 => lowerCofactorShort 16 6 64 28
  | 18 => lowerCofactorShort 18 3 124 62
  | 20 => lowerCofactorShort 20 4 93 41
  | 22 => ⟨3, 127, 65, 251, 127, 80, 12, 0, [⟨46, 115, 76, 0, 15⟩]⟩
  | 24 => ⟨5, 130, 72, 146081, 127, 80, 34, 0, [⟨84250, 93, 69, 0, 42⟩]⟩
  | 26 => ⟨3, 127, 67, 173132, 149, 94, 35, 0, [⟨192151, 114, 83, 0, 16⟩]⟩
  | 28 => ⟨4, 126, 63, 19273, 127, 80, 43, 0, [⟨6571, 84, 61, 0, 46⟩]⟩
  | 30 => ⟨3, 127, 63, 173132, 149, 94, 35, 0, [⟨192151, 114, 83, 0, 16⟩]⟩
  | 32 => ⟨7, 123, 61, 173132, 149, 94, 35, 0, [⟨192151, 114, 83, 0, 16⟩]⟩
  | 34 => lowerCofactorShared 3 150 81
  | 36 => lowerCofactorShared 4 149 79
  | 38 => lowerCofactorShared 3 150 77
  | 40 => lowerCofactorShared 5 148 75
  | 42 => lowerCofactorShared 3 150 73
  | _ => lowerCofactorShort 0 0 0 0

private def LowerCofactorProfile.seed (p : LowerCofactorProfile) (M : ℕ) : ℕ := (3 ^ M - 1) / 2 ^ p.depth

private def LowerCofactorProfile.start (p : LowerCofactorProfile) (B M δ : ℕ) : TriplingLowerAffineForm :=
  ⟨p.destination, 2 ^ (B - (p.depth + p.clock)) * 3 ^ (M + p.oddCount - δ)⟩

private def LowerCofactorProfile.finish (p : LowerCofactorProfile) (B δ : ℕ) : TriplingLowerAffineForm :=
  ⟨1, 2 ^ (B - p.terminalPrecision) * 3 ^ (p.terminalExponent - δ)⟩

private def lowerCofactorIndex (h e s : ℕ) : ℕ := max (s / 2 - 1) ((s - h) / 2 + e - 1)

private def LowerCofactorProfile.Valid (p : LowerCofactorProfile) (B M δ : ℕ) : Prop :=
  2 ≤ p.depth ∧ 3 ^ M = 1 + 2 ^ p.depth * p.seed M ∧
    shortcutStep^[p.clock] (p.seed M) = p.destination ∧ shortcutSlope p.clock (p.seed M) = 3 ^ p.oddCount ∧
    p.depth + p.clock ≤ B ∧ p.terminalPrecision ≤ B ∧
    13 ≤ (B - p.terminalPrecision) / 2 + (p.terminalExponent - 1) - 1 ∧
    triplingPositiveMixedProxy (lowerCofactorIndex p.terminalPrecision p.terminalExponent B) 1 < 2 ^ (B + (M - (3 + δ))) ∧
    triplingPositiveMixedProxy (lowerCofactorIndex p.terminalPrecision p.terminalExponent (B + 1)) 1 <
      2 ^ (B + 1 + (M - (3 + δ))) ∧
    triplingLowerAffineCheck (2 ^ (B + (M - (3 + δ)))) (p.finish B δ) p.finalLeft p.finalRight
      (p.start B M δ) (p.path.map (fun a => a.step B δ)) = true

private instance (p : LowerCofactorProfile) (B M δ : ℕ) : Decidable (p.Valid B M δ) := by
  unfold LowerCofactorProfile.Valid
  infer_instance

private theorem lowerCofactorSchedule_valid {M δ : ℕ} (hmin : 2 ≤ M) (hmax : M ≤ 42)
    (he : Even M) (hδ : δ ≤ 1) : (lowerCofactorSchedule M).Valid 153 M δ := by
  have hm := Nat.even_iff.mp he
  rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;>
    interval_cases M <;> first | decide | norm_num at hm

private theorem lowerCofactorWindowPrice {B M δ h e s t : ℕ} (hB : 30 ≤ B) (hh : h ≤ B)
    (h0 : triplingPositiveMixedProxy (lowerCofactorIndex h e B) 1 < 2 ^ (B + (M - (3 + δ))))
    (h1 : triplingPositiveMixedProxy (lowerCofactorIndex h e (B + 1)) 1 < 2 ^ (B + 1 + (M - (3 + δ))))
    (hs : B ≤ s) (ht : 0 < t) : triplingPositiveMixedProxy (lowerCofactorIndex h e s) t < 2 ^ (s + (M - (3 + δ))) * t := by
  let S := if s % 2 = B % 2 then B else B + 1
  let k := (s - S) / 2
  let J := lowerCofactorIndex h e S
  have hS : B ≤ S := by dsimp [S]; split_ifs <;> omega
  have hsEq : s = S + 2 * k := by dsimp only [S, k]; split_ifs <;> omega
  have hJ : 9 ≤ J := (show 9 ≤ S / 2 - 1 by omega).trans (le_max_left _ _)
  have hidx : lowerCofactorIndex h e s = J + k := by
    dsimp [J, lowerCofactorIndex]
    omega
  have hbase : triplingPositiveMixedProxy J 1 < 2 ^ (S + (M - (3 + δ))) := by
    dsimp only [J, S]
    split_ifs <;> assumption
  rw [hidx, triplingPositiveMixedProxy, show J + k - 9 = (J - 9) + k by omega, pow_add]
  let A := (2 : ℕ) ^ 24 * 3 ^ (J - 9)
  have hX : 0 < (4 : ℕ) ^ k * t := by positivity
  have h172 : 172 ≤ 172 * (4 ^ k * t) := by simpa only [mul_one] using Nat.mul_le_mul_left 172 hX
  have h3 : 3 ^ k * t ≤ (4 : ℕ) ^ k * t := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
  calc
    _ = 172 + A * (3 ^ k * t) := by dsimp [A]; ring
    _ ≤ (172 + A) * (4 ^ k * t) := by rw [add_mul]; exact Nat.add_le_add h172 (Nat.mul_le_mul_left _ h3)
    _ < 2 ^ (S + (M - (3 + δ))) * (4 ^ k * t) :=
      Nat.mul_lt_mul_of_pos_right (by simpa [triplingPositiveMixedProxy, A] using hbase) hX
    _ = _ := by
      rw [show s + (M - (3 + δ)) = (S + (M - (3 + δ))) + 2 * k by omega,
        pow_add (2 : ℕ) (S + (M - (3 + δ))) (2 * k), pow_mul]
      ring

/-- The lower phase fixes a depth floor for each choice of δ. -/
theorem triplingLowerCofactor_precisionBudget {M d δ u s t : ℕ} (hM : M ≤ d + 3 + δ)
    (hu : u = 3 ^ δ + 2 ^ s * t) : 2 ^ (s + (M - (3 + δ))) * t ≤ 2 ^ d * u := by
  have hs : 2 ^ s * t ≤ u := by rw [hu]; exact Nat.le_add_left _ _
  rw [add_comm s, pow_add, mul_assoc]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) hs

private theorem lowerCofactorFinish {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {B M δ d u s t h e : ℕ} (hB : 35 ≤ B) (hh : h ≤ B) (hs : B ≤ s) (hδ : δ ≤ 1)
    (hM : M ≤ d + 3 + δ) (hu : u = 3 ^ δ + 2 ^ s * t) (ht : Odd t)
    (hminimum : 13 ≤ (B - h) / 2 + (e - 1) - 1)
    (hp0 : triplingPositiveMixedProxy (lowerCofactorIndex h e B) 1 < 2 ^ (B + (M - (3 + δ))))
    (hp1 : triplingPositiveMixedProxy (lowerCofactorIndex h e (B + 1)) 1 < 2 ^ (B + 1 + (M - (3 + δ))))
    (hupper : P (9 * (2 ^ d * u) - 1) ↔ P (1 + 2 ^ (s - h) * (3 ^ (e - δ) * t)))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let x := s - 5 * δ
  let y := s - h
  let i := x / 2 + 2 * δ - 1
  let j := y / 2 + (e - δ) - 1
  have hleft : shortcutStep^[5 * δ] u = 1 + 2 ^ x * (3 ^ (2 * δ) * t) := by
    have hc : shortcutStep^[5 * δ] (3 ^ δ) = 1 ∧ shortcutSlope (5 * δ) (3 ^ δ) = 3 ^ (2 * δ) := by
      rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide
    rw [hu, show s = 5 * δ + x by dsimp [x]; omega, pow_add, mul_assoc,
      shortcutIterate_add_pow, hc.1, hc.2]
    ring
  have hi : 13 ≤ i := by dsimp [i, x]; omega
  have hj : 13 ≤ j := by dsimp [j, y]; omega
  have hJ : max i j ≤ lowerCofactorIndex h e s := by
    dsimp [i, j, x, y, lowerCofactorIndex]
    omega
  have hmon : triplingPositiveMixedProxy (max i j) t ≤
      triplingPositiveMixedProxy (lowerCofactorIndex h e s) t := by
    unfold triplingPositiveMixedProxy
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (by omega)))) _
  have hprice := hmon.trans_lt ((lowerCofactorWindowPrice (by omega) hh hp0 hp1 hs ht.pos).trans_le
    (triplingLowerCofactor_precisionBudget hM hu))
  have hL := (lowerCofactorLabel hp hleft).trans
    (triplingRationalBridgePhase hp (i := i) ht (by dsimp [i]; omega))
  have hR := hupper.trans (triplingRationalBridgePhase hp (i := j) ht (by dsimp [j]; omega))
  have hwindow := triplingPositive_protectedPhaseWindow hp hW (i := i) (j := j) (e := x % 2) (f := y % 2)
    hi hj (by omega) (by omega) ht hprice hbelow
  exact (lowerCofactorLabel hp (shortcutFork_halvings d u)).trans (hL.trans (hwindow.trans hR.symm))

private theorem lowerCofactorApply {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {B d D δ u s t : ℕ} (p : LowerCofactorProfile) (hc : p.Valid B (D + δ) δ) (hB : 35 ≤ B)
    (hδ : δ ≤ 1) (hd : D = d + 2 ∨ D = d + 3) (hs : B ≤ s)
    (hu : u = 3 ^ δ + 2 ^ s * t) (ht : Odd t)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let M := D + δ
  let X := 2 ^ (s - B) * t
  let v := p.seed M + 2 ^ (s - p.depth) * (3 ^ D * t)
  obtain ⟨ha, hfactor, hdest, hsl, hclock, hterm, hminimum, hp0, hp1, hpath⟩ := hc
  have hM : M ≤ d + 3 + δ := by dsimp [M]; omega
  have hfund := triplingLowerCofactor_precisionBudget hM hu
  have ht' := ht.pos
  have hX : 0 < X := by dsimp [X]; positivity
  have hbudget : 2 ^ (B + (M - (3 + δ))) * X ≤ 2 ^ d * u := by
    dsimp only [X]
    rw [← mul_assoc, ← pow_add, show B + (M - (3 + δ)) + (s - B) = s + (M - (3 + δ)) by omega]
    exact hfund
  have hshape : 3 ^ D * u = 1 + 2 ^ p.depth * v := by
    rw [hu, mul_add, ← pow_add, hfactor]
    dsimp only [v, M]
    rw [show (2 : ℕ) ^ s = 2 ^ p.depth * 2 ^ (s - p.depth) by rw [← pow_add, Nat.add_sub_of_le (by omega)]]
    ring
  have hupper := triplingUpperHalving_upperLabel hp (by rw [hu]; positivity) ha hd hshape
  have hstart : shortcutStep^[p.clock] v = (p.start B M δ).value X := by
    dsimp only [v, LowerCofactorProfile.start, TriplingLowerAffineForm.value, X, M]
    rw [show s - p.depth = p.clock + ((B - (p.depth + p.clock)) + (s - B)) by omega,
      pow_add, mul_assoc, shortcutIterate_add_pow, hdest, hsl, pow_add]
    rw [show D + δ + p.oddCount - δ = p.oddCount + D by omega, pow_add (3 : ℕ) p.oddCount D]
    ring
  have hfinish : (p.finish B δ).value X = 1 + 2 ^ (s - p.terminalPrecision) * (3 ^ (p.terminalExponent - δ) * t) := by
    dsimp only [LowerCofactorProfile.finish, TriplingLowerAffineForm.value, X]
    rw [show s - p.terminalPrecision = (B - p.terminalPrecision) + (s - B) by omega,
      pow_add]
    ring
  have hright := triplingLowerAffinePath_labels hp hW hpath hX hbudget hbelow
  rw [hfinish] at hright
  exact lowerCofactorFinish hp hW hB hterm hs hδ hM hu ht hminimum hp0 hp1
    (hupper.trans ((lowerCofactorLabel hp hstart).trans hright)) hbelow

/-- All lower-positive profiles have an affine return when the lower precision is at least 153. -/
def TriplingLowerPositiveCofactorCovered (b : ℕ) : Prop :=
  ∃ d D δ u s t : ℕ, d ≤ 39 ∧ δ ≤ 1 ∧ (D = d + 2 ∨ D = d + 3) ∧ Even (D + δ) ∧
    b = 2 ^ d * u ∧ u = 3 ^ δ + 2 ^ s * t ∧ Odd t ∧ 153 ≤ s

theorem triplingAgreement_of_lowerPositiveCofactorCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingLowerPositiveCofactorCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, s, t, h39, hδ, hd, he, rfl, hu, ht, hs⟩ := hc
  have hmax : D + δ ≤ 42 := by have hh := Nat.even_iff.mp he; omega
  exact lowerCofactorApply hp hW _ (lowerCofactorSchedule_valid (by omega) hmax he hδ)
    (by decide) hδ hd hs hu ht hbelow

private def lowerCofactorPredecessor (B depth M : ℕ) : LowerCofactorProfile :=
  let r := (3 ^ M - 1) / 2 ^ depth
  let clock := B - depth
  ⟨depth, clock, shortcutOddCount clock r, shortcutStep^[clock] r, 68, 43, 46, 1,
    ⟨1795032190, 123, 97, 0, B - 123⟩ :: lowerCofactorSharedPath.drop 1⟩

private def lowerCofactorEarlySchedule (B M : ℕ) : LowerCofactorProfile :=
  match M with
  | 36 => lowerCofactorPredecessor B 4 36
  | 38 => lowerCofactorPredecessor B 3 38
  | 40 => lowerCofactorPredecessor B 5 40
  | 42 => lowerCofactorPredecessor B 3 42
  | _ => lowerCofactorSchedule M

private theorem lowerCofactorEarlySchedule_valid {B M δ : ℕ} (hB : B = 151 ∨ B = 152) (hmin : 2 ≤ M) (hmax : M ≤ 42)
    (he : Even M) (hδ : δ ≤ 1) (h34 : M ≠ 34) : (lowerCofactorEarlySchedule B M).Valid B M δ := by
  have hm := Nat.even_iff.mp he
  rcases hB with rfl | rfl <;> rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;>
    interval_cases M <;> first | contradiction | decide

private def lowerCofactorParitySourceSeed (B : ℕ) : ℕ :=
  if B = 150 then 575708225 else 2 ^ (152 - B) * 431781169

private def lowerCofactorParitySourceOddCount (B : ℕ) : ℕ := if B = 150 then 79 else 80

private def lowerCofactorParityFinish (B δ : ℕ) : TriplingLowerAffineForm := ⟨1, 2 ^ (B - 68) * 3 ^ (43 - δ)⟩

private def lowerCofactorParityPath (B : ℕ) : List LowerCofactorTemplate :=
  ⟨2019411208, 126, 99, 0, B - 126⟩ :: ⟨64705051, 85, 70, 3, 44⟩ :: lowerCofactorSharedPath.drop 2

private theorem lowerCofactorParity_valid {B δ : ℕ} (hB : 150 ≤ B ∧ B ≤ 152) (hδ : δ ≤ 1) :
    triplingLowerAffineCheck (2 ^ (B + (34 - (3 + δ)))) (lowerCofactorParityFinish B δ) 46 1
      (triplingLowerPhaseThirtyFourSuffix B δ) ((lowerCofactorParityPath B).map (fun a => a.step B δ)) = true ∧
    triplingPositiveMixedProxy (lowerCofactorIndex 68 43 B) 1 < 2 ^ (B + (34 - (3 + δ))) ∧
    triplingPositiveMixedProxy (lowerCofactorIndex 68 43 (B + 1)) 1 < 2 ^ (B + 1 + (34 - (3 + δ))) := by
  have ⟨hmin, hmax⟩ := hB
  interval_cases B <;> rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide

private theorem lowerCofactorParityApply {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {B d D δ u t : ℕ} (hB : 150 ≤ B ∧ B ≤ 152) (hM : D + δ = 34) (hδ : δ ≤ 1) (hd : D = d + 2 ∨ D = d + 3)
    (hu : u = 3 ^ δ + 2 ^ B * t) (ht : Odd t)
    (hcontact : P (lowerCofactorParitySourceSeed B + 3 ^ (lowerCofactorParitySourceOddCount B + 34 - δ) * t) ↔
      P ((triplingLowerPhaseThirtyFourSuffix B δ).value t))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let r : ℕ := (3 ^ 34 - 1) / 8
  let v := r + 2 ^ (B - 3) * (3 ^ D * t)
  have href : (3 : ℕ) ^ 34 = 1 + 2 ^ 3 * r := by decide
  have hBpow : (2 : ℕ) ^ B = 2 ^ 3 * 2 ^ (B - 3) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega : 3 ≤ B)]
  have hshape : 3 ^ D * u = 1 + 2 ^ 3 * v := by
    rw [hu, mul_add, ← pow_add, hM, href, hBpow]
    dsimp only [v]
    ring
  have hU := triplingUpperHalving_upperLabel hp (by rw [hu]; positivity) (by decide : 2 ≤ 3) hd hshape
  have hclock : shortcutStep^[B - 3] r = lowerCofactorParitySourceSeed B := by
    have ⟨hmin, hmax⟩ := hB
    interval_cases B <;> decide
  have hslope : shortcutSlope (B - 3) r = 3 ^ lowerCofactorParitySourceOddCount B := by
    have ⟨hmin, hmax⟩ := hB
    interval_cases B <;> decide
  have hlanding : shortcutStep^[B - 3] v =
      lowerCofactorParitySourceSeed B + 3 ^ (lowerCofactorParitySourceOddCount B + 34 - δ) * t := by
    dsimp only [v]
    rw [shortcutIterate_add_pow, hclock, hslope, ← mul_assoc, ← pow_add,
      show lowerCofactorParitySourceOddCount B + D = lowerCofactorParitySourceOddCount B + 34 - δ by omega]
  have hfund : 34 ≤ d + 3 + δ := by omega
  obtain ⟨hpath, hp0, hp1⟩ := lowerCofactorParity_valid hB hδ
  have hright := triplingLowerAffinePath_labels hp hW hpath ht.pos
    (triplingLowerCofactor_precisionBudget hfund hu) hbelow
  have hfinish : (lowerCofactorParityFinish B δ).value t = 1 + 2 ^ (B - 68) * (3 ^ (43 - δ) * t) := by
    dsimp only [lowerCofactorParityFinish, TriplingLowerAffineForm.value]
    rw [mul_assoc]
  rw [hfinish] at hright
  exact lowerCofactorFinish hp hW (by omega) (by omega : 68 ≤ B) (le_rfl : B ≤ B)
    hδ hfund hu ht (by omega) hp0 hp1 ((hU.trans (lowerCofactorLabel hp hlanding)).trans (hcontact.trans hright)) hbelow

private theorem lowerCofactorParityApply152 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D δ u t : ℕ} (hM : D + δ = 34) (hδ : δ ≤ 1) (hd : D = d + 2 ∨ D = d + 3)
    (hu : u = 3 ^ δ + 2 ^ 152 * t) (ht : Odd t)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  refine lowerCofactorParityApply hp hW (B := 152) (by decide) hM hδ hd hu ht ?_ hbelow
  let X := 431781169 + 3 ^ (114 - δ) * t
  let Y := 143927056 + 3 ^ (113 - δ) * t
  change P X ↔ P Y
  have hXY : X = 3 * Y + 1 := by
    dsimp only [X, Y]
    rw [show 114 - δ = (113 - δ) + 1 by omega, pow_succ]
    ring
  have hY : Y % 2 = 1 := by
    have h : Odd ((3 : ℕ) ^ (113 - δ) * t) := ((by decide : Odd (3 : ℕ)).pow).mul ht
    change (143927056 + 3 ^ (113 - δ) * t) % 2 = 1
    rw [Nat.add_mod, Nat.odd_iff.mp h]
  have hXe : Even X := by rw [Nat.even_iff]; omega
  have hYe : ¬ Even Y := by rw [Nat.even_iff]; omega
  have hmerge : shortcutStep X = shortcutStep Y := by
    rw [show shortcutStep X = X / 2 by simp [shortcutStep, hXe],
      show shortcutStep Y = (3 * Y + 1) / 2 by simp [shortcutStep, hYe], hXY]
  rw [hp X, hp Y, hmerge]

/-- The preceding checkpoints and the odd/even merger together pay the entire width-152 slice. -/
def TriplingLowerPositiveCofactor152Covered (b : ℕ) : Prop :=
  ∃ d D δ u s t : ℕ, d ≤ 39 ∧ δ ≤ 1 ∧ (D = d + 2 ∨ D = d + 3) ∧ Even (D + δ) ∧
    b = 2 ^ d * u ∧ u = 3 ^ δ + 2 ^ s * t ∧ Odd t ∧ 152 ≤ s

theorem triplingAgreement_of_lowerPositiveCofactor152Covered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingLowerPositiveCofactor152Covered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, s, t, h39, hδ, hd, he, rfl, hu, ht, hs⟩ := hc
  by_cases h153 : 153 ≤ s
  · exact triplingAgreement_of_lowerPositiveCofactorCovered hp hW ⟨d, D, δ, u, s, t, h39, hδ, hd, he, rfl, hu, ht, h153⟩ hbelow
  have hmax : D + δ ≤ 42 := by have hh := Nat.even_iff.mp he; omega
  by_cases h34 : D + δ = 34
  · obtain rfl : s = 152 := by omega
    exact lowerCofactorParityApply152 hp hW h34 hδ hd hu ht hbelow
  · exact lowerCofactorApply hp hW _ (lowerCofactorEarlySchedule_valid (Or.inr rfl) (by omega) hmax he hδ h34)
      (by decide) hδ hd hs hu ht hbelow

/-- The actual common odd run at width 151 ends in the freely merging phase. -/
def TriplingLowerCofactor151Phase34Free (δ t : ℕ) : Prop :=
  ∃ h z : ℕ, 287854112 + 3 ^ (113 - δ) * t + 1 = 2 ^ h * z ∧ Odd z ∧ (3 ^ h * z) % 4 = 3

private theorem lowerCofactorParityApply151 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D δ u t : ℕ} (hM : D + δ = 34) (hδ : δ ≤ 1) (hd : D = d + 2 ∨ D = d + 3)
    (hu : u = 3 ^ δ + 2 ^ 151 * t) (ht : Odd t) (hfree : TriplingLowerCofactor151Phase34Free δ t)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  refine lowerCofactorParityApply hp hW (B := 151) (by decide) hM hδ hd hu ht ?_ hbelow
  let X := 863562338 + 3 ^ (114 - δ) * t
  let Y := 287854112 + 3 ^ (113 - δ) * t
  change P X ↔ P Y
  obtain ⟨h, z, hY, hz, hphase⟩ := hfree
  change Y + 1 = 2 ^ h * z at hY
  have hXY : X = 3 * Y + 2 := by
    dsimp only [X, Y]
    rw [show 114 - δ = (113 - δ) + 1 by omega, pow_succ]
    ring
  have hX : X = 2 ^ h * (3 * z) - 1 := by
    calc
      X = 3 * (Y + 1) - 1 := by omega
      _ = 2 ^ h * (3 * z) - 1 := by rw [hY, show 3 * (2 ^ h * z) = 2 ^ h * (3 * z) by ring]
  have hYend : shortcutStep^[h] Y = 3 ^ h * z - 1 := by
    rw [show Y = 2 ^ h * z - 1 by omega]
    exact adaptive_odd_shift h z hz.pos
  have hXend : shortcutStep^[h] X = 3 * (3 ^ h * z) - 1 := by
    rw [hX, show 3 * (3 ^ h * z) = 3 ^ h * (3 * z) by ring]
    exact adaptive_odd_shift h (3 * z) (by have := hz.pos; positivity)
  exact (lowerCofactorLabel hp hXend).trans
    ((adaptive_free_phase hp hphase).symm.trans (lowerCofactorLabel hp hYend).symm)

/-- Width 151 is covered outside phase 34 and on its freely merging odd-run branch. -/
def TriplingLowerPositiveCofactor151Covered (b : ℕ) : Prop :=
  ∃ d D δ u t : ℕ, d ≤ 39 ∧ δ ≤ 1 ∧ (D = d + 2 ∨ D = d + 3) ∧ Even (D + δ) ∧
    b = 2 ^ d * u ∧ u = 3 ^ δ + 2 ^ 151 * t ∧ Odd t ∧ (D + δ ≠ 34 ∨ TriplingLowerCofactor151Phase34Free δ t)

theorem triplingAgreement_of_lowerPositiveCofactor151Covered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingLowerPositiveCofactor151Covered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, t, h39, hδ, hd, he, rfl, hu, ht, hroute⟩ := hc
  by_cases h34 : D + δ = 34
  · exact lowerCofactorParityApply151 hp hW h34 hδ hd hu ht (hroute.resolve_left (not_not_intro h34)) hbelow
  have hmax : D + δ ≤ 42 := by have hh := Nat.even_iff.mp he; omega
  exact lowerCofactorApply hp hW _ (lowerCofactorEarlySchedule_valid (Or.inl rfl) (by omega) hmax he hδ h34)
    (by decide) hδ hd le_rfl hu ht hbelow

/-- Every positive lower phase is covered from width 151, using the two
matched rational helpers for the remaining phase-34 checkpoint. -/
def TriplingLowerPositiveCofactorFrom151Covered (b : ℕ) : Prop :=
  ∃ d D δ u s t : ℕ, d ≤ 39 ∧ δ ≤ 1 ∧ (D = d + 2 ∨ D = d + 3) ∧ Even (D + δ) ∧
    b = 2 ^ d * u ∧ u = 3 ^ δ + 2 ^ s * t ∧ Odd t ∧ 151 ≤ s

theorem triplingAgreement_of_lowerPositiveCofactorFrom151Covered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingLowerPositiveCofactorFrom151Covered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, s, t, hd39, hδ, hd, he, rfl, hu, ht, hs⟩ := hc
  by_cases h152 : 152 ≤ s
  · exact triplingAgreement_of_lowerPositiveCofactor152Covered hp hW
      ⟨d, D, δ, u, s, t, hd39, hδ, hd, he, rfl, hu, ht, h152⟩ hbelow
  obtain rfl : s = 151 := by omega
  by_cases hM : D + δ = 34
  · refine lowerCofactorParityApply hp hW (B := 151) (by decide) hM hδ hd hu ht ?_ hbelow
    have hbudget := triplingLowerCofactor_precisionBudget (M := 34) (d := d) (by omega) hu
    rw [show 151 + (34 - (3 + δ)) = 182 - δ by omega] at hbudget
    exact triplingLowerPhaseThirtyFour_checkpoint hp hW hδ ht.pos hbudget hbelow
  · exact triplingAgreement_of_lowerPositiveCofactor151Covered hp hW
      ⟨d, D, δ, u, t, hd39, hδ, hd, he, rfl, hu, ht, Or.inl hM⟩ hbelow

/-- A synchronized common future cancels from an affine merger once the earlier reference states agree. -/
theorem triplingLowerAffineEarlierJoin {a b A C l r k : ℕ}
    (hhead : shortcutStep^[l] a = shortcutStep^[r] b)
    (hlater : (⟨a, 2 ^ (l + k) * A⟩ : TriplingLowerAffineForm).Joins
      ⟨b, 2 ^ (r + k) * C⟩ (l + k) (r + k)) :
    (⟨a, 2 ^ l * A⟩ : TriplingLowerAffineForm).Joins ⟨b, 2 ^ r * C⟩ l r := by
  refine ⟨dvd_mul_right _ _, dvd_mul_right _ _, hhead, ?_⟩
  have h := hlater.2.2.2
  change shortcutSlope (l + k) a * (2 ^ (l + k) * A / 2 ^ (l + k)) =
    shortcutSlope (r + k) b * (2 ^ (r + k) * C / 2 ^ (r + k)) at h
  rw [Nat.mul_div_cancel_left A (by positivity), Nat.mul_div_cancel_left C (by positivity),
    shortcutSlope_eq_three_pow, shortcutSlope_eq_three_pow, shortcutOddCount_add, shortcutOddCount_add,
    hhead, pow_add, pow_add] at h
  change shortcutSlope l a * (2 ^ l * A / 2 ^ l) = shortcutSlope r b * (2 ^ r * C / 2 ^ r)
  rw [Nat.mul_div_cancel_left A (by positivity), Nat.mul_div_cancel_left C (by positivity),
    shortcutSlope_eq_three_pow, shortcutSlope_eq_three_pow]
  let F := (3 : ℕ) ^ shortcutOddCount k (shortcutStep^[r] b)
  refine Nat.eq_of_mul_eq_mul_right (by dsimp [F]; positivity : 0 < F) ?_
  calc
    (3 ^ shortcutOddCount l a * A) * F = (3 ^ shortcutOddCount l a * F) * A := by ac_rfl
    _ = (3 ^ shortcutOddCount r b * F) * C := h
    _ = (3 ^ shortcutOddCount r b * C) * F := by ac_rfl

private theorem lowerCofactorEarlierSchedule_valid {B M δ : ℕ}
    (hB : B = 149 ∨ (B = 148 ∧ M ≠ 26 ∧ M ≠ 30 ∧ M ≠ 32)) (hmin : 2 ≤ M) (hmax : M ≤ 42)
    (he : Even M) (hδ : δ ≤ 1) (h34 : M ≠ 34) : (lowerCofactorEarlySchedule B M).Valid B M δ := by
  have hm := Nat.even_iff.mp he
  rcases hB with rfl | ⟨rfl, h26, h30, h32⟩ <;>
    rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;>
    interval_cases M <;> first | contradiction | decide

/-- Earlier affine checkpoints give width 149 outside phase 34 and width 148 with three further exclusions. -/
def TriplingLowerPositiveEarlierCofactorCovered (b : ℕ) : Prop :=
  ∃ d D δ u s t : ℕ, d ≤ 39 ∧ δ ≤ 1 ∧ (D = d + 2 ∨ D = d + 3) ∧ Even (D + δ) ∧
    b = 2 ^ d * u ∧ u = 3 ^ δ + 2 ^ s * t ∧ Odd t ∧ D + δ ≠ 34 ∧
    (149 ≤ s ∨ (148 ≤ s ∧ D + δ ≠ 26 ∧ D + δ ≠ 30 ∧ D + δ ≠ 32))

theorem triplingAgreement_of_lowerPositiveEarlierCofactorCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingLowerPositiveEarlierCofactorCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, s, t, h39, hδ, hd, he, rfl, hu, ht, h34, hcut⟩ := hc
  have hmax : D + δ ≤ 42 := by have hh := Nat.even_iff.mp he; omega
  rcases hcut with h149 | ⟨h148, h26, h30, h32⟩
  · exact lowerCofactorApply hp hW _ (lowerCofactorEarlierSchedule_valid (Or.inl rfl) (by omega) hmax he hδ h34)
      (by decide) hδ hd h149 hu ht hbelow
  · exact lowerCofactorApply hp hW _
      (lowerCofactorEarlierSchedule_valid (Or.inr ⟨rfl, h26, h30, h32⟩) (by omega) hmax he hδ h34)
      (by decide) hδ hd h148 hu ht hbelow

/-- Every positive lower phase is covered from width 150. -/
def TriplingLowerPositiveCofactorFrom150Covered (b : ℕ) : Prop :=
  ∃ d D δ u s t : ℕ, d ≤ 39 ∧ δ ≤ 1 ∧ (D = d + 2 ∨ D = d + 3) ∧ Even (D + δ) ∧
    b = 2 ^ d * u ∧ u = 3 ^ δ + 2 ^ s * t ∧ Odd t ∧ 150 ≤ s

theorem triplingAgreement_of_lowerPositiveCofactorFrom150Covered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingLowerPositiveCofactorFrom150Covered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, s, t, hd39, hδ, hd, he, rfl, hu, ht, hs⟩ := hc
  by_cases h151 : 151 ≤ s
  · exact triplingAgreement_of_lowerPositiveCofactorFrom151Covered hp hW
      ⟨d, D, δ, u, s, t, hd39, hδ, hd, he, rfl, hu, ht, h151⟩ hbelow
  obtain rfl : s = 150 := by omega
  by_cases hM : D + δ = 34
  · refine lowerCofactorParityApply hp hW (B := 150) (by decide) hM hδ hd hu ht ?_ hbelow
    have hbudget := triplingLowerCofactor_precisionBudget (M := 34) (d := d) (by omega) hu
    rw [show 150 + (34 - (3 + δ)) = 181 - δ by omega] at hbudget
    exact triplingLowerPhaseThirtyFour_checkpoint150 hp hW hδ ht.pos hbudget hbelow
  · exact triplingAgreement_of_lowerPositiveEarlierCofactorCovered hp hW
      ⟨d, D, δ, u, 150, t, hd39, hδ, hd, he, rfl, hu, ht, hM, Or.inl (by decide)⟩ hbelow

#print axioms triplingLowerCofactor_precisionBudget
#print axioms triplingAgreement_of_lowerPositiveCofactorCovered
#print axioms triplingAgreement_of_lowerPositiveCofactor152Covered
#print axioms triplingAgreement_of_lowerPositiveCofactor151Covered
#print axioms triplingAgreement_of_lowerPositiveCofactorFrom151Covered
#print axioms triplingLowerAffineEarlierJoin
#print axioms triplingAgreement_of_lowerPositiveEarlierCofactorCovered
#print axioms triplingAgreement_of_lowerPositiveCofactorFrom150Covered

end CollatzConjecture
