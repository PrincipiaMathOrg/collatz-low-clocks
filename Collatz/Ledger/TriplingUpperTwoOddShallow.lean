import Collatz.Ledger.TriplingUpperPrefixRun
import Collatz.Ledger.TriplingSecondaryUpperProfiles

namespace CollatzConjecture

open Function

/-- Clearing the two successive odd shortcuts after the first upper run gives this offset. -/
def triplingTwoOddShallowOffset (g : ℕ) : ℕ := 5 * 2 ^ g - 9

private def twoOddReferenceClock : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _, t, extra => (t, extra)
  | fuel + 1, n, k, t, extra =>
    if k = 0 ∧ n = 1 then (t, extra)
    else if n % 2 = 0 then twoOddReferenceClock fuel (n / 2) k (t + 1) extra
    else
      match k with
      | 0 => twoOddReferenceClock fuel ((3 * n + 1) / 2) 0 (t + 1) (extra + 1)
      | k + 1 => twoOddReferenceClock fuel ((n + (3 : ℤ) ^ k) / 2) k (t + 1) extra

private def twoOddReferenceSeed (C A : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let s := twoOddReferenceSeed C A n
    if ((C * s + A) / 2 ^ n) % 2 = 0 then s else s + 2 ^ n

private structure TwoOddReferenceData where
  clock : ℕ
  excess : ℕ
  seed : ℕ
  offset : ℕ

private def twoOddReferenceData (D g : ℕ) : TwoOddReferenceData :=
  let M := D + 2
  let A := triplingTwoOddShallowOffset g
  let r := twoOddReferenceClock 103 (-(A : ℤ)) M 0 0
  let seed := twoOddReferenceSeed (3 ^ M) A r.1
  ⟨r.1, r.2, seed, (3 ^ M * seed + A) / 2 ^ r.1⟩

private def twoOddReferenceValid (D g : ℕ) : Prop :=
  let p := twoOddReferenceData D g
  p.clock ≤ 103 ∧ 2 * p.excess ≤ p.clock ∧ p.seed < 2 ^ p.clock ∧
    3 ^ (D + 2) * p.seed + triplingTwoOddShallowOffset g = 2 ^ p.clock * p.offset ∧
    shortcutStep^[p.clock] p.seed = 1 + 3 ^ p.excess * p.offset ∧
    shortcutSlope p.clock p.seed = 3 ^ (D + 2 + p.excess)

private instance (D g : ℕ) : Decidable (twoOddReferenceValid D g) := by
  unfold twoOddReferenceValid
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem twoOddReferenceBefore : ∀ D : Fin 43, 2 ≤ D.val → twoOddReferenceValid D.val 2 := by
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem twoOddReferenceAfter : ∀ D : Fin 43, 2 ≤ D.val →
    twoOddReferenceValid D.val (triplingSecondaryUpperFirstDepth D.val + 1) := by
  decide

private theorem twoOddShallow_gBounds {D g : ℕ} (hmin : 2 ≤ D) (hmax : D ≤ 42)
    (hg : g = 2 ∨ g = triplingSecondaryUpperFirstDepth D + 1) : 2 ≤ g ∧ g ≤ 8 := by
  obtain ⟨profile⟩ := triplingSecondaryLower_profile hmin hmax
  have hlo := profile.a_min
  have hhi := profile.a_max
  omega

private theorem twoOddShallow_offsetCast {g : ℕ} (hg : 2 ≤ g) :
    (triplingTwoOddShallowOffset g : ℤ) = (2 : ℤ) ^ g * (5 : ℕ) - 3 ^ 2 := by
  have hp : 4 ≤ (2 : ℕ) ^ g := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hg
  unfold triplingTwoOddShallowOffset
  rw [Int.ofNat_sub (by omega)]
  push_cast
  ring

/-- Both prescribed short first runs have a certified lower reference at every shallow phase. -/
theorem triplingTwoOddShallow_profile {D g : ℕ} (hmin : 2 ≤ D) (hmax : D ≤ 42)
    (hg : g = 2 ∨ g = triplingSecondaryUpperFirstDepth D + 1) :
    ∃ p : TriplingShiftedPositiveLanding (D + 2) ((2 : ℤ) ^ g * (5 : ℕ) - 3 ^ 2),
      p.clock ≤ 103 ∧ 2 * p.excess ≤ p.clock := by
  let j : Fin 43 := ⟨D, by omega⟩
  have hvalid : twoOddReferenceValid D g := by
    rcases hg with rfl | rfl
    · exact twoOddReferenceBefore j hmin
    · exact twoOddReferenceAfter j hmin
  let p := twoOddReferenceData D g
  rcases hvalid with ⟨ht, hE, hseed, hres, hdest, hslope⟩
  have hcast := twoOddShallow_offsetCast (twoOddShallow_gBounds hmin hmax hg).1
  refine ⟨⟨p.clock, p.excess, p.seed, p.offset, hseed, ?_, ?_, hslope⟩, ht, hE⟩
  · rw [← hcast]
    exact_mod_cast hres
  · exact_mod_cast hdest

private theorem twoOddShallow_twiceOdd {n : ℕ} (hn : Odd n) : 2 * shortcutStep n = 3 * n + 1 := by
  have := Nat.odd_iff.mp hn
  rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hn)]
  omega

/-- The cleared two-odd equation determines both odd steps and the full upper landing. -/
theorem triplingTwoOddShallow_prefix {D u g G X : ℕ} (hu : 0 < u) (hg : 2 ≤ g) (hG : g + 2 ≤ G)
    (hZ : 3 ^ (D + 2) * u + triplingTwoOddShallowOffset g = 2 ^ G * X) :
    ∃ v : ℕ, 3 ^ D * u = 1 + 2 ^ g * v ∧ Odd v ∧ v % 4 = 3 ∧
      shortcutStep^[2] v = 2 ^ (G - (g + 2)) * X ∧
      2 ^ 2 * (2 ^ (G - (g + 2)) * X) = 3 ^ 2 * v + 5 := by
  let H := G - (g + 2)
  let Y := (2 : ℕ) ^ H * X
  let n := 3 ^ D * u - 1
  have hn : 3 ^ D * u = 1 + n := by
    have h := Nat.mul_pos (by positivity : 0 < (3 : ℕ) ^ D) hu
    dsimp [n]
    omega
  have hA : triplingTwoOddShallowOffset g + 9 = 2 ^ g * 5 := by
    have hp : 4 ≤ (2 : ℕ) ^ g := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hg
    unfold triplingTwoOddShallowOffset
    omega
  have hfac : (2 : ℕ) ^ G * X = 2 ^ g * (4 * Y) := calc
    _ = (2 : ℕ) ^ (g + 2 + H) * X := by dsimp [H]; rw [Nat.add_sub_of_le hG]
    _ = _ := by rw [pow_add (2 : ℕ) (g + 2) H, pow_add (2 : ℕ) g 2]; dsimp [Y]; ring
  have heq : 9 * n + 2 ^ g * 5 = 2 ^ g * (4 * Y) := by
    rw [← hA, ← hfac, ← hZ, pow_add, show (3 : ℕ) ^ 2 = 9 by decide, mul_assoc,
      show (3 : ℕ) ^ D * (9 * u) = 9 * (3 ^ D * u) by ring, hn]
    omega
  have hd : (2 : ℕ) ^ g ∣ 9 * n := by
    have ht : (2 : ℕ) ^ g ∣ 9 * n + 2 ^ g * 5 := by rw [heq]; exact dvd_mul_right _ _
    simpa using Nat.dvd_sub ht (dvd_mul_right ((2 : ℕ) ^ g) 5)
  have hc : Nat.Coprime (2 ^ g) 9 := (by decide : Nat.Coprime 2 9).pow_left _
  obtain ⟨v, hv⟩ := hc.dvd_of_dvd_mul_left hd
  have hz : (2 : ℕ) ^ g * (9 * v + 5) = 2 ^ g * (4 * Y) := calc
    _ = 9 * n + 2 ^ g * 5 := by rw [hv]; ring
    _ = _ := heq
  have hmove := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2 : ℕ) ^ g) hz
  have hv4 : v % 4 = 3 := by have := Nat.mod_add_div v 4; omega
  have hvOdd : Odd v := Nat.odd_iff.mpr (by omega)
  have h1 := twoOddShallow_twiceOdd hvOdd
  have hnext : Odd (shortcutStep v) := Nat.odd_iff.mpr (by omega)
  have h2 := twoOddShallow_twiceOdd hnext
  have hrun : shortcutStep^[2] v = Y := by
    change shortcutStep (shortcutStep v) = Y
    omega
  exact ⟨v, by rw [← hv]; exact hn, hvOdd, hv4, hrun, hmove.symm⟩

/-- The two-odd return works at each shallow depth with its own cap exponent. -/
theorem triplingAgreement_of_twoOddShallowPrefixWithBudget {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u g G X B : ℕ} (hd : d ≤ 39) (hu : 0 < u) (hphase : D = d + 2 ∨ D = d + 3)
    (hg : g = 2 ∨ g = triplingSecondaryUpperFirstDepth D + 1) (hx : Odd X)
    (hbudget : 6 * (B + 25) ≤ G)
    (hsize : 3 ^ (D + 2) + triplingTwoOddShallowOffset g < 2 ^ (d + B))
    (hZ : 3 ^ (D + 2) * u + triplingTwoOddShallowOffset g = 2 ^ G * X)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hD : 2 ≤ D := by omega
  have hD' : D ≤ 42 := by omega
  have hg' := twoOddShallow_gBounds hD hD' hg
  obtain ⟨profile, ht, hE⟩ := triplingTwoOddShallow_profile hD hD' hg
  obtain ⟨v, hv, _, _, hrun, ha⟩ := triplingTwoOddShallow_prefix hu hg'.1 (by omega) hZ
  have hlen : g + 2 + (G - (g + 2)) = G := by omega
  have hAu : triplingTwoOddShallowOffset g ≤ triplingTwoOddShallowOffset g * u := by
    have h := Nat.mul_le_mul_left (triplingTwoOddShallowOffset g) (show 1 ≤ u from hu)
    simpa only [Nat.mul_one] using h
  have hcap : 2 ^ (g + 2 + (G - (g + 2))) * X < 2 ^ B * (2 ^ d * u) := by
    rw [hlen, ← hZ]
    calc
      _ ≤ (3 ^ (D + 2) + triplingTwoOddShallowOffset g) * u := by
        rw [Nat.add_mul]
        exact Nat.add_le_add_left hAu _
      _ < 2 ^ (d + B) * u := Nat.mul_lt_mul_of_pos_right hsize hu
      _ = _ := by rw [pow_add]; ring
  exact triplingAgreement_of_upperPrefixHalvingReturnWithCap hp hW (F := 0) profile hphase rfl
    hg'.1 hv hx hrun ha rfl (by omega) (by omega) (by omega) hcap hbelow

private theorem twoOddShallow_uniformSize {d D g : ℕ} (hd : d ≤ 39)
    (hphase : D = d + 2 ∨ D = d + 3) (hg : g ≤ 8) :
    3 ^ (D + 2) + triplingTwoOddShallowOffset g < 2 ^ (d + 31) := by
  have hA : triplingTwoOddShallowOffset g ≤ 1271 := by
    unfold triplingTwoOddShallowOffset
    have hp : (2 : ℕ) ^ g ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hg
    omega
  have hpow : (3 : ℕ) ^ (D + 2) ≤ 3 ^ (d + 5) := Nat.pow_le_pow_right (by decide) (by omega)
  let q := 39 - d
  have hq : q + d = 39 := by dsimp [q]; omega
  have hqpow : (2 : ℕ) ^ q ≤ 3 ^ q := Nat.pow_le_pow_left (by decide) q
  have hqpow' : (2 : ℕ) ^ q ≤ 2 ^ 39 := Nat.pow_le_pow_right (by decide) (by dsimp [q]; omega)
  have hscaled : 2 ^ q * (3 ^ (D + 2) + triplingTwoOddShallowOffset g) < 2 ^ q * 2 ^ (d + 31) := calc
    _ ≤ 3 ^ q * 3 ^ (d + 5) + 2 ^ 39 * 1271 := by
      rw [Nat.mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul hqpow hpow) (Nat.mul_le_mul hqpow' hA)
    _ = 3 ^ 44 + 2 ^ 39 * 1271 := by rw [← pow_add, show q + (d + 5) = 44 by omega]
    _ < 2 ^ 70 := by decide
    _ = _ := by rw [← pow_add, show q + (d + 31) = 70 by omega]
  exact Nat.lt_of_mul_lt_mul_left hscaled

/-- Exact unbounded families on each side of the equal-depth joint split. -/
def TriplingTwoOddShallowPrefixCovered (b : ℕ) : Prop :=
  ∃ d D u g G X : ℕ, d ≤ 39 ∧ (D = d + 2 ∨ D = d + 3) ∧ b = 2 ^ d * u ∧
    (g = 2 ∨ g = triplingSecondaryUpperFirstDepth D + 1) ∧ 336 ≤ G ∧ Odd X ∧
    3 ^ (D + 2) * u + triplingTwoOddShallowOffset g = 2 ^ G * X

/-- The two-odd return discharges either prescribed long refinement in the shallow range. -/
theorem triplingAgreement_of_twoOddShallowPrefixCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hb : 0 < b) (h : TriplingTwoOddShallowPrefixCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, u, g, G, X, hd, hphase, rfl, hg, hG, hx, hZ⟩ := h
  have hu : 0 < u := by
    by_contra! hzero
    have hu : u = 0 := by omega
    simp [hu] at hb
  have hgmax := (twoOddShallow_gBounds (by omega) (by omega) hg).2
  exact triplingAgreement_of_twoOddShallowPrefixWithBudget hp hW (B := 31) hd hu hphase hg hx
    (by omega) (twoOddShallow_uniformSize hd hphase hgmax) hZ hbelow

#print axioms triplingTwoOddShallow_profile
#print axioms triplingAgreement_of_twoOddShallowPrefixWithBudget
#print axioms triplingAgreement_of_twoOddShallowPrefixCovered

end CollatzConjecture
