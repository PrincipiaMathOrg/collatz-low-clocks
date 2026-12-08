import Collatz.Ledger.TriplingTwoOddRationalBridge

namespace CollatzConjecture

open Function

private structure TwoOddRationalData where
  clock : ℕ
  excess : ℕ
  seed : ℕ
  offset : ℕ
  firstClock : ℕ
  minDepth : ℕ
  capExponent : ℕ

private def twoOddRationalData : ℕ → Option TwoOddRationalData
  | 9 => some ⟨23, 2, 628955, 13282, 57, 6, 12⟩
  | 18 => some ⟨45, 2, 31163632876969, 3088327645, 69, 15, 17⟩
  | 22 => some ⟨57, 2, 74109531729390041, 145236050236, 81, 19, 20⟩
  | 25 => some ⟨55, 7, 13419996588188955, 2840380492792, 69, 22, 21⟩
  | 29 => some ⟨64, 2, 864856807425359787, 28958988068960, 88, 26, 24⟩
  | 30 => some ⟨64, 2, 288285602475119929, 28958988068960, 88, 27, 24⟩
  | 33 => some ⟨83, 2, 6851913286435398046293307, 35445910229008765, 107, 30, 26⟩
  | 34 => some ⟨79, 6, 67607092851645861803113, 16787567575143463, 95, 32, 26⟩
  | _ => none

/-- The least total clock used by the protected phase window for each supported exponent. -/
def triplingTwoOddRationalMinClock (D : ℕ) : Option ℕ :=
  (twoOddRationalData D).map TwoOddRationalData.firstClock

/-- A sufficient exponent bounding the ratio of cleared upper size to original base. -/
def triplingTwoOddRationalCapExponent (D : ℕ) : Option ℕ :=
  (twoOddRationalData D).map TwoOddRationalData.capExponent

private def twoOddRationalCommonClock (p : TwoOddRationalData) : ℕ := min 29 (p.clock - 2 * p.excess)

private def twoOddRationalFirstIndex (p : TwoOddRationalData) : ℕ :=
  (p.firstClock - twoOddRationalCommonClock p) / 2

private def twoOddRationalValid (D : ℕ) (p : TwoOddRationalData) : Prop :=
  7 ≤ D ∧ p.seed < 2 ^ p.clock ∧ 3 ^ (D + 2) * p.seed + 71 = 2 ^ p.clock * p.offset ∧
  shortcutStep^[p.clock] p.seed = 1 + 3 ^ p.excess * p.offset ∧
  shortcutSlope p.clock p.seed = 3 ^ (D + 2 + p.excess) ∧
  p.minDepth ≤ D - 2 ∧ (3 ^ (D - 3) ≤ 2 ^ (D - 3 + 18) → p.minDepth ≤ D - 3) ∧
  p.clock ≤ p.firstClock ∧ 2 * p.excess ≤ p.clock ∧ 57 ≤ p.firstClock ∧
  13 ≤ (p.firstClock - p.clock) / 2 + p.excess - 1 ∧ 10 ≤ twoOddRationalFirstIndex p ∧
  3 ^ (D + 2) + 71 < 2 ^ (p.minDepth + p.capExponent) ∧
  2 ^ (p.capExponent + 25) * 3 ^ (twoOddRationalFirstIndex p - 10) ≤
    2 ^ (twoOddRationalCommonClock p + 2 * twoOddRationalFirstIndex p)

private instance (D : ℕ) (p : TwoOddRationalData) : Decidable (twoOddRationalValid D p) := by
  unfold twoOddRationalValid
  infer_instance

private def twoOddRationalValidData (D : ℕ) (p : Option TwoOddRationalData) : Prop :=
  match p with
  | none => True
  | some r => twoOddRationalValid D r

private instance (D : ℕ) (p : Option TwoOddRationalData) : Decidable (twoOddRationalValidData D p) := by
  cases p with
  | none => exact isTrue trivial
  | some r => exact inferInstanceAs (Decidable (twoOddRationalValid D r))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem twoOddRational_dataValid : ∀ D : Fin 35,
    twoOddRationalValidData D.val (twoOddRationalData D.val) := by decide

private theorem twoOddRational_dataDomain {D : ℕ} (h : (twoOddRationalData D).isSome) : D ≤ 34 := by
  unfold twoOddRationalData at h
  split at h <;> simp_all

private theorem twoOddRational_proxyPrice {B b G X n K₀ J : ℕ}
    (hX : 0 < X) (hK₀ : 10 ≤ K₀) (hG : n + 2 * K₀ ≤ G)
    (hJ : J ≤ (G - n) / 2 - 1)
    (hbase : 2 ^ (B + 25) * 3 ^ (K₀ - 10) ≤ 2 ^ (n + 2 * K₀))
    (hsize : 2 ^ G * X < 2 ^ B * b) : triplingPositiveMixedProxy J X < b := by
  let K := (G - n) / 2
  have hK : K₀ ≤ K := by dsimp [K]; omega
  have hKtime : n + 2 * K ≤ G := by dsimp [K]; omega
  have hcoeff : 2 ^ (B + 25) * 3 ^ (K - 10) ≤ 2 ^ (n + 2 * K) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hK
    rw [hk, show K₀ + k - 10 = K₀ - 10 + k by omega, pow_add 3 (K₀ - 10), ← mul_assoc,
      show n + 2 * (K₀ + k) = n + 2 * K₀ + 2 * k by omega, pow_add 2 (n + 2 * K₀), pow_mul 2 2]
    exact Nat.mul_le_mul hbase (Nat.pow_le_pow_left (by decide) k)
  let Y := 3 ^ (K - 10) * X
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hproxy : triplingPositiveMixedProxy J X ≤ 2 ^ 25 * Y := by
    have hp : 3 ^ (J - 9) ≤ (3 : ℕ) ^ (K - 10) := Nat.pow_le_pow_right (by decide) (by dsimp [K]; omega)
    calc
      _ ≤ 172 + 2 ^ 24 * Y := Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp)) _
      _ ≤ _ := by omega
  have h := calc
    2 ^ B * triplingPositiveMixedProxy J X ≤ 2 ^ B * (2 ^ 25 * Y) := Nat.mul_le_mul_left _ hproxy
    _ = (2 ^ (B + 25) * 3 ^ (K - 10)) * X := by dsimp [Y]; rw [pow_add]; ring
    _ ≤ 2 ^ (n + 2 * K) * X := Nat.mul_le_mul_right _ hcoeff
    _ ≤ 2 ^ G * X := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hKtime)
    _ < 2 ^ B * b := hsize
  exact Nat.lt_of_mul_lt_mul_left h

/-- All phase-entry clocks where the common rational shift and protected window fit. -/
def TriplingTwoOddG4RationalCovered (b : ℕ) : Prop :=
  ∃ d D u G X T : ℕ, (D = d + 2 ∨ D = d + 3) ∧ b = 2 ^ d * u ∧ Odd X ∧
    3 ^ (D + 2) * u + 71 = 2 ^ G * X ∧ triplingTwoOddRationalMinClock D = some T ∧ T ≤ G ∧
    3 ^ (D - 3) ≤ 2 ^ (d + 18)

/-- The protected rational shift closes the supported depth-four strips at and beyond phase entry. -/
theorem triplingAgreement_of_twoOddG4RationalCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hb : 0 < b) (h : TriplingTwoOddG4RationalCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, u, G, X, T, hphase, rfl, hX, hZ, hT, hG, hslope⟩ := h
  have hu : 0 < u := by
    by_contra! hz
    have he : u = 0 := by omega
    simp [he] at hb
  cases hpD : twoOddRationalData D with
  | none => simp [triplingTwoOddRationalMinClock, hpD] at hT
  | some p =>
    have hDmax : D ≤ 34 := twoOddRational_dataDomain (by simp [hpD])
    let D' : Fin 35 := ⟨D, by omega⟩
    have hvalid := twoOddRational_dataValid D'
    change twoOddRationalValidData D (twoOddRationalData D) at hvalid
    rw [hpD] at hvalid
    rcases hvalid with ⟨hD, hseed, hres, hdest, hslopeRef, hDepth₂, hDepth₃, ht, htE, hG57,
      hTarget, hK0, hsizeBase, hcoeff⟩
    have hmin : p.firstClock = T := by simpa [triplingTwoOddRationalMinClock, hpD] using hT
    have hGmin : p.firstClock ≤ G := hmin.trans_le hG
    have hdmin : p.minDepth ≤ d := by
      rcases hphase with he | he
      · simpa only [show D - 2 = d by omega] using hDepth₂
      · have hEq : D - 3 = d := by omega
        rw [← hEq] at hslope ⊢
        exact hDepth₃ hslope
    let replay : TriplingShiftedPositiveLanding (D + 2) 71 :=
      ⟨p.clock, p.excess, p.seed, p.offset, hseed, by exact_mod_cast hres,
        by exact_mod_cast hdest, hslopeRef⟩
    have hsize : 2 ^ G * X < 2 ^ p.capExponent * (2 ^ d * u) := by
      rw [← hZ]
      have h71 : 71 ≤ 71 * u := by
        have h := Nat.mul_le_mul_left 71 (show 1 ≤ u from hu)
        simpa only [Nat.mul_one] using h
      calc
        _ ≤ (3 ^ (D + 2) + 71) * u := by rw [Nat.add_mul]; exact Nat.add_le_add_left h71 _
        _ < 2 ^ (p.minDepth + p.capExponent) * u := Nat.mul_lt_mul_of_pos_right hsizeBase hu
        _ ≤ 2 ^ (d + p.capExponent) * u := Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hdmin _))
        _ = _ := by rw [pow_add]; ring
    let n := twoOddRationalCommonClock p
    let K₀ := twoOddRationalFirstIndex p
    have hn29 : n ≤ 29 := min_le_left _ _
    have hnClock : n ≤ p.clock - 2 * p.excess := min_le_right _ _
    have hK0Time : n + 2 * K₀ ≤ G := by
      change n + 2 * ((p.firstClock - n) / 2) ≤ G
      omega
    have hKbound : max ((G - 29) / 2 - 1) ((G - p.clock) / 2 + p.excess - 1) ≤ (G - n) / 2 - 1 := by
      rw [max_le_iff]
      exact ⟨by omega, by omega⟩
    have hbudget := twoOddRational_proxyPrice hX.pos hK0 hK0Time hKbound hcoeff hsize
    exact triplingAgreement_of_twoOddG4RationalBridge hp hW replay hD hu hphase hX hZ hslope
      (by omega) (ht.trans hGmin) (by omega) (by change 13 ≤ (G - p.clock) / 2 + p.excess - 1; omega)
      hbudget hbelow

/-- The earlier depth-nine strip is the first row of the general protected-window rule. -/
theorem triplingTwoOddRationalD9_subfamily {b : ℕ} (h : TriplingTwoOddRationalD9Covered b) :
    TriplingTwoOddG4RationalCovered b := by
  obtain ⟨d, u, G, X, hd, hb, hG, hX, hZ⟩ := h
  refine ⟨d, 9, u, G, X, 57, by omega, hb, hX, hZ, by decide, hG, ?_⟩
  rcases hd with rfl | rfl <;> decide

#print axioms triplingAgreement_of_twoOddG4RationalCovered
#print axioms triplingTwoOddRationalD9_subfamily

end CollatzConjecture
