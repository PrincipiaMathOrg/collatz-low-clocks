import Collatz.Ledger.TriplingClockTwoOddCycleAdjacentFree
import Collatz.Ledger.TriplingClockTwentySevenEarlyShallow
import Collatz.Ledger.TriplingPositiveTailLowGap

namespace CollatzConjecture

open Function

set_option maxHeartbeats 1700000
set_option maxRecDepth 12000

private theorem evenAdjacentReturn_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (he : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem evenAdjacentReturn_affine (n a d x r k : ℕ)
    (ha : shortcutStep^[n] a = x) (hs : shortcutSlope n a = r) :
    shortcutStep^[n] (a + 2 ^ n * (d * k)) = x + (r * d) * k := by
  rw [shortcutIterate_add_pow, ha, hs, ← mul_assoc]

/-- The gap-two base six modulo eight reaches an adjacent pair in three shortcuts. -/
theorem triplingGapTwo_evenAdjacent_coordinates (k : ℕ) :
    shortcutStep^[3] (6 + 8 * k) = 8 + 9 * k ∧
      shortcutStep^[3] (9 * (6 + 8 * k) + 2) = 7 + 9 * k := by
  constructor
  · rw [show 6 + 8 * k = 6 + 2 ^ 3 * (1 * k) by ring,
      evenAdjacentReturn_affine 3 6 1 8 9 k (by decide) (by decide)]
  · rw [show 9 * (6 + 8 * k) + 2 = 56 + 2 ^ 3 * (9 * k) by ring,
      evenAdjacentReturn_affine 3 56 9 7 1 k (by decide) (by decide)]

private theorem evenAdjacentReturn_power {y r w : ℕ} (hy : y + 2 = 2 ^ (r + 4) * w) :
    y + 2 = 16 * (2 ^ r * w) := by
  rw [hy, pow_add]
  ring

private theorem evenAdjacentReturn_entry {y r w : ℕ} (hy : y + 2 = 2 ^ (r + 4) * w) :
    let j := 2 * (2 ^ r * (9 * w) - 1)
    shortcutStep^[3] y = j + 1 ∧ shortcutStep^[3] (9 * y + 2) = j := by
  let k := y / 8
  have hpow := evenAdjacentReturn_power hy
  have hy' : y = 6 + 8 * k := by dsimp only [k]; omega
  have hj : 2 * (2 ^ r * (9 * w) - 1) = 7 + 9 * k := by
    rw [show 2 ^ r * (9 * w) = 9 * (2 ^ r * w) by ring]
    omega
  rw [hj, hy']
  obtain ⟨hl, hr⟩ := triplingGapTwo_evenAdjacent_coordinates k
  exact ⟨hl.trans (by omega), hr⟩

private theorem evenAdjacentReturn_ternary (r w : ℕ) :
    3 ^ (r + 2) * w = 9 * (3 ^ r * w) := by
  rw [pow_add]
  ring

/-- A favorable even-adjacent return gives a free merger at any odd-run length. -/
theorem triplingGapTwo_evenAdjacent_merge {y r w : ℕ} (hy : y + 2 = 2 ^ (r + 4) * w)
    (hw : Odd w) (hphase : (3 ^ r * w) % 4 = 3) :
    shortcutStep^[r + 6] y = (3 ^ (r + 3) * w - 1) / 4 ∧
      shortcutStep^[r + 6] (9 * y + 2) = (3 ^ (r + 3) * w - 1) / 4 := by
  obtain ⟨hl, hr⟩ := evenAdjacentReturn_entry hy
  have hOdd : Odd (9 * w) := (by decide : Odd (9 : ℕ)).mul hw
  have hphase' : (3 ^ r * (9 * w)) % 4 = 3 := by
    rw [show 3 ^ r * (9 * w) = 9 * (3 ^ r * w) by ring]
    omega
  obtain ⟨hmergeL, hmergeR⟩ := triplingAdjacentEvenOddRun_merge hOdd hphase'
  have hvalue : 3 ^ (r + 1) * (9 * w) = 3 ^ (r + 3) * w := by
    rw [show r + 3 = (r + 1) + 2 by omega, pow_add]
    ring
  constructor
  · rw [show r + 6 = (r + 3) + 3 by omega, iterate_add_apply, hl, hmergeR, hvalue]
  · rw [show r + 6 = (r + 3) + 3 by omega, iterate_add_apply, hr, hmergeL, hvalue]

/-- The other phase returns to the same gap-two comparison by ordinary shortcuts. -/
theorem triplingAgreement_iff_gapTwoEvenAdjacentReturn {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {y r w : ℕ}
    (hy : y + 2 = 2 ^ (r + 4) * w) (hw : Odd w) (hphase : (3 ^ r * w) % 4 = 1) :
    let v := (3 ^ (r + 2) * w - 1) / 4
    (P y ↔ P (9 * y + 2)) ↔ (P v ↔ P (9 * v + 2)) := by
  obtain ⟨hl, hr⟩ := evenAdjacentReturn_entry hy
  have hOdd : Odd (9 * w) := (by decide : Odd (9 : ℕ)).mul hw
  have hscale : 3 ^ r * (9 * w) = 9 * (3 ^ r * w) := by ring
  have hphase' : (3 ^ r * (9 * w)) % 4 = 1 := by rw [hscale]; omega
  have hpair := triplingAgreement_iff_adjacentEvenOddRunGap hp hOdd hphase'
  dsimp only at hpair
  rw [hscale, ← evenAdjacentReturn_ternary r w] at hpair
  exact (iff_congr (evenAdjacentReturn_label hp hl) (evenAdjacentReturn_label hp hr)).trans
    (iff_comm.trans hpair)

/-- The opposite return strictly decreases the gap base precisely for runs of length at most four. -/
theorem triplingGapTwo_evenAdjacentReturn_lt_iff {y r w : ℕ}
    (hy : y + 2 = 2 ^ (r + 4) * w) (hw : 0 < w) (hphase : (3 ^ r * w) % 4 = 1) :
    (3 ^ (r + 2) * w - 1) / 4 < y ↔ r ≤ 4 := by
  let v := (3 ^ (r + 2) * w - 1) / 4
  change v < y ↔ r ≤ 4
  have hpow := evenAdjacentReturn_power hy
  have hvalue : 4 * v + 1 = 9 * (3 ^ r * w) := by
    dsimp only [v]
    rw [evenAdjacentReturn_ternary]
    omega
  constructor
  · intro hsmall
    by_contra! hlong
    have hcoeff : 64 * 2 ^ r < 9 * 3 ^ r := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ r by omega)
      rw [pow_add (2 : ℕ) 5 j, pow_add (3 : ℕ) 5 j]
      calc
        _ = 2048 * 2 ^ j := by ring
        _ < 2187 * 2 ^ j := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
        _ ≤ 2187 * 3 ^ j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) j)
        _ = _ := by ring
    have hlarge := Nat.mul_lt_mul_of_pos_right hcoeff hw
    rw [mul_assoc, mul_assoc] at hlarge
    omega
  · intro hshort
    have hcoeff : 9 * 3 ^ r + 7 < 64 * 2 ^ r := by
      interval_cases r <;> decide
    have hsmall := Nat.mul_lt_mul_of_pos_right hcoeff hw
    rw [add_mul, mul_assoc, mul_assoc] at hsmall
    have hseven := Nat.mul_le_mul_left 7 (show 1 ≤ w by omega)
    simp only [mul_one] at hseven
    omega

/-- A finite sequence of free adjacent returns can finish at a merger or a supplied terminal. -/
inductive TriplingGapTwoEvenAdjacentChain (terminal : ℕ → Prop) : ℕ → Prop where
  | base {y} : terminal y → TriplingGapTwoEvenAdjacentChain terminal y
  | merge {y r w} : y + 2 = 2 ^ (r + 4) * w → Odd w → (3 ^ r * w) % 4 = 3 →
      TriplingGapTwoEvenAdjacentChain terminal y
  | next {y r w} : y + 2 = 2 ^ (r + 4) * w → Odd w → (3 ^ r * w) % 4 = 1 →
      TriplingGapTwoEvenAdjacentChain terminal ((3 ^ (r + 2) * w - 1) / 4) →
      TriplingGapTwoEvenAdjacentChain terminal y

theorem triplingAgreement_of_gapTwoEvenAdjacentChain {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {terminal : ℕ → Prop}
    (hterminal : ∀ y, terminal y → (P y ↔ P (9 * y + 2))) {y : ℕ}
    (hchain : TriplingGapTwoEvenAdjacentChain terminal y) : P y ↔ P (9 * y + 2) := by
  induction hchain with
  | base ht => exact hterminal _ ht
  | merge hy hw hphase =>
    obtain ⟨hl, hr⟩ := triplingGapTwo_evenAdjacent_merge hy hw hphase
    exact (evenAdjacentReturn_label hp hl).trans (evenAdjacentReturn_label hp hr).symm
  | next hy hw hphase _ ih => exact (triplingAgreement_iff_gapTwoEvenAdjacentReturn hp hy hw hphase).mpr ih

/-- A quarter terminal can be paid under the unchanged original parent rank. -/
theorem triplingAgreement_of_gapTwoEvenQuarterPrice {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b y : ℕ} (h9 : y % 9 = 2) (h8 : y % 8 = 2)
    (hprice : W ((3 * y + 2) / 8) < W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P y ↔ P (9 * y + 2) := by
  let c := (3 * y + 2) / 8
  have hc : 3 * y + 2 = 8 * c := by dsimp only [c]; omega
  have hmod : Nat.ModEq 9 (8 * c) (8 * 1) := by
    change (8 * c) % 9 = (8 * 1) % 9
    omega
  have hc9 : c % 9 = 1 := Nat.ModEq.cancel_left_of_coprime (by decide) hmod
  exact (triplingGapTwo_iff_evenQuarter hp h8 hc).mpr (hbelow c (by omega) hc9 hprice)

private theorem clockTwoAdjacentOpposite_check :
    triplingFundedAffineCheck ⟨7066, 7776⟩ ⟨63557, 69984⟩ (1, 0) ⟨7066, 7776⟩
      [⟨⟨4708, 5184⟩, false, false, 4, 5⟩] = true := by decide

private theorem clockTwoAdjacentOpposite_paidLabels {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {a : ℕ} (haMod : a % 243 = 221) (hbelow : TriplingAgreementBelowWith W P (32 * a - 6)) :
    (P (32 * a - 6) ↔ P (288 * a - 91)) ∧
      (P (9 * (32 * a - 6) - 1) ↔ P (486 * a - 91)) := by
  let k := a / 243
  have ha : a = 221 + 243 * k := by dsimp only [k]; omega
  have hb : (⟨7066, 7776⟩ : EarlySignedAffine).value k = 32 * a - 6 := by
    change 7066 + 7776 * k = 32 * a - 6
    omega
  have hL := triplingAgreement_of_fundedAffineCheck hp hW clockTwoAdjacentOpposite_check hb.le hbelow
  change P ((⟨7066, 7776⟩ : EarlySignedAffine).value k) ↔ P (63557 + 69984 * k) at hL
  rw [hb, show 63557 + 69984 * k = 288 * a - 91 by omega] at hL
  have hR : shortcutStep^[4] (9 * (32 * a - 6) - 1) = 486 * a - 91 := by
    rw [ha, show 9 * (32 * (221 + 243 * k) - 6) - 1 = 63593 + 2 ^ 4 * (4374 * k) by norm_num; omega,
      evenAdjacentReturn_affine 4 63593 4374 107315 27 k (by decide) (by decide)]
    omega
  exact ⟨hL, evenAdjacentReturn_label hp hR⟩

private theorem clockTwoAdjacentOpposite_landings {u z : ℕ} (hmod : u % 16 = 11)
    (hshape : 16 * z + 41 = 3 ^ 7 * u) :
    shortcutStep^[13] (2 ^ 9 * (9 * u) - 91) = z ∧
      shortcutStep^[9] (2 ^ 5 * (243 * u) - 91) = z + 1 := by
  let k := u / 16
  have hu : u = 11 + 16 * k := by dsimp only [k]; omega
  have hz : z = 1501 + 2187 * k := by norm_num at hshape; omega
  constructor
  · rw [hu, show 2 ^ 9 * (9 * (11 + 16 * k)) - 91 = 50597 + 2 ^ 13 * (9 * k) by norm_num; omega,
      evenAdjacentReturn_affine 13 50597 9 1501 243 k (by decide) (by decide), hz]
  · rw [hu, show 2 ^ 5 * (243 * (11 + 16 * k)) - 91 = 85445 + 2 ^ 9 * (243 * k) by norm_num; omega,
      evenAdjacentReturn_affine 9 85445 243 1502 9 k (by decide) (by decide), hz]
    omega

/-- Transport the blocked even-adjacent case to its gap-two base at the original rank. -/
theorem triplingAgreement_iff_clockTwoOddCycleAdjacentOpposite {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b q t s o : ℕ} (ht : Odd t) (ho : Odd o) (hb : b = 32 * (2 ^ (11 * q + 4) * t) - 6)
    (haMod : (2 ^ (11 * q + 4) * t) % 243 = 221)
    (hshape : 3 ^ 7 * (3 ^ (7 * q) * t) = 9 + 2 ^ (s + 5) * o) (hphase : (3 ^ s * o) % 4 = 1)
    (hbelow : TriplingAgreementBelowWith W P b) :
    let y := (3 ^ s * o - 1) / 4
    (P b ↔ P (9 * b - 1)) ↔ (P y ↔ P (9 * y + 2)) := by
  subst b
  let a := 2 ^ (11 * q + 4) * t
  let u := 3 ^ (7 * q) * t
  let z := 2 * (2 ^ s * o - 1)
  have hpos : 0 < 2 ^ s * o := Nat.mul_pos (by positivity) ho.pos
  change 3 ^ 7 * u = 9 + 2 ^ (s + 5) * o at hshape
  have hnum : 16 * z + 41 = 3 ^ 7 * u := by
    rw [hshape, show 2 ^ (s + 5) * o = 32 * (2 ^ s * o) by rw [pow_add]; ring]
    dsimp only [z]
    omega
  have hmod : u % 16 = 11 := by
    have hm : Nat.ModEq 16 ((3 : ℕ) ^ 7 * u) (3 ^ 7 * 11) := by
      change (3 ^ 7 * u) % 16 = (3 ^ 7 * 11) % 16
      rw [← hnum]
      norm_num
    exact Nat.ModEq.cancel_left_of_coprime (by decide) hm
  have hA : a = 2 ^ (11 * q + 5 - 1) * t := by
    dsimp only [a]
    rw [show 11 * q + 5 - 1 = 11 * q + 4 by omega]
  obtain ⟨hcL, hcR⟩ := triplingClockTwoOddCycle_departures (q := q) (r := 5) (by decide) ht.pos hA
  obtain ⟨hL, hR⟩ := clockTwoAdjacentOpposite_landings hmod hnum
  obtain ⟨hpaid, hupper⟩ := clockTwoAdjacentOpposite_paidLabels hp hW haMod hbelow
  have hleft := hpaid.trans ((evenAdjacentReturn_label hp hcL).trans (evenAdjacentReturn_label hp hL))
  have hright := hupper.trans ((evenAdjacentReturn_label hp hcR).trans (evenAdjacentReturn_label hp hR))
  exact (iff_congr hleft hright).trans (triplingAgreement_iff_adjacentEvenOddRunGap hp ho hphase)

def TriplingClockTwoOddCycleAdjacentOppositeWith (terminal : ℕ → Prop) (b : ℕ) : Prop :=
  ∃ q t s o : ℕ, Odd t ∧ Odd o ∧
    (let a := 2 ^ (11 * q + 4) * t
     b = 32 * a - 6 ∧ a % 243 = 221 ∧
       3 ^ 7 * (3 ^ (7 * q) * t) = 9 + 2 ^ (s + 5) * o ∧ (3 ^ s * o) % 4 = 1 ∧
       TriplingGapTwoEvenAdjacentChain terminal ((3 ^ s * o - 1) / 4))

theorem triplingAgreement_of_clockTwoOddCycleAdjacentOppositeWith {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {terminal : ℕ → Prop} (hterminal : ∀ y, terminal y → (P y ↔ P (9 * y + 2))) {b : ℕ}
    (hcovered : TriplingClockTwoOddCycleAdjacentOppositeWith terminal b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨q, t, s, o, ht, ho, hb, haMod, hshape, hphase, hchain⟩ := hcovered
  exact (triplingAgreement_iff_clockTwoOddCycleAdjacentOpposite hp hW ht ho hb haMod hshape hphase hbelow).mpr
    (triplingAgreement_of_gapTwoEvenAdjacentChain hp hterminal hchain)

def TriplingClockTwoOddCycleAdjacentOppositeCovered (b : ℕ) : Prop :=
  TriplingClockTwoOddCycleAdjacentOppositeWith (fun _ => False) b

theorem triplingAgreement_of_clockTwoOddCycleAdjacentOppositeCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W) {b : ℕ}
    (hcovered : TriplingClockTwoOddCycleAdjacentOppositeCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) :=
  triplingAgreement_of_clockTwoOddCycleAdjacentOppositeWith hp hW (fun _ h => False.elim h) hcovered hbelow

#print axioms triplingGapTwo_evenAdjacent_coordinates
#print axioms triplingGapTwo_evenAdjacent_merge
#print axioms triplingAgreement_iff_gapTwoEvenAdjacentReturn
#print axioms triplingGapTwo_evenAdjacentReturn_lt_iff
#print axioms triplingAgreement_of_gapTwoEvenAdjacentChain
#print axioms triplingAgreement_of_gapTwoEvenQuarterPrice
#print axioms triplingAgreement_iff_clockTwoOddCycleAdjacentOpposite
#print axioms triplingAgreement_of_clockTwoOddCycleAdjacentOppositeCovered

end CollatzConjecture
