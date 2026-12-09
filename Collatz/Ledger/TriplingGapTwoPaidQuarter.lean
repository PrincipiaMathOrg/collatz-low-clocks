import Collatz.Ledger.TriplingSixGapAdjacent
import Collatz.Ledger.TriplingIntervalRoute

namespace CollatzConjecture

open Function

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

/-- The quarter terminal's two ordinary replays each take exactly three shortcuts. -/
theorem triplingGapTwo_evenQuarter_coordinates (k : ℕ) :
    shortcutStep^[3] (2 + 8 * k) = 1 + 3 * k ∧
      shortcutStep^[3] (9 * (2 + 8 * k) + 2) = 9 * (1 + 3 * k) - 1 := by
  constructor
  · rw [show (8 : ℕ) = 2 ^ 3 by decide, shortcutIterate_add_pow,
      show shortcutStep^[3] 2 = 1 by decide, show shortcutSlope 3 2 = 3 by decide]
  · rw [show 9 * (2 + 8 * k) + 2 = 20 + 2 ^ 3 * (9 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[3] 20 = 8 by decide,
      show shortcutSlope 3 20 = 3 by decide]
    omega

def TriplingGapTwoQuarterPaid (W : ℕ → ℕ) (b y : ℕ) : Prop :=
  y % 8 = 2 ∧ y % 3 = 2 ∧ W ((3 * y + 2) / 8) < W b

/-- The original parent pays the actual quarter weight. Admissibility needs only the residue modulo three. -/
theorem triplingAgreement_of_gapTwoQuarterPaid {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b y : ℕ} (h : TriplingGapTwoQuarterPaid W b y)
    (hbelow : TriplingAgreementBelowWith W P b) : P y ↔ P (9 * y + 2) := by
  obtain ⟨h8, h3, hprice⟩ := h
  let c := (3 * y + 2) / 8
  have hc : 3 * y + 2 = 8 * c := by dsimp only [c]; omega
  have hmod : Nat.ModEq 9 (8 * c) (8 * 1) := by
    change (8 * c) % 9 = (8 * 1) % 9
    omega
  have hc9 : c % 9 = 1 := Nat.ModEq.cancel_left_of_coprime (by decide) hmod
  exact (triplingGapTwo_iff_evenQuarter hp h8 hc).mpr (hbelow c (by omega) hc9 hprice)

/-- Either an affine protection certificate or the full cap justifies the quarter under every compatible rank. -/
def TriplingGapTwoQuarterRaw (b y : ℕ) : Prop :=
  let c := (3 * y + 2) / 8
  y % 8 = 2 ∧ y % 3 = 2 ∧
    ((∃ a s k : ℕ, c = a + s * k ∧ TriplingAffineRoute.light (a, s) = true ∧ c < b) ∨
      1048576 * c < b)

theorem triplingGapTwoQuarterPaid_of_raw {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {b y : ℕ} (h : TriplingGapTwoQuarterRaw b y) : TriplingGapTwoQuarterPaid W b y := by
  obtain ⟨h8, h3, hraw⟩ := h
  let c := (3 * y + 2) / 8
  have hb := (extendedTriplingWeight_ge b).trans (hW.1 b)
  refine ⟨h8, h3, ?_⟩
  change W c < W b
  rcases hraw with ⟨a, s, k, hc, hlight, hstrict⟩ | hcap
  · have hw := TriplingAffineRoute.light_sound hW (c := (a, s)) hlight k
    change W (a + s * k) ≤ a + s * k at hw
    rw [← hc] at hw
    exact hw.trans_lt (hstrict.trans_le hb)
  · exact (hW.2.1 c).trans_lt (hcap.trans_le hb)

/-- A paid quarter can terminate any finite sequence of ordinary returns. -/
theorem triplingAgreement_of_gapTwoEvenAdjacentQuarterChain {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b y : ℕ}
    (hchain : TriplingGapTwoEvenAdjacentChain (TriplingGapTwoQuarterPaid W b) y)
    (hbelow : TriplingAgreementBelowWith W P b) : P y ↔ P (9 * y + 2) :=
  triplingAgreement_of_gapTwoEvenAdjacentChain hp
    (fun _ h => triplingAgreement_of_gapTwoQuarterPaid hp h hbelow) hchain

def TriplingClockTwoOddCycleAdjacentQuarterCoveredWith (W : ℕ → ℕ) (b : ℕ) : Prop :=
  TriplingClockTwoOddCycleAdjacentOppositeWith (TriplingGapTwoQuarterPaid W b) b

theorem triplingAgreement_of_clockTwoOddCycleAdjacentQuarterCoveredWith {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingClockTwoOddCycleAdjacentQuarterCoveredWith W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) :=
  triplingAgreement_of_clockTwoOddCycleAdjacentOppositeWith hp hW
    (fun _ hprice => triplingAgreement_of_gapTwoQuarterPaid hp hprice hbelow) h hbelow

def TriplingClockTwoOddCycleAdjacentQuarterCovered (b : ℕ) : Prop :=
  TriplingClockTwoOddCycleAdjacentOppositeWith (TriplingGapTwoQuarterRaw b) b

theorem triplingAgreement_of_clockTwoOddCycleAdjacentQuarterCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingClockTwoOddCycleAdjacentQuarterCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) :=
  triplingAgreement_of_clockTwoOddCycleAdjacentOppositeWith hp hW
    (fun _ hprice => triplingAgreement_of_gapTwoQuarterPaid hp (triplingGapTwoQuarterPaid_of_raw hW hprice) hbelow)
    h hbelow

def TriplingSixGapAdjacentOppositeWith (terminal : ℕ → Prop) (b : ℕ) : Prop :=
  ∃ r j m p a s o : ℕ, b = 31 + 256 * r ∧ 0 < m ∧ 96 + 729 * r = 8 ^ j * m ∧
    9 ^ j * m = 2 * (1 + 4 ^ p * a) + 7 ∧ 1 + 3 ^ p * a = 2 * (2 ^ s * o - 1) ∧
    Odd o ∧ (3 ^ s * o) % 4 = 1 ∧ TriplingGapTwoEvenAdjacentChain terminal ((3 ^ s * o - 1) / 4)

/-- The six-gap normalization passes its terminal the same induction hypothesis as the depth-one route. -/
theorem triplingAgreement_of_sixGapAdjacentOppositeWith {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {terminal : ℕ → Prop}
    (hterminal : ∀ y, terminal y → (P y ↔ P (9 * y + 2))) {b : ℕ}
    (h : TriplingSixGapAdjacentOppositeWith terminal b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨r, j, m, p, a, s, o, rfl, hm, hpow, heven, hexit, ho, hphase, hchain⟩ := h
  have hgap := triplingAgreement_of_gapTwoEvenAdjacentChain hp hterminal hchain
  have hadj := (triplingAgreement_iff_adjacentEvenOddRunGap hp ho hphase).mpr hgap
  have heq : P (8 ^ j * m - 7) ↔ P (8 ^ j * m - 5) := by
    apply (triplingAgreement_iff_additiveTwoFoldedAdjacent hp hm heven).mpr
    simpa only [show 2 + 3 ^ p * a = (1 + 3 ^ p * a) + 1 by omega, hexit] using hadj
  rw [← hpow, show 96 + 729 * r - 7 = 89 + 729 * r by omega,
    show 96 + 729 * r - 5 = 91 + 729 * r by omega] at heq
  rw [show 9 * (31 + 256 * r) - 1 = 278 + 2304 * r by omega]
  exact (triplingClockTwoThree_iff_addTwo hp r).mpr heq

def TriplingSixGapAdjacentQuarterCoveredWith (W : ℕ → ℕ) (b : ℕ) : Prop :=
  TriplingSixGapAdjacentOppositeWith (TriplingGapTwoQuarterPaid W b) b

theorem triplingAgreement_of_sixGapAdjacentQuarterCoveredWith {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ} (h : TriplingSixGapAdjacentQuarterCoveredWith W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) :=
  triplingAgreement_of_sixGapAdjacentOppositeWith hp
    (fun _ hprice => triplingAgreement_of_gapTwoQuarterPaid hp hprice hbelow) h

def TriplingSixGapAdjacentQuarterCovered (b : ℕ) : Prop :=
  TriplingSixGapAdjacentOppositeWith (TriplingGapTwoQuarterRaw b) b

theorem triplingAgreement_of_sixGapAdjacentQuarterCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingSixGapAdjacentQuarterCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) :=
  triplingAgreement_of_sixGapAdjacentOppositeWith hp
    (fun _ hprice => triplingAgreement_of_gapTwoQuarterPaid hp (triplingGapTwoQuarterPaid_of_raw hW hprice) hbelow) h

private theorem paidQuarter_depthOneEntry {terminal : ℕ → Prop} (j : ℕ)
    (ht : terminal (2167778 + 4251528 * j)) :
    TriplingClockTwoOddCycleAdjacentOppositeWith terminal (64959994 + 127401984 * j) := by
  let t := 126875 + 248832 * j
  let o := 8671113 + 17006112 * j
  refine ⟨0, t, 0, o, Nat.odd_iff.mpr (by dsimp only [t]; omega),
    Nat.odd_iff.mpr (by dsimp only [o]; omega), ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [t] <;> omega
  · norm_num [t] <;> omega
  · norm_num [t, o] <;> omega
  · norm_num [o] <;> omega
  · apply TriplingGapTwoEvenAdjacentChain.base
    rw [show (3 ^ (0 : ℕ) * o - 1) / 4 = 2167778 + 4251528 * j by norm_num [o] <;> omega]
    exact ht

theorem triplingClockTwoOddCycleAdjacentQuarterCovered_of_price {W : ℕ → ℕ} (j : ℕ)
    (hprice : W (812917 + 1594323 * j) < W (64959994 + 127401984 * j)) :
    TriplingClockTwoOddCycleAdjacentQuarterCoveredWith W (64959994 + 127401984 * j) := by
  apply paidQuarter_depthOneEntry j
  refine ⟨by omega, by omega, ?_⟩
  rwa [show (3 * (2167778 + 4251528 * j) + 2) / 8 = 812917 + 1594323 * j by omega]

theorem triplingClockTwoOddCycleAdjacentQuarterCovered_of_light {r : ℕ}
    (hlight : TriplingAffineRoute.light (812917 + 1594323 * r, 51018336) = true) (j : ℕ) :
    TriplingClockTwoOddCycleAdjacentQuarterCovered (64959994 + 127401984 * (r + 32 * j)) := by
  apply paidQuarter_depthOneEntry
  refine ⟨by omega, by omega, Or.inl ⟨812917 + 1594323 * r, 51018336, j, ?_, hlight, ?_⟩⟩ <;> omega

theorem triplingClockTwoOddCycleAdjacentQuarterCovered_first (j : ℕ) :
    TriplingClockTwoOddCycleAdjacentQuarterCovered (192361978 + 4076863488 * j) := by
  have h := triplingClockTwoOddCycleAdjacentQuarterCovered_of_light (r := 1) (by decide) j
  rwa [show 64959994 + 127401984 * (1 + 32 * j) = 192361978 + 4076863488 * j by omega] at h

theorem triplingClockTwoOddCycleAdjacentQuarterCovered_second (j : ℕ) :
    TriplingClockTwoOddCycleAdjacentQuarterCovered (319763962 + 4076863488 * j) := by
  have h := triplingClockTwoOddCycleAdjacentQuarterCovered_of_light (r := 2) (by decide) j
  rwa [show 64959994 + 127401984 * (2 + 32 * j) = 319763962 + 4076863488 * j by omega] at h

private theorem paidQuarter_sixGapEntry {terminal : ℕ → Prop} (j : ℕ)
    (ht : terminal (7250 + 52488 * j)) :
    TriplingSixGapAdjacentOppositeWith terminal (40735 + 294912 * j) := by
  let r := 159 + 1152 * j
  let m := 116007 + 839808 * j
  let a := 57999 + 419904 * j
  let o := 29001 + 209952 * j
  refine ⟨r, 0, m, 0, a, 0, o, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [r]; omega
  · dsimp only [m]; omega
  · norm_num [r, m] <;> omega
  · norm_num [m, a] <;> omega
  · norm_num [a, o] <;> omega
  · exact Nat.odd_iff.mpr (by dsimp only [o]; omega)
  · norm_num [o] <;> omega
  · apply TriplingGapTwoEvenAdjacentChain.base
    rw [show (3 ^ (0 : ℕ) * o - 1) / 4 = 7250 + 52488 * j by norm_num [o] <;> omega]
    exact ht

theorem triplingSixGapAdjacentQuarterCovered_of_price {W : ℕ → ℕ} (j : ℕ)
    (hprice : W (2719 + 19683 * j) < W (40735 + 294912 * j)) :
    TriplingSixGapAdjacentQuarterCoveredWith W (40735 + 294912 * j) := by
  apply paidQuarter_sixGapEntry j
  refine ⟨by omega, by omega, ?_⟩
  rwa [show (3 * (7250 + 52488 * j) + 2) / 8 = 2719 + 19683 * j by omega]

theorem triplingSixGapAdjacentQuarterCovered_of_light {r : ℕ}
    (hlight : TriplingAffineRoute.light (2719 + 19683 * r, 629856) = true) (j : ℕ) :
    TriplingSixGapAdjacentQuarterCovered (40735 + 294912 * (r + 32 * j)) := by
  apply paidQuarter_sixGapEntry
  refine ⟨by omega, by omega, Or.inl ⟨2719 + 19683 * r, 629856, j, ?_, hlight, ?_⟩⟩ <;> omega

theorem triplingSixGapAdjacentQuarterCovered_first (j : ℕ) :
    TriplingSixGapAdjacentQuarterCovered (335647 + 9437184 * j) := by
  have h := triplingSixGapAdjacentQuarterCovered_of_light (r := 1) (by decide) j
  rwa [show 40735 + 294912 * (1 + 32 * j) = 335647 + 9437184 * j by omega] at h

#print axioms triplingGapTwo_evenQuarter_coordinates
#print axioms triplingAgreement_of_gapTwoQuarterPaid
#print axioms triplingGapTwoQuarterPaid_of_raw
#print axioms triplingAgreement_of_gapTwoEvenAdjacentQuarterChain
#print axioms triplingAgreement_of_clockTwoOddCycleAdjacentQuarterCoveredWith
#print axioms triplingAgreement_of_clockTwoOddCycleAdjacentQuarterCovered
#print axioms triplingAgreement_of_sixGapAdjacentQuarterCoveredWith
#print axioms triplingAgreement_of_sixGapAdjacentQuarterCovered
#print axioms triplingClockTwoOddCycleAdjacentQuarterCovered_of_price
#print axioms triplingClockTwoOddCycleAdjacentQuarterCovered_first
#print axioms triplingClockTwoOddCycleAdjacentQuarterCovered_second
#print axioms triplingSixGapAdjacentQuarterCovered_of_price
#print axioms triplingSixGapAdjacentQuarterCovered_first

end CollatzConjecture
