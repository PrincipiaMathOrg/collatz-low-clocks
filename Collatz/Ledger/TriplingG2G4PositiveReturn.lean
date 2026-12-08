import Collatz.Ledger.TriplingLowerPositiveRun
import Collatz.Ledger.TriplingUpperTwoOddShallow

namespace CollatzConjecture

open Function

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 600

private theorem g2g4PositiveLabel {P : ℕ → Prop} (hp : ∀ a, P a ↔ P (shortcutStep a))
    {a z n : ℕ} (h : shortcutStep^[n] a = z) : P a ↔ P z := by
  subst z
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- References and exact clocks for a positive pair in the normalized
shortest two-odd upper branch. -/
structure TriplingG2G4PositiveProfile where
  depth : ℕ
  seed : ℕ
  odds : ℕ
  offset : ℕ
  lowerSeed : ℕ
  upperSeed : ℕ
  lowerClock : ℕ
  lowerOdds : ℕ
  upperClock : ℕ
  upperOdds : ℕ
  minPrecision : ℕ

namespace TriplingG2G4PositiveProfile

abbrev leftIndex (p : TriplingG2G4PositiveProfile) (s : ℕ) : ℕ :=
  (s - p.lowerClock) / 2 - 2 + p.lowerOdds

abbrev rightIndex (p : TriplingG2G4PositiveProfile) (s : ℕ) : ℕ :=
  (s + 1 - p.upperClock) / 2 - 2 + (p.depth + 2 - p.odds + p.upperOdds)

abbrev index (p : TriplingG2G4PositiveProfile) (s : ℕ) : ℕ :=
  max (p.leftIndex s) (p.rightIndex s)

abbrev Valid (p : TriplingG2G4PositiveProfile) : Prop :=
  let D := p.depth
  let o := p.odds
  let C := p.offset
  let q := D + 2 - o
  (3 ^ (D + 2) * p.seed + 11) % 32 = 16 ∧
  32 * shortcutStep^[5] p.seed = 3 ^ o * p.seed + C ∧
  shortcutSlope 5 p.seed = 3 ^ o ∧ o ≤ D + 2 ∧
  16 * p.upperSeed + 3 ^ q * C = 3 ^ q * (32 * p.lowerSeed) + 11 ∧
  shortcutStep^[p.lowerClock] p.lowerSeed = 1 ∧
  shortcutSlope p.lowerClock p.lowerSeed = 3 ^ p.lowerOdds ∧
  shortcutStep^[p.upperClock] p.upperSeed = 1 ∧
  shortcutSlope p.upperClock p.upperSeed = 3 ^ p.upperOdds ∧
  p.lowerClock + 6 ≤ p.minPrecision ∧ p.upperClock + 5 ≤ p.minPrecision

abbrev Budget (p : TriplingG2G4PositiveProfile) (d s : ℕ) : Prop :=
  1048576 * 25 * 3 ^ p.odds * 3 ^ (p.index s) < 2 ^ (d + s + 5)

end TriplingG2G4PositiveProfile

private theorem g2g4PositiveWord (p : TriplingG2G4PositiveProfile) (hv : p.Valid)
    {u : ℕ} (hseed : u % 32 = p.seed) :
    32 * shortcutStep^[5] u = 3 ^ p.odds * u + p.offset := by
  obtain ⟨_, hs, ho, _⟩ := hv
  let k := u / 32
  have hform : u = p.seed + 2 ^ 5 * k := by
    have h := Nat.mod_add_div u 32
    rw [hseed] at h
    exact h.symm
  rw [hform, shortcutIterate_add_pow, Nat.mul_add 32, hs, ho]
  ring

private theorem g2g4PositiveUpperLabel {P : ℕ → Prop} (hp : ∀ a, P a ↔ P (shortcutStep a))
    {d D u X : ℕ} (hu : 0 < u) (hphase : D = d + 2 ∨ D = d + 3)
    (hX : 3 ^ (D + 2) * u + 11 = 16 * X) : P (9 * (2 ^ d * u) - 1) ↔ P X := by
  obtain ⟨v, hv, _, _, ht, _⟩ := triplingTwoOddShallow_prefix (D := D) (u := u) (g := 2)
    (G := 4) (X := X) hu (by decide) (by decide) (by exact hX)
  have ht' : shortcutStep^[2] v = X := by simpa using ht
  exact (triplingUpperHalving_upperLabel hp hu (by decide) hphase hv).trans (g2g4PositiveLabel hp ht')

/-- Two arbitrary positive reference clocks close the shortest upper branch
when the finite support of their phase comparison fits the original rank. -/
theorem triplingAgreement_of_g2G4PositiveReturnWithCost {P : ℕ → Prop} (hp : ∀ a, P a ↔ P (shortcutStep a))
    {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    (p : TriplingG2G4PositiveProfile) (hv : p.Valid) {d u s w : ℕ}
    (hphase : p.depth = d + 2 ∨ p.depth = d + 3) (hu : 0 < u) (hseed : u % 32 = p.seed)
    (hs : p.minPrecision ≤ s) (hw : Odd w) (hy : shortcutStep^[5] u = p.lowerSeed + 2 ^ s * w)
    (hbudget : 1048576 * (1 + 24 * (3 ^ (p.index s) * w)) < W (2 ^ d * u))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hword := g2g4PositiveWord p hv hseed
  obtain ⟨_, _, _, hpD, hR, hTl, hOl, hTu, hOu, htL, htU⟩ := hv
  let q := p.depth + 2 - p.odds
  let X := p.upperSeed + 2 ^ (s + 1) * (3 ^ q * w)
  have hX : 3 ^ (p.depth + 2) * u + 11 = 16 * X := by
    have hshape : 3 ^ q * (3 ^ p.odds * u + p.offset) =
        3 ^ q * (32 * p.lowerSeed) + 16 * (2 ^ (s + 1) * (3 ^ q * w)) := by
      rw [← hword, hy, pow_add]
      ring
    have hpow : 3 ^ q * (3 ^ p.odds * u) = 3 ^ (p.depth + 2) * u := by
      rw [← mul_assoc, ← pow_add, show q + p.odds = p.depth + 2 by dsimp [q]; omega]
    rw [mul_add, hpow] at hshape
    change 16 * p.upperSeed + 3 ^ q * p.offset = 3 ^ q * (32 * p.lowerSeed) + 11 at hR
    dsimp only [X]
    rw [Nat.mul_add]
    omega
  let h := s - p.lowerClock
  let H := s + 1 - p.upperClock
  let k := h / 2 - 2
  let j := H / 2 - 2
  let e := h % 2
  let f := H % 2
  have hk : 0 < k := by dsimp [k, h]; omega
  have hj : 0 < j := by dsimp [j, H]; omega
  have he : e ≤ 1 := by dsimp [e]; omega
  have hf : f ≤ 1 := by dsimp [f]; omega
  have hscale : s = p.lowerClock + 2 * (k + 2) + e := by dsimp [k, e, h]; omega
  have hscale' : s + 1 = p.upperClock + 2 * (j + 2) + f := by dsimp [j, f, H]; omega
  have hY : shortcutStep^[5] u = p.lowerSeed + 2 ^ (p.lowerClock + 2 * (k + 2) + e) * (1 * w) := by
    rw [← hscale, one_mul]
    exact hy
  have hX' : X = p.upperSeed + 2 ^ (p.upperClock + 2 * (j + 2) + f) * (3 ^ q * w) := by rw [← hscale']
  have hL := (g2g4PositiveLabel hp (shortcutFork_halvings d u)).trans (g2g4PositiveLabel hp
    (rfl : shortcutStep^[5] u = shortcutStep^[5] u))
  have hR := g2g4PositiveUpperLabel hp hu hphase hX
  have hmid := triplingLabels_of_positiveExitProfilesWith hp hW (E := p.lowerOdds) (E' := q + p.upperOdds)
    hj hk he hf hw hY hX' hTl hTu (by simpa using hOl) (by rw [hOu, pow_add, mul_comm]) hbudget hbelow
  exact hL.trans (hmid.trans hR.symm)

/-- A uniform affine coefficient bound pays for the common positive phase window. -/
theorem triplingG2G4PositivePrice {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    (p : TriplingG2G4PositiveProfile) (hv : p.Valid) {d u s w : ℕ} (hseed : u % 32 = p.seed)
    (hw : 0 < w) (hy : shortcutStep^[5] u = p.lowerSeed + 2 ^ s * w)
    (hoffset : p.offset ≤ 32 * p.lowerSeed) (hbudget : p.Budget d s) :
    1048576 * (1 + 24 * (3 ^ (p.index s) * w)) < W (2 ^ d * u) := by
  have hword := g2g4PositiveWord p hv hseed
  rw [hy, Nat.mul_add] at hword
  have hvalue : 3 ^ p.odds * u = 32 * p.lowerSeed - p.offset + 32 * (2 ^ s * w) := by omega
  have hle : 2 ^ (d + s + 5) * w ≤ 3 ^ p.odds * (2 ^ d * u) := calc
    _ = 2 ^ d * (32 * (2 ^ s * w)) := by rw [pow_add, pow_add]; ring
    _ ≤ 2 ^ d * (32 * p.lowerSeed - p.offset + 32 * (2 ^ s * w)) :=
      Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    _ = _ := by rw [← hvalue]; ring
  have hz : 0 < 3 ^ p.index s * w := by positivity
  have h25 : 1 + 24 * (3 ^ p.index s * w) ≤ 25 * (3 ^ p.index s * w) := by omega
  have hlt : 3 ^ p.odds * (1048576 * (1 + 24 * (3 ^ p.index s * w))) < 3 ^ p.odds * (2 ^ d * u) := calc
    _ ≤ 3 ^ p.odds * (1048576 * (25 * (3 ^ p.index s * w))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h25)
    _ = (1048576 * 25 * 3 ^ p.odds * 3 ^ p.index s) * w := by ring
    _ < 2 ^ (d + s + 5) * w := Nat.mul_lt_mul_of_pos_right hbudget hw
    _ ≤ _ := hle
  exact (Nat.lt_of_mul_lt_mul_left hlt).trans_le ((extendedTriplingWeight_ge _).trans (hW.1 _))

private theorem g2g4PositiveBudget_step (p : TriplingG2G4PositiveProfile) (hv : p.Valid)
    {d s : ℕ} (hs : p.minPrecision ≤ s) (h : p.Budget d s) : p.Budget d (s + 2) := by
  have hl : p.lowerClock + 6 ≤ s := hv.2.2.2.2.2.2.2.2.2.1.trans hs
  have hr : p.upperClock + 5 ≤ s := hv.2.2.2.2.2.2.2.2.2.2.trans hs
  have hleft : p.leftIndex (s + 2) = p.leftIndex s + 1 := by dsimp [TriplingG2G4PositiveProfile.leftIndex]; omega
  have hright : p.rightIndex (s + 2) = p.rightIndex s + 1 := by dsimp [TriplingG2G4PositiveProfile.rightIndex]; omega
  have hi : p.index (s + 2) = p.index s + 1 := by
    change max (p.leftIndex (s + 2)) (p.rightIndex (s + 2)) =
      max (p.leftIndex s) (p.rightIndex s) + 1
    rw [hleft, hright]
    omega
  change 1048576 * 25 * 3 ^ p.odds * 3 ^ p.index (s + 2) < 2 ^ (d + (s + 2) + 5)
  rw [hi, pow_succ, ← mul_assoc, show d + (s + 2) + 5 = d + s + 5 + 2 by omega, pow_add]
  exact (Nat.mul_lt_mul_of_pos_right h (by decide : 0 < 3)).trans_le
    (Nat.mul_le_mul_left _ (by decide : 3 ≤ 2 ^ 2))

/-- The two first parity budgets give the same bound at every higher
precision by the exact per-period slope increase. -/
theorem triplingG2G4PositiveBudget_of_parities (p : TriplingG2G4PositiveProfile) (hv : p.Valid)
    {d s : ℕ} (hs : p.minPrecision ≤ s)
    (h0 : p.Budget d p.minPrecision) (h1 : p.Budget d (p.minPrecision + 1)) : p.Budget d s := by
  have hiter (r : ℕ) (hr : p.minPrecision ≤ r) (h : p.Budget d r) (n : ℕ) :
      p.Budget d (r + 2 * n) := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      have hn := g2g4PositiveBudget_step p hv (show p.minPrecision ≤ r + 2 * n by omega) ih
      rwa [show r + 2 * n + 2 = r + 2 * (n + 1) by omega] at hn
  let n := (s - p.minPrecision) / 2
  have hcases : s = p.minPrecision + 2 * n ∨ s = p.minPrecision + 1 + 2 * n := by dsimp [n]; omega
  rcases hcases with h | h
  · rw [h]; exact hiter _ le_rfl h0 n
  · rw [h]; exact hiter _ (by omega) h1 n


/-- Positive profiles for both phases at every shallow dyadic depth. -/
def triplingG2G4PositiveProfiles : List TriplingG2G4PositiveProfile :=
  [⟨2, 21, 1, 1, 1, 53, 0, 0, 9, 2, 95⟩,
   ⟨3, 7, 4, 73, 3, 5, 5, 2, 4, 1, 114⟩,
   ⟨4, 13, 2, 11, 1, 107, 0, 0, 64, 36, 154⟩,
   ⟨5, 15, 4, 65, 3, 53, 5, 2, 9, 2, 107⟩,
   ⟨6, 5, 2, 19, 1, 593, 0, 0, 49, 25, 133⟩,
   ⟨7, 23, 3, 19, 1, 593, 0, 0, 49, 25, 137⟩,
   ⟨8, 29, 3, 49, 2, 2051, 1, 0, 27, 10, 109⟩,
   ⟨9, 31, 5, 211, 7, 593, 11, 5, 49, 25, 143⟩,
   ⟨10, 21, 1, 1, 1, 343223, 0, 0, 71, 33, 123⟩,
   ⟨11, 7, 4, 73, 3, 28295, 5, 2, 99, 53, 171⟩,
   ⟨12, 13, 2, 11, 1, 697517, 0, 0, 110, 57, 162⟩,
   ⟨13, 15, 4, 65, 3, 343223, 5, 2, 71, 33, 131⟩,
   ⟨14, 5, 2, 19, 1, 3886163, 0, 0, 179, 99, 225⟩,
   ⟨15, 23, 3, 19, 1, 3886163, 0, 0, 179, 99, 227⟩,
   ⟨16, 29, 3, 49, 2, 13452101, 1, 0, 165, 89, 207⟩,
   ⟨17, 31, 5, 211, 7, 3886163, 11, 5, 179, 99, 233⟩,
   ⟨18, 21, 1, 1, 1, 2251881593, 0, 0, 166, 85, 178⟩,
   ⟨19, 7, 4, 73, 3, 185638985, 5, 2, 191, 103, 223⟩,
   ⟨20, 13, 2, 11, 1, 4576404527, 0, 0, 194, 102, 208⟩,
   ⟨21, 15, 4, 65, 3, 2251881593, 5, 2, 166, 85, 188⟩,
   ⟨22, 5, 2, 19, 1, 25497110933, 0, 0, 141, 67, 149⟩,
   ⟨23, 23, 3, 19, 1, 25497110933, 0, 0, 141, 67, 151⟩,
   ⟨24, 29, 3, 49, 2, 88259230151, 1, 0, 260, 141, 265⟩,
   ⟨25, 31, 5, 211, 7, 25497110933, 11, 5, 141, 67, 157⟩,
   ⟨26, 21, 1, 1, 1, 14774595127163, 0, 0, 155, 70, 160⟩,
   ⟨27, 7, 4, 73, 3, 1217977376075, 5, 2, 210, 107, 215⟩,
   ⟨28, 13, 2, 11, 1, 30025790097137, 0, 0, 278, 147, 283⟩,
   ⟨29, 15, 4, 65, 3, 14774595127163, 5, 2, 155, 70, 160⟩,
   ⟨30, 5, 2, 19, 1, 167286544826903, 0, 0, 187, 88, 192⟩,
   ⟨31, 23, 3, 19, 1, 167286544826903, 0, 0, 187, 88, 192⟩,
   ⟨32, 29, 3, 49, 2, 579068809016201, 1, 0, 195, 92, 200⟩,
   ⟨33, 31, 5, 211, 7, 167286544826903, 11, 5, 187, 88, 192⟩,
   ⟨34, 21, 1, 1, 1, 96936118629311933, 0, 0, 193, 86, 198⟩,
   ⟨35, 7, 4, 73, 3, 7991149564423565, 5, 2, 294, 152, 299⟩,
   ⟨36, 13, 2, 11, 1, 196999208827311347, 0, 0, 259, 127, 264⟩,
   ⟨37, 15, 4, 65, 3, 96936118629311933, 5, 2, 193, 86, 198⟩,
   ⟨38, 5, 2, 19, 1, 1097567020609306073, 0, 0, 206, 92, 211⟩,
   ⟨39, 23, 3, 19, 1, 1097567020609306073, 0, 0, 206, 92, 211⟩,
   ⟨40, 29, 3, 49, 2, 3799270455955290251, 1, 0, 276, 135, 281⟩,
   ⟨41, 31, 5, 211, 7, 1097567020609306073, 11, 5, 206, 92, 211⟩,
   ⟨42, 21, 1, 1, 1, 635997874326915587903, 0, 0, 307, 150, 312⟩]

private theorem g2g4PositiveProfiles_valid (p : TriplingG2G4PositiveProfile)
    (h : p ∈ triplingG2G4PositiveProfiles) :
    p.Valid ∧ p.offset ≤ 32 * p.lowerSeed ∧
      p.Budget (p.depth - 3) p.minPrecision ∧ p.Budget (p.depth - 3) (p.minPrecision + 1) := by
  simp only [triplingG2G4PositiveProfiles, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Eighty positive neighborhoods in the shortest two-odd upper branch.
The required precision is the exact valuation of the difference from the
lower reference, so the normalized cofactor is odd. -/
def TriplingG2G4PositiveCovered (b : ℕ) : Prop :=
  ∃ d u : ℕ, ∃ p ∈ triplingG2G4PositiveProfiles, ∃ s w : ℕ,
    b = 2 ^ d * u ∧ 0 < u ∧ d ≤ 39 ∧ (p.depth = d + 2 ∨ p.depth = d + 3) ∧
    u % 32 = p.seed ∧ p.minPrecision ≤ s ∧ Odd w ∧ shortcutStep^[5] u = p.lowerSeed + 2 ^ s * w

theorem triplingAgreement_of_g2G4PositiveCovered {P : ℕ → Prop} (hp : ∀ a, P a ↔ P (shortcutStep a))
    {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W) {b : ℕ}
    (h : TriplingG2G4PositiveCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨d, u, p, hpList, s, w, rfl, hu, _, hphase, hseed, hs, hw, hy⟩ := h
  obtain ⟨hv, hoffset, h0, h1⟩ := g2g4PositiveProfiles_valid p hpList
  have hd : p.depth - 3 ≤ d := by omega
  have hbase := triplingG2G4PositiveBudget_of_parities p hv hs h0 h1
  have hbudget : p.Budget d s := hbase.trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hprice := triplingG2G4PositivePrice hW p hv hseed hw.pos hy hoffset hbudget
  exact triplingAgreement_of_g2G4PositiveReturnWithCost hp hW p hv hphase hu hseed hs hw hy hprice hbelow

#print axioms triplingAgreement_of_g2G4PositiveReturnWithCost
#print axioms triplingG2G4PositivePrice
#print axioms triplingG2G4PositiveBudget_of_parities
#print axioms triplingAgreement_of_g2G4PositiveCovered

end CollatzConjecture
