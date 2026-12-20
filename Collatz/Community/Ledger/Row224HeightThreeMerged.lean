import Collatz.Community.Ledger.Row224InsertedLevels

/-!
# Gate-free direct-merging Height-3 classes on the Row224InsertedLevels rank

Eliminates 154 prefix-free dyadic subfamilies (t ≡ t0 (mod 2^m), 10 ≤ m ≤ 16, total density
423 / 65536 = 0.6454%) of Row 224 Height 3 (b = 244 + 576 * t) directly at Row224InsertedLevels.weight
with zero gates, zero helper comparisons, and zero rank modification (d = 0).

Each leaf (t0, m, J) satisfies shortcutStep^[J] b = shortcutStep^[J] (9 * b - 1) identically for
every b = 244 + 576 * (t0 + 2^m * k) (J = 6 + m), verified over all 154 leaves by decide +kernel.
-/

namespace CollatzConjecture.Row224HeightThreeMerged

open Function
open ThreeHeightSixGateCertificates (Form endpoint upper value)
open ThreeLowPairRank (Q)
open ThreeFourLevelRank (Open)
open Row224InsertedLevels (weight levels)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private invariant from Collatz.Community.Ledger.Row224InsertedLevels

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

structure MergedLeaf where
  t0 : ℕ
  m : ℕ
  clocks : ℕ
  deriving DecidableEq

def MergedLeaf.form (l : MergedLeaf) : Form :=
  ⟨244 + 576 * l.t0, 576 * 2 ^ l.m⟩

def MergedLeaf.Valid (l : MergedLeaf) : Prop :=
  l.t0 < 2 ^ l.m ∧
  2 ^ l.clocks ∣ l.form.slope ∧
  endpoint l.form l.clocks = endpoint (upper l.form) l.clocks

instance (l : MergedLeaf) : Decidable l.Valid := by
  unfold MergedLeaf.Valid
  infer_instance

private theorem label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (j n : ℕ) : P n ↔ P (shortcutStep^[j] n) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply']
    exact ih.trans (inv _)

theorem MergedLeaf.sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {l : MergedLeaf} (hl : l.Valid) (k : ℕ) :
    Q P (value l.form k) := by
  obtain ⟨_, dvd, eq⟩ := hl
  have hpos : 0 < l.form.constant := by dsimp [MergedLeaf.form]; omega
  have hds : 2 ^ l.clocks ∣ (upper l.form).slope := dvd_mul_of_dvd_right dvd 9
  have hmeet : shortcutStep^[l.clocks] (value l.form k) =
      shortcutStep^[l.clocks] (9 * value l.form k - 1) := by
    rw [endpoint_value l.form l.clocks k dvd, ← upper_value l.form k hpos,
      endpoint_value (upper l.form) l.clocks k hds, eq]
  refine (label inv l.clocks _).trans ?_
  rw [hmeet]
  exact (label inv l.clocks _).symm

/-- Minimal prefix-free list of 154 gate-free Height-3 direct-merge leaves (m ≤ 16, density
423 / 65536 = 0.6454% of 244 mod 576). -/
def mergedLeaves : List MergedLeaf := [
  ⟨164, 10, 16⟩,
  ⟨932, 11, 17⟩,
  ⟨1444, 12, 18⟩,
  ⟨3364, 12, 18⟩,
  ⟨2116, 13, 19⟩,
  ⟨2808, 13, 19⟩,
  ⟨3572, 13, 19⟩,
  ⟨3812, 13, 19⟩,
  ⟨4388, 13, 19⟩,
  ⟨4516, 13, 19⟩,
  ⟨6988, 13, 19⟩,
  ⟨1220, 14, 20⟩,
  ⟨1764, 14, 20⟩,
  ⟨2340, 14, 20⟩,
  ⟨3142, 14, 20⟩,
  ⟨4468, 14, 20⟩,
  ⟨4900, 14, 20⟩,
  ⟨5620, 14, 20⟩,
  ⟨6092, 14, 20⟩,
  ⟨6564, 14, 20⟩,
  ⟨6832, 14, 20⟩,
  ⟨7940, 14, 20⟩,
  ⟨8260, 14, 20⟩,
  ⟨8824, 14, 20⟩,
  ⟨8952, 14, 20⟩,
  ⟨11108, 14, 20⟩,
  ⟨12812, 14, 20⟩,
  ⟨13132, 14, 20⟩,
  ⟨14606, 14, 20⟩,
  ⟨16060, 14, 20⟩,
  ⟨372, 15, 21⟩,
  ⟨524, 15, 21⟩,
  ⟨844, 15, 21⟩,
  ⟨1510, 15, 21⟩,
  ⟨1524, 15, 21⟩,
  ⟨2468, 15, 21⟩,
  ⟨2736, 15, 21⟩,
  ⟨3108, 15, 21⟩,
  ⟨3140, 15, 21⟩,
  ⟨3772, 15, 21⟩,
  ⟨5860, 15, 21⟩,
  ⟨6436, 15, 21⟩,
  ⟨6644, 15, 21⟩,
  ⟨7676, 15, 21⟩,
  ⟨10232, 15, 21⟩,
  ⟨10328, 15, 21⟩,
  ⟨12036, 15, 21⟩,
  ⟨12356, 15, 21⟩,
  ⟨12761, 15, 21⟩,
  ⟨12920, 15, 21⟩,
  ⟨13048, 15, 21⟩,
  ⟨15430, 15, 21⟩,
  ⟨16398, 15, 21⟩,
  ⟨17188, 15, 21⟩,
  ⟨17612, 15, 21⟩,
  ⟨18380, 15, 21⟩,
  ⟨18702, 15, 21⟩,
  ⟨19944, 15, 21⟩,
  ⟨22601, 15, 21⟩,
  ⟨22628, 15, 21⟩,
  ⟨23396, 15, 21⟩,
  ⟨24396, 15, 21⟩,
  ⟨25258, 15, 21⟩,
  ⟨25844, 15, 21⟩,
  ⟨29124, 15, 21⟩,
  ⟨29412, 15, 21⟩,
  ⟨29892, 15, 21⟩,
  ⟨30008, 15, 21⟩,
  ⟨32468, 15, 21⟩,
  ⟨28, 16, 22⟩,
  ⟨92, 16, 22⟩,
  ⟨676, 16, 22⟩,
  ⟨3060, 16, 22⟩,
  ⟨3844, 16, 22⟩,
  ⟨4164, 16, 22⟩,
  ⟨4324, 16, 22⟩,
  ⟨4836, 16, 22⟩,
  ⟨5432, 16, 22⟩,
  ⟨6862, 16, 22⟩,
  ⟨8206, 16, 22⟩,
  ⟨8564, 16, 22⟩,
  ⟨9428, 16, 22⟩,
  ⟨9702, 16, 22⟩,
  ⟨9716, 16, 22⟩,
  ⟨10216, 16, 22⟩,
  ⟨10510, 16, 22⟩,
  ⟨10820, 16, 22⟩,
  ⟨10928, 16, 22⟩,
  ⟨11332, 16, 22⟩,
  ⟨11752, 16, 22⟩,
  ⟨13156, 16, 22⟩,
  ⟨13991, 16, 22⟩,
  ⟨14409, 16, 22⟩,
  ⟨15548, 16, 22⟩,
  ⟨15868, 16, 22⟩,
  ⟨16116, 16, 22⟩,
  ⟨16345, 16, 22⟩,
  ⟨17066, 16, 22⟩,
  ⟨17652, 16, 22⟩,
  ⟨18168, 16, 22⟩,
  ⟨18388, 16, 22⟩,
  ⟨18424, 16, 22⟩,
  ⟨19652, 16, 22⟩,
  ⟨19772, 16, 22⟩,
  ⟨20056, 16, 22⟩,
  ⟨20750, 16, 22⟩,
  ⟨20780, 16, 22⟩,
  ⟨20953, 16, 22⟩,
  ⟨22814, 16, 22⟩,
  ⟨23812, 16, 22⟩,
  ⟨25100, 16, 22⟩,
  ⟨25420, 16, 22⟩,
  ⟨25956, 16, 22⟩,
  ⟨26552, 16, 22⟩,
  ⟨27684, 16, 22⟩,
  ⟨28036, 16, 22⟩,
  ⟨28604, 16, 22⟩,
  ⟨29016, 16, 22⟩,
  ⟨30820, 16, 22⟩,
  ⟨31220, 16, 22⟩,
  ⟨31588, 16, 22⟩,
  ⟨32076, 16, 22⟩,
  ⟨32452, 16, 22⟩,
  ⟨32588, 16, 22⟩,
  ⟨34065, 16, 22⟩,
  ⟨36868, 16, 22⟩,
  ⟨37316, 16, 22⟩,
  ⟨37496, 16, 22⟩,
  ⟨37624, 16, 22⟩,
  ⟨37958, 16, 22⟩,
  ⟨38084, 16, 22⟩,
  ⟨39716, 16, 22⟩,
  ⟨39736, 16, 22⟩,
  ⟨40660, 16, 22⟩,
  ⟨40908, 16, 22⟩,
  ⟨43428, 16, 22⟩,
  ⟨45068, 16, 22⟩,
  ⟨49292, 16, 22⟩,
  ⟨51288, 16, 22⟩,
  ⟨52105, 16, 22⟩,
  ⟨53708, 16, 22⟩,
  ⟨55668, 16, 22⟩,
  ⟨56390, 16, 22⟩,
  ⟨57464, 16, 22⟩,
  ⟨58032, 16, 22⟩,
  ⟨58124, 16, 22⟩,
  ⟨58148, 16, 22⟩,
  ⟨58572, 16, 22⟩,
  ⟨59150, 16, 22⟩,
  ⟨59340, 16, 22⟩,
  ⟨61116, 16, 22⟩,
  ⟨61688, 16, 22⟩,
  ⟨63204, 16, 22⟩,
  ⟨63780, 16, 22⟩
]

theorem valid : ∀ l ∈ mergedLeaves, l.Valid := by
  have ok : mergedLeaves.all (fun l => decide l.Valid) = true := by decide +kernel
  intro l mem
  exact of_decide_eq_true (List.all_eq_true.mp ok l mem)

def DirectMerged (b : ℕ) : Prop :=
  b % 576 = 244 ∧ ∃ l ∈ mergedLeaves, (b / 576) % 2 ^ l.m = l.t0

theorem direct_merged_pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b : ℕ} (hm : DirectMerged b) : Q P b := by
  obtain ⟨row, l, mem, phase⟩ := hm
  let k := (b / 576) / 2 ^ l.m
  have hk : value l.form k = b := by
    have hdiv : l.t0 + 2 ^ l.m * k = b / 576 := by
      dsimp [k]
      rw [← phase]
      exact Nat.mod_add_div (b / 576) (2 ^ l.m)
    dsimp [MergedLeaf.form, value]
    rw [show 244 + 576 * l.t0 + 576 * 2 ^ l.m * k = 244 + 576 * (l.t0 + 2 ^ l.m * k) by ring, hdiv]
    omega
  rw [← hk]
  exact MergedLeaf.sound inv (valid l mem) k

def Paid (b : ℕ) : Prop := Row224InsertedLevels.Paid b ∨ DirectMerged b

theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (b : ℕ) (op : Open b) (h : Paid b) (below : TriplingAgreementBelowWith weight P b) :
    Q P b := by
  rcases h with old | direct
  · exact Row224InsertedLevels.pay inv b op old below
  · exact direct_merged_pay inv direct

def Rest (b : ℕ) : Prop :=
  (b % 576 = 244 ∧ ¬ DirectMerged b) ∨
  (b % 1152 = 1108 ∧ b % 62208 ≠ 18388) ∨
  (b % 2304 = 1684 ∧ b % 20736 ≠ 17812) ∨
  (b % 9216 = 532 ∧ b % 27648 ≠ 18964)

theorem rest_iff {b : ℕ} : (Open b ∧ ¬ Paid b) ↔ Rest b := by
  rw [Paid, not_or, ← and_assoc, Row224InsertedLevels.rest_iff]
  constructor
  · rintro ⟨old, nd⟩
    rcases old with h3 | h4 | h5 | h7
    · exact Or.inl ⟨h3, nd⟩
    · exact Or.inr (Or.inl h4)
    · exact Or.inr (Or.inr (Or.inl h5))
    · exact Or.inr (Or.inr (Or.inr h7))
  · rintro (⟨h3, nd⟩ | h4 | h5 | h7)
    · exact ⟨Or.inl h3, nd⟩
    · refine ⟨Or.inr (Or.inl h4), ?_⟩
      rintro ⟨bad, _⟩
      omega
    · refine ⟨Or.inr (Or.inr (Or.inl h5)), ?_⟩
      rintro ⟨bad, _⟩
      omega
    · refine ⟨Or.inr (Or.inr (Or.inr h7)), ?_⟩
      rintro ⟨bad, _⟩
      omega

theorem rest_shape {b : ℕ} (op : Open b) (out : ¬ Paid b) : Rest b :=
  rest_iff.mp ⟨op, out⟩

theorem collatz_iff_rest :
    (∀ n : ℕ, 0 < n → ReachesOne n) ↔
    (∀ b, Rest b → TriplingAgreementBelowWith weight ReachesOne b → Q ReachesOne b) := by
  rw [ThreeLevelFunctionRank.collatz_iff_rest levels ThreeFourLevelRank.budget Paid (pay invariant)]
  exact ⟨fun f b r => f b (rest_iff.mpr r).1 (rest_iff.mpr r).2,
    fun f b op out => f b (rest_shape op out)⟩

theorem open_steps_iff_rest :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    (∀ b, Rest b → TriplingAgreementBelowWith weight ReachesOne b → Q ReachesOne b) := by
  rw [ThreeLevelFunctionRank.open_steps_iff_rest levels ThreeFourLevelRank.budget Paid (pay invariant)]
  exact ⟨fun f b r => f b (rest_iff.mpr r).1 (rest_iff.mpr r).2,
    fun f b op out => f b (rest_shape op out)⟩

#print axioms valid
#print axioms direct_merged_pay
#print axioms rest_iff
#print axioms collatz_iff_rest
#print axioms open_steps_iff_rest

end CollatzConjecture.Row224HeightThreeMerged
