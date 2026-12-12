import Collatz.Community.Ledger.Row314BatchPointed
import Collatz.Community.Ledger.Row314Floor127Window

namespace CollatzConjecture.Row314FloorWindowSelective
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314CommonRank (parent Below)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314FootRank (low)
open Row314OwnOneFullGradeTable (grade)
open ThreeHeightSixGateCertificates
open private Legal replay LowForm low_at from Collatz.Community.Ledger.Row314FootCore
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private extended_purchases from Collatz.Community.Ledger.Row314BatchPointed
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxHeartbeats 20000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 2048

/-- Gate values of the 13 FloorWindow rays other than 136/4094. -/
def Gate13 (b : ℕ) : Prop :=
    (∃ z, b = 725554 + 9437184 * z) ∨
    (∃ z, b = 1262386 + 301989888 * z) ∨
    (∃ z, b = 6370354 + 18874368 * z) ∨
    (∃ z, b = 36025138 + 37748736 * z) ∨
    (∃ z, b = 37992754 + 301989888 * z) ∨
    (∃ z, b = 46139698 + 301989888 * z) ∨
    (∃ z, b = 59622706 + 75497472 * z) ∨
    (∃ z, b = 102744370 + 150994944 * z) ∨
    (∃ z, b = 106817842 + 150994944 * z) ∨
    (∃ z, b = 190042930 + 603979776 * z) ∨
    (∃ z, b = 210479410 + 603979776 * z) ∨
    (∃ z, b = 320670514 + 603979776 * z) ∨
    (∃ z, b = 518722354 + 1207959552 * z)

def Caller13 (h : ℕ) : Prop := h % 4374 = 336 ∨ h % 4374 = 18 ∨ h % 4374 = 1476 ∨ h % 4374 = 4174 ∨ h % 4374 = 550 ∨ h % 4374 = 668 ∨ h % 4374 = 3454 ∨ h % 4374 = 2976 ∨ h % 4374 = 3094 ∨ h % 4374 = 1376 ∨ h % 4374 = 1524 ∨ h % 4374 = 2322 ∨ h % 4374 = 1878

/-- Selective discount: only gate values whose own parent pair already
    merges.  Merged is weight-independent, so these gate parents are
    Paid at the selective weight and do not enter Sparse. -/
def SelGate (b : ℕ) : Prop := Gate13 b ∧ OriginalPaidRayResidual.Merged b

/-- Caller subclasses whose gate at the same parameter is selected. -/
def CallerSel (h : ℕ) : Prop :=
    (∃ z, h = 336 + 4374 * z ∧ SelGate (725554 + 9437184 * z)) ∨
    (∃ z, h = 18 + 4374 * z ∧ SelGate (1262386 + 301989888 * z)) ∨
    (∃ z, h = 1476 + 4374 * z ∧ SelGate (6370354 + 18874368 * z)) ∨
    (∃ z, h = 4174 + 4374 * z ∧ SelGate (36025138 + 37748736 * z)) ∨
    (∃ z, h = 550 + 4374 * z ∧ SelGate (37992754 + 301989888 * z)) ∨
    (∃ z, h = 668 + 4374 * z ∧ SelGate (46139698 + 301989888 * z)) ∨
    (∃ z, h = 3454 + 4374 * z ∧ SelGate (59622706 + 75497472 * z)) ∨
    (∃ z, h = 2976 + 4374 * z ∧ SelGate (102744370 + 150994944 * z)) ∨
    (∃ z, h = 3094 + 4374 * z ∧ SelGate (106817842 + 150994944 * z)) ∨
    (∃ z, h = 1376 + 4374 * z ∧ SelGate (190042930 + 603979776 * z)) ∨
    (∃ z, h = 1524 + 4374 * z ∧ SelGate (210479410 + 603979776 * z)) ∨
    (∃ z, h = 2322 + 4374 * z ∧ SelGate (320670514 + 603979776 * z)) ∨
    (∃ z, h = 1878 + 4374 * z ∧ SelGate (518722354 + 1207959552 * z))

/-- Successor fee: gate values repriced to 1, everything else stock. -/
noncomputable def fee' (b : ℕ) : ℕ := by
  classical
  exact if SelGate b then 1 else fee b

noncomputable abbrev weight : ℕ → ℕ :=
  Row314TariffBottom.weight Row314FootRank.high fee' ThreeRow224Closed.scale

noncomputable abbrev stock : ℕ → ℕ := Row314TwoFamilyIndependentFootprints.weight ThreeRow224Closed.scale

def Keep' (b : ℕ) : Prop := Keep b ∨ SelGate b

def Extra' (h : ℕ) : Prop :=
  (Row314BatchPointed.Extra h ∧ ¬ SelGate (parent h)) ∨ CallerSel h

theorem fee'_le (b : ℕ) : fee' b ≤ fee b := by
  classical
  unfold fee'
  split
  · exact Row314TwoFamilyPrice.positive _ _ _ _ _ b
  exact le_rfl

theorem fee'_eq {b : ℕ} (off : ¬ SelGate b) : fee' b = fee b := by
  classical
  simp [fee', off]

theorem fee'_gate {b : ℕ} (hit : SelGate b) : fee' b = 1 := by
  classical
  simp [fee', hit]

theorem gate_residue {b : ℕ} (hit : Gate13 b) : b % 2304 = 2098 ∧ b % 576 = 370 := by
  rcases hit with ⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩ <;> omega

theorem gate_not_raised {b : ℕ} (hit : Gate13 b) :
    ¬ Row314OwnThreeFourFive.Raised b := by
  rcases hit with ⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩ <;>
    (unfold Row314OwnThreeFourFive.Raised; omega)

theorem tariff : Row314TariffBottom.Protected Row314FootRank.high fee' := by
  have prior := Row314TwoFamilyPrice.protected_tariff
    Row314TwoFamilyIndependentFootprints.CheapSix Shield
    Row314LocalizedFootprints.LowDonors Row314TwoFamilyIndependentFootprints.Donors grade
  refine ⟨prior.positive, fun b => (fee'_le b).trans (prior.dominated b), ?_⟩
  intro b raised
  rw [fee'_eq (fun hit => gate_not_raised hit.1 raised)]
  exact prior.fixed b raised

theorem weight_le (b : ℕ) : weight b ≤ stock b := by
  by_cases active : Live b ∧ b % 288 = 82
  · simp only [weight, stock, Row314TwoFamilyIndependentFootprints.weight,
      Row314TwoFamilyPrice.weight, Row314TariffBottom.weight,
      ThreeRow314Price.at_open314 active.1 active.2]
    exact Nat.mul_le_mul_right _ (fee'_le b)
  · simp only [weight, stock, Row314TwoFamilyIndependentFootprints.weight,
      Row314TwoFamilyPrice.weight, Row314TariffBottom.weight,
      ThreeRow314Price.at_protected active]
    exact le_rfl

theorem weight_eq {b : ℕ} (off : ¬ SelGate b) : weight b = stock b := by
  by_cases active : Live b ∧ b % 288 = 82
  · simp only [weight, stock, Row314TwoFamilyIndependentFootprints.weight,
      Row314TwoFamilyPrice.weight, Row314TariffBottom.weight,
      ThreeRow314Price.at_open314 active.1 active.2, fee'_eq off]
  · simp only [weight, stock, Row314TwoFamilyIndependentFootprints.weight,
      Row314TwoFamilyPrice.weight, Row314TariffBottom.weight,
      ThreeRow314Price.at_protected active]

/-- Below at the successor weight implies Below at stock, at a buyer whose
    own price did not drop. -/
theorem below_stock {P : ℕ → Prop} {b : ℕ} (off : ¬ SelGate b)
    (below : Below weight P b) : Below stock P b := by
  intro c pc unit lt
  exact below c pc unit ((weight_le c).trans_lt (by rw [weight_eq off]; exact lt))


theorem gate_mem_336 (z : ℕ) (merged : OriginalPaidRayResidual.Merged (725554 + 9437184 * z)) : SelGate (725554 + 9437184 * z) := ⟨by unfold Gate13; aesop, merged⟩

theorem gate_mem_18 (z : ℕ) (merged : OriginalPaidRayResidual.Merged (1262386 + 301989888 * z)) : SelGate (1262386 + 301989888 * z) := ⟨by unfold Gate13; aesop, merged⟩

theorem gate_mem_1476 (z : ℕ) (merged : OriginalPaidRayResidual.Merged (6370354 + 18874368 * z)) : SelGate (6370354 + 18874368 * z) := ⟨by unfold Gate13; aesop, merged⟩

theorem gate_mem_4174 (z : ℕ) (merged : OriginalPaidRayResidual.Merged (36025138 + 37748736 * z)) : SelGate (36025138 + 37748736 * z) := ⟨by unfold Gate13; aesop, merged⟩

theorem gate_mem_550 (z : ℕ) (merged : OriginalPaidRayResidual.Merged (37992754 + 301989888 * z)) : SelGate (37992754 + 301989888 * z) := ⟨by unfold Gate13; aesop, merged⟩

theorem gate_mem_668 (z : ℕ) (merged : OriginalPaidRayResidual.Merged (46139698 + 301989888 * z)) : SelGate (46139698 + 301989888 * z) := ⟨by unfold Gate13; aesop, merged⟩

theorem gate_mem_3454 (z : ℕ) (merged : OriginalPaidRayResidual.Merged (59622706 + 75497472 * z)) : SelGate (59622706 + 75497472 * z) := ⟨by unfold Gate13; aesop, merged⟩

theorem gate_mem_2976 (z : ℕ) (merged : OriginalPaidRayResidual.Merged (102744370 + 150994944 * z)) : SelGate (102744370 + 150994944 * z) := ⟨by unfold Gate13; aesop, merged⟩

theorem gate_mem_3094 (z : ℕ) (merged : OriginalPaidRayResidual.Merged (106817842 + 150994944 * z)) : SelGate (106817842 + 150994944 * z) := ⟨by unfold Gate13; aesop, merged⟩

theorem gate_mem_1376 (z : ℕ) (merged : OriginalPaidRayResidual.Merged (190042930 + 603979776 * z)) : SelGate (190042930 + 603979776 * z) := ⟨by unfold Gate13; aesop, merged⟩

theorem gate_mem_1524 (z : ℕ) (merged : OriginalPaidRayResidual.Merged (210479410 + 603979776 * z)) : SelGate (210479410 + 603979776 * z) := ⟨by unfold Gate13; aesop, merged⟩

theorem gate_mem_2322 (z : ℕ) (merged : OriginalPaidRayResidual.Merged (320670514 + 603979776 * z)) : SelGate (320670514 + 603979776 * z) := ⟨by unfold Gate13; aesop, merged⟩

theorem gate_mem_1878 (z : ℕ) (merged : OriginalPaidRayResidual.Merged (518722354 + 1207959552 * z)) : SelGate (518722354 + 1207959552 * z) := ⟨by unfold Gate13; aesop, merged⟩


/-- Successor-rank cheap leaf: gate bought at price 1 by the new fee. -/
theorem successor_leaf {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {f : Form} {clock : ℕ} {gs : List Gate} (book : Row314CheapOne.Book f clock gs) (t : ℕ)
    (live : Live (value f t)) (below : Below weight P (value f t))
    (gates : ∀ g ∈ gs, SelGate (value g.form t)) :
    Q P (value f t) := by
  obtain ⟨⟨own,stride⟩,legal,allowed⟩ := book
  have br := mod_val f t _ _ own stride
  apply replay inv legal t
  intro g hg
  obtain ⟨safe,comp,flat,lo,small,slope⟩ := of_decide_eq_true (List.all_eq_true.mp allowed g hg)
  have gc := mod_val g.form t _ _ comp flat
  have gr : value g.form t % 288 = 82 := by omega
  have gl := ThreeRow224Price.live_of_cheap (safe_at safe t).1 (Or.inr gr)
  have caller_not_gate : ¬ SelGate (value f t) := by
    intro hit
    have r := (gate_residue hit.1).2
    omega
  have callerprice : low ≤ fee (value f t) := by
    show low ≤ Row314TwoFamilyPrice.price Row314TwoFamilyIndependentFootprints.CheapSix
      Shield Row314LocalizedFootprints.LowDonors
      Row314TwoFamilyIndependentFootprints.Donors grade (value f t)
    rw [Row314TwoFamilyPrice.off_six grade (by omega)]
    by_cases hit : Shield (value f t)
    · rw [Row314FlexiblePrice.at_low grade br hit]
    · rw [Row314FlexiblePrice.at_grade grade br hit]
      exact (Nat.le_mul_of_pos_right low (by decide : 0 < Row314CompSixRank.scale)).trans
        (Row314FootRank.factor_ge _)
  have size : value g.form t < low * value f t := by
    unfold value
    rw [Nat.mul_add, ←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right t slope)
  apply below _ (by omega) (by omega)
  show weight (value g.form t) < weight (value f t)
  simp only [weight, Row314TariffBottom.weight,
    ThreeRow314Price.at_open314 gl gr, ThreeRow314Price.at_open314 live (by omega),
    fee'_gate (gates g hg), fee'_eq caller_not_gate, Nat.one_mul]
  exact size.trans_le (Nat.mul_le_mul_right _ callerprice)


theorem ray336 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ)
    (merged : OriginalPaidRayResidual.Merged (725554 + 9437184 * z)) (live : Live (96850 + 1259712 * z)) (below : Below weight P (96850 + 1259712 * z)) :
    Q P (96850 + 1259712 * z) := by
  apply successor_leaf inv (f := ⟨96850, 1259712⟩) (clock := 6)
    (gs := [⟨⟨725554, 9437184⟩, 20, false⟩]) (by decide +kernel) z live below
  intro g hg
  simp only [List.mem_singleton] at hg
  subst hg
  exact gate_mem_336 z merged

theorem ray18 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ)
    (merged : OriginalPaidRayResidual.Merged (1262386 + 301989888 * z)) (live : Live (5266 + 1259712 * z)) (below : Below weight P (5266 + 1259712 * z)) :
    Q P (5266 + 1259712 * z) := by
  apply successor_leaf inv (f := ⟨5266, 1259712⟩) (clock := 6)
    (gs := [⟨⟨1262386, 301989888⟩, 25, false⟩]) (by decide +kernel) z live below
  intro g hg
  simp only [List.mem_singleton] at hg
  subst hg
  exact gate_mem_18 z merged

theorem ray1476 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ)
    (merged : OriginalPaidRayResidual.Merged (6370354 + 18874368 * z)) (live : Live (425170 + 1259712 * z)) (below : Below weight P (425170 + 1259712 * z)) :
    Q P (425170 + 1259712 * z) := by
  apply successor_leaf inv (f := ⟨425170, 1259712⟩) (clock := 6)
    (gs := [⟨⟨6370354, 18874368⟩, 21, false⟩]) (by decide +kernel) z live below
  intro g hg
  simp only [List.mem_singleton] at hg
  subst hg
  exact gate_mem_1476 z merged

theorem ray4174 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ)
    (merged : OriginalPaidRayResidual.Merged (36025138 + 37748736 * z)) (live : Live (1202194 + 1259712 * z)) (below : Below weight P (1202194 + 1259712 * z)) :
    Q P (1202194 + 1259712 * z) := by
  apply successor_leaf inv (f := ⟨1202194, 1259712⟩) (clock := 6)
    (gs := [⟨⟨36025138, 37748736⟩, 22, false⟩]) (by decide +kernel) z live below
  intro g hg
  simp only [List.mem_singleton] at hg
  subst hg
  exact gate_mem_4174 z merged

theorem ray550 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ)
    (merged : OriginalPaidRayResidual.Merged (37992754 + 301989888 * z)) (live : Live (158482 + 1259712 * z)) (below : Below weight P (158482 + 1259712 * z)) :
    Q P (158482 + 1259712 * z) := by
  apply successor_leaf inv (f := ⟨158482, 1259712⟩) (clock := 6)
    (gs := [⟨⟨37992754, 301989888⟩, 25, false⟩]) (by decide +kernel) z live below
  intro g hg
  simp only [List.mem_singleton] at hg
  subst hg
  exact gate_mem_550 z merged

theorem ray668 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ)
    (merged : OriginalPaidRayResidual.Merged (46139698 + 301989888 * z)) (live : Live (192466 + 1259712 * z)) (below : Below weight P (192466 + 1259712 * z)) :
    Q P (192466 + 1259712 * z) := by
  apply successor_leaf inv (f := ⟨192466, 1259712⟩) (clock := 6)
    (gs := [⟨⟨46139698, 301989888⟩, 25, false⟩]) (by decide +kernel) z live below
  intro g hg
  simp only [List.mem_singleton] at hg
  subst hg
  exact gate_mem_668 z merged

theorem ray3454 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ)
    (merged : OriginalPaidRayResidual.Merged (59622706 + 75497472 * z)) (live : Live (994834 + 1259712 * z)) (below : Below weight P (994834 + 1259712 * z)) :
    Q P (994834 + 1259712 * z) := by
  apply successor_leaf inv (f := ⟨994834, 1259712⟩) (clock := 6)
    (gs := [⟨⟨59622706, 75497472⟩, 23, false⟩]) (by decide +kernel) z live below
  intro g hg
  simp only [List.mem_singleton] at hg
  subst hg
  exact gate_mem_3454 z merged

theorem ray2976 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ)
    (merged : OriginalPaidRayResidual.Merged (102744370 + 150994944 * z)) (live : Live (857170 + 1259712 * z)) (below : Below weight P (857170 + 1259712 * z)) :
    Q P (857170 + 1259712 * z) := by
  apply successor_leaf inv (f := ⟨857170, 1259712⟩) (clock := 6)
    (gs := [⟨⟨102744370, 150994944⟩, 24, false⟩]) (by decide +kernel) z live below
  intro g hg
  simp only [List.mem_singleton] at hg
  subst hg
  exact gate_mem_2976 z merged

theorem ray3094 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ)
    (merged : OriginalPaidRayResidual.Merged (106817842 + 150994944 * z)) (live : Live (891154 + 1259712 * z)) (below : Below weight P (891154 + 1259712 * z)) :
    Q P (891154 + 1259712 * z) := by
  apply successor_leaf inv (f := ⟨891154, 1259712⟩) (clock := 6)
    (gs := [⟨⟨106817842, 150994944⟩, 24, false⟩]) (by decide +kernel) z live below
  intro g hg
  simp only [List.mem_singleton] at hg
  subst hg
  exact gate_mem_3094 z merged

theorem ray1376 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ)
    (merged : OriginalPaidRayResidual.Merged (190042930 + 603979776 * z)) (live : Live (396370 + 1259712 * z)) (below : Below weight P (396370 + 1259712 * z)) :
    Q P (396370 + 1259712 * z) := by
  apply successor_leaf inv (f := ⟨396370, 1259712⟩) (clock := 6)
    (gs := [⟨⟨190042930, 603979776⟩, 26, false⟩]) (by decide +kernel) z live below
  intro g hg
  simp only [List.mem_singleton] at hg
  subst hg
  exact gate_mem_1376 z merged

theorem ray1524 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ)
    (merged : OriginalPaidRayResidual.Merged (210479410 + 603979776 * z)) (live : Live (438994 + 1259712 * z)) (below : Below weight P (438994 + 1259712 * z)) :
    Q P (438994 + 1259712 * z) := by
  apply successor_leaf inv (f := ⟨438994, 1259712⟩) (clock := 6)
    (gs := [⟨⟨210479410, 603979776⟩, 26, false⟩]) (by decide +kernel) z live below
  intro g hg
  simp only [List.mem_singleton] at hg
  subst hg
  exact gate_mem_1524 z merged

theorem ray2322 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ)
    (merged : OriginalPaidRayResidual.Merged (320670514 + 603979776 * z)) (live : Live (668818 + 1259712 * z)) (below : Below weight P (668818 + 1259712 * z)) :
    Q P (668818 + 1259712 * z) := by
  apply successor_leaf inv (f := ⟨668818, 1259712⟩) (clock := 6)
    (gs := [⟨⟨320670514, 603979776⟩, 26, false⟩]) (by decide +kernel) z live below
  intro g hg
  simp only [List.mem_singleton] at hg
  subst hg
  exact gate_mem_2322 z merged

theorem ray1878 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ)
    (merged : OriginalPaidRayResidual.Merged (518722354 + 1207959552 * z)) (live : Live (540946 + 1259712 * z)) (below : Below weight P (540946 + 1259712 * z)) :
    Q P (540946 + 1259712 * z) := by
  apply successor_leaf inv (f := ⟨540946, 1259712⟩) (clock := 6)
    (gs := [⟨⟨518722354, 1207959552⟩, 27, false⟩]) (by decide +kernel) z live below
  intro g hg
  simp only [List.mem_singleton] at hg
  subst hg
  exact gate_mem_1878 z merged


theorem callerSel_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {h : ℕ} (hit : CallerSel h) (live : Live (parent h))
    (below : Below weight P (parent h)) : Q P (parent h) := by
  rcases hit with ⟨z,rfl,sel⟩|⟨z,rfl,sel⟩|⟨z,rfl,sel⟩|⟨z,rfl,sel⟩|⟨z,rfl,sel⟩|⟨z,rfl,sel⟩|⟨z,rfl,sel⟩|⟨z,rfl,sel⟩|⟨z,rfl,sel⟩|⟨z,rfl,sel⟩|⟨z,rfl,sel⟩|⟨z,rfl,sel⟩|⟨z,rfl,sel⟩ <;>
    simp only [parent] at live below ⊢ <;> ring_nf at live below ⊢ <;>
    simp only [Nat.mul_comm z 1259712] at live below ⊢
  · exact ray336 inv z sel.2 live below
  · exact ray18 inv z sel.2 live below
  · exact ray1476 inv z sel.2 live below
  · exact ray4174 inv z sel.2 live below
  · exact ray550 inv z sel.2 live below
  · exact ray668 inv z sel.2 live below
  · exact ray3454 inv z sel.2 live below
  · exact ray2976 inv z sel.2 live below
  · exact ray3094 inv z sel.2 live below
  · exact ray1376 inv z sel.2 live below
  · exact ray1524 inv z sel.2 live below
  · exact ray2322 inv z sel.2 live below
  · exact ray1878 inv z sel.2 live below

/-- Selected gate parents are Paid at the selective weight: Merged is
    weight-independent.  Hence they do not enter Sparse. -/
theorem sel_paid {h : ℕ} (hit : SelGate (parent h)) :
    Row314CommonRank.Paid weight h := Or.inl hit.2

/-- Gate parents are never Six: exact residue incompatibility. -/
theorem gate_not_six {h : ℕ} (hit : Gate13 (parent h)) :
    ¬ Row314CompSixCuts.Six h := by
  unfold parent at hit
  rcases hit with ⟨z,hz⟩|⟨z,hz⟩|⟨z,hz⟩|⟨z,hz⟩|⟨z,hz⟩|⟨z,hz⟩|⟨z,hz⟩|⟨z,hz⟩|⟨z,hz⟩|⟨z,hz⟩|⟨z,hz⟩|⟨z,hz⟩|⟨z,hz⟩ <;>
    · intro six
      rcases six with ⟨t,ht⟩|⟨t,ht⟩|⟨t,ht⟩|⟨t,ht⟩|⟨t,ht⟩|⟨t,ht⟩ <;> omega

theorem gate_parent_mod8 {h : ℕ} (hit : Gate13 (parent h)) : h % 8 = 7 := by
  unfold parent at hit
  rcases hit with ⟨z,hz⟩|⟨z,hz⟩|⟨z,hz⟩|⟨z,hz⟩|⟨z,hz⟩|⟨z,hz⟩|⟨z,hz⟩|⟨z,hz⟩|⟨z,hz⟩|⟨z,hz⟩|⟨z,hz⟩|⟨z,hz⟩|⟨z,hz⟩ <;> omega

theorem purchases {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314TariffBottom.Purchases weight Shield Keep' Extra' P := by
  have prior := extended_purchases inv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h six live below
    apply prior.six h six live
    apply below_stock _ below
    intro hit
    have r := gate_parent_mod8 hit.1
    omega
  · intro h even outside live below
    apply prior.one h even outside live
    apply below_stock _ below
    intro hit
    have r := gate_parent_mod8 hit.1
    omega
  · intro h five special outside live below
    have notkeep : ¬ Keep (parent h) := fun k => outside (Or.inl k)
    have notgate : ¬ SelGate (parent h) := fun k => outside (Or.inr k)
    exact prior.five h five special notkeep live (below_stock notgate below)
  · intro h tight six live below
    have notgate : ¬ SelGate (parent h) := fun hit => gate_not_six hit.1 six
    apply prior.legacy h _ six live (below_stock notgate below)
    rcases tight with ⟨even,shield⟩|⟨five,keep'⟩
    · exact Or.inl ⟨even,shield⟩
    · exact Or.inr ⟨five, keep'.elim id (fun hit => (notgate hit).elim)⟩
  · intro h hit live below
    rcases hit with ⟨old,notgate⟩|caller
    · exact prior.extra h old live (below_stock notgate below)
    · exact callerSel_paid inv caller live below

/-- Successor Sparse obligation: Collatz iff Sparse at the successor weight,
    with Keep' enlarged by gate parents and Extra' enlarged by Caller13
    (old Extra buyers at dropped-price parents excluded). -/
theorem open_steps_iff_sparse :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      Row314TariffBottom.Sparse weight Shield Keep' Extra' ReachesOne :=
  Row314TariffBottom.open_steps_iff_sparse (by decide +kernel) tariff (purchases invariant)

#print axioms successor_leaf
#print axioms purchases
#print axioms open_steps_iff_sparse
#print axioms sel_paid
#print axioms callerSel_paid
end CollatzConjecture.Row314FloorWindowSelective
