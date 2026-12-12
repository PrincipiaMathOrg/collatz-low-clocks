import Collatz.Community.Ledger.Row314MiddleFull19
import Collatz.Community.Ledger.MiddleCrossedThree

/-! The cell-19 Middle-Kept progression `Original54Crossed.B 19 (1730890 + 3^16 k)` is never in
`Floor`, so `Row314MiddleFull19` pays it for every `k`. Removing it from the companion-five
callback of `MiddleCrossedThree.Remaining` (cells 26, 29, 33 already removed) leaves an exact
smaller obligation with the same weight, height-one branch and cuts. -/

namespace CollatzConjecture.Row314MiddleFull19Cut
open Original54Crossed (B)
open Row314StratifiedPrice (Floor)
open Row314LocalizedFootprints (LowDonors lowDonors_subset)
open ThreeHeightSixGateCertificates (Form)
open RebookedCrossedCuts (separated excludes)
open Row314MiddleFootprints (Kept weight)
open Row314TwoFamilyIndependentFootprints (Shield Checked)
open ThreeLowPairRank (Q)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option maxHeartbeats 0
set_option maxRecDepth 30000

/-- The class ray and its `4775` image ray. -/
private inductive Ray : ℕ → Prop where
  | first (k : ℕ) : Ray (68512828022645994802 + 1703893329976655609856*k)
  | image (k : ℕ) : Ray (324801555070321753138 + 8077716527296737705984*k)

private def test (f : Form) := decide (
  separated 68512828022645994802 1703893329976655609856 f.constant f.slope ∧
  separated 324801555070321753138 8077716527296737705984 f.constant f.slope)

private theorem miss {f : Form} (ok : test f = true) {b : ℕ} (mem : Ray b) :
    b % f.slope ≠ f.constant % f.slope := by
  obtain ⟨x,y⟩ := of_decide_eq_true ok
  cases mem with
  | first k => exact excludes x k
  | image k => exact excludes y k

private theorem cheapTest {gs} (known : Row314JointCheap.Known gs) :
    gs.all (fun g => test g.form) = true := by
  cases known <;> decide +kernel

private theorem interiorTest {rs} (path : Row314JointInterior.PathData rs) :
    rs.all (fun r => test r.gate.form) = true := by
  cases path <;> decide +kernel

private theorem offLow {b : ℕ} (mem : Ray b) : ¬ LowDonors b := by
  intro low
  rcases lowDonors_subset low with ⟨gs,known,g,hg,hit⟩ | ⟨rs,path,r,hr,hit⟩
  · exact miss (List.all_eq_true.mp (cheapTest known) g hg) mem hit
  · exact miss (List.all_eq_true.mp (interiorTest path) r hr) mem hit

theorem floor19 (k : ℕ) : ¬ Floor LowDonors (Row314MiddleFull19.b k) := by
  rintro (low | ⟨t,eq,_⟩ | ⟨t,eq,low⟩)
  · exact offLow (.first k) low
  · change 68512828022645994802 + 1703893329976655609856*k = 82+288*(127+288*t) at eq
    omega
  · change 68512828022645994802 + 1703893329976655609856*k = 82+288*(1007+1728*t) at eq
    have image : 82+288*(4775+8192*t) = 324801555070321753138 + 8077716527296737705984*k := by
      omega
    change LowDonors (82+288*(4775+8192*t)) at low
    rw [image] at low
    exact offLow (.image k) low

theorem floorB (k : ℕ) : ¬ Floor LowDonors (B 19 (1730890 + 43046721*k)) := by
  rw [← Row314MiddleFull19.b_eq]; exact floor19 k

/-- Every caller of the cell-19 class is paid at `Row314MiddleFootprints.weight L`, no premise. -/
theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L k : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (B 19 (1730890 + 43046721*k))) :
    Q P (B 19 (1730890 + 43046721*k)) :=
  Row314MiddleFull19.full19 inv L k (floorB k) below

/-- The same at `Row314ShieldFloor.joint L`. -/
theorem paid_joint {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L k : ℕ)
    (below : TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P (B 19 (1730890 + 43046721*k))) :
    Q P (B 19 (1730890 + 43046721*k)) :=
  Row314MiddleFull19.full19_joint inv L k (floorB k) below

def Covered19 (b : ℕ) : Prop := ∃ k, b = B 19 (1730890 + 43046721*k)
def Rest (b : ℕ) : Prop := Kept b ∧ ¬MiddleCrossedThree.Covered b ∧ ¬Covered19 b

/-- The guarded height-one branch and all previous cuts are unchanged. -/
abbrev Remaining (L : ℕ) (P : ℕ → Prop) :=
  Row314CrossedCallbackReduction.SparseCallback (weight L) Shield Rest Row314CompSixCuts.Six Checked P

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    MiddleCrossedThree.Remaining L P ↔ Remaining L P := by
  constructor
  · intro old h mask
    apply old h
    rcases mask with one | ⟨five,kept,c3,_⟩
    · exact .inl one
    exact .inr ⟨five,kept,c3⟩
  · intro rest h mask sp six old checked below
    by_cases hit : Covered19 (Row314TariffBottom.parent h)
    · obtain ⟨k,eq⟩ := hit
      have e2 : 82 + 288*h = B 19 (1730890 + 43046721*k) := eq
      rw [e2] at below ⊢
      exact paid inv L k below
    refine rest h ?_ sp six old checked below
    rcases mask with one | ⟨five,kept,c3⟩
    · exact .inl one
    exact .inr ⟨five,kept,c3,hit⟩

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne :=
  (MiddleCrossedThree.open_steps_iff_remaining big).trans (remaining_iff invariant L)

#print axioms floor19
#print axioms paid
#print axioms paid_joint
#print axioms remaining_iff
#print axioms open_steps_iff_remaining
end CollatzConjecture.Row314MiddleFull19Cut
