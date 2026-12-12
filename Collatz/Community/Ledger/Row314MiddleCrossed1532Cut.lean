import Collatz.Community.Ledger.MiddleCrossed27
import Collatz.Community.Ledger.Row314MiddleFull19Cut
import Collatz.Community.Ledger.Row314MiddleCrossed1532Paid

/-! Crossed cells 15 and 32 at the Middle weight. The whole cells are never in `Floor`
(gcd separation from every `Known` / `PathData` gate list), so the own-one helper
certificates of the class modules pay, for every parameter, the Middle-Kept classes
`B 32 q` with `q mod 3^20` in {1704207603, 2091628092, 2866469070}, `B 15 q` with
`q ≡ 818507403149 mod 2^8 3^20`, and the subclasses `B 15 (223429532045 + 2^8 3^20 k)`
with `k ≢ 1 mod 3` and `B 32 (48768888 + 3^17 k)` with `k ≡ 2 mod 3`.
One cut on `MiddleCrossedThree.Remaining` also carries the whole cell 27
(`MiddleCrossed27.paid`) and the cell-19 class (`Row314MiddleFull19Cut.paid`). -/

namespace CollatzConjecture.Row314MiddleCrossed1532Cut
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

private inductive Ray15 : ℕ → Prop where
  | caller (q : ℕ) : Ray15 (27154738 + 37748736*q)

private def test15 (f : Form) := decide (separated 27154738 37748736 f.constant f.slope)

private theorem miss15 {f : Form} (ok : test15 f = true) {b : ℕ} (mem : Ray15 b) :
    b % f.slope ≠ f.constant % f.slope := by
  have x := of_decide_eq_true ok
  cases mem with
  | caller q => exact excludes x q

private theorem cheapTest15 {gs} (known : Row314JointCheap.Known gs) :
    gs.all (fun g => test15 g.form) = true := by
  cases known <;> decide +kernel

private theorem interiorTest15 {rs} (path : Row314JointInterior.PathData rs) :
    rs.all (fun r => test15 r.gate.form) = true := by
  cases path <;> decide +kernel

private theorem offLow15 {b : ℕ} (mem : Ray15 b) : ¬ LowDonors b := by
  intro low
  rcases lowDonors_subset low with ⟨gs,known,g,hg,hit⟩ | ⟨rs,path,r,hr,hit⟩
  · exact miss15 (List.all_eq_true.mp (cheapTest15 known) g hg) mem hit
  · exact miss15 (List.all_eq_true.mp (interiorTest15 path) r hr) mem hit

/-- No caller of crossed cell 15 is in `Floor LowDonors`. -/
theorem floor15 (q : ℕ) : ¬ Floor LowDonors (B 15 q) := by
  rintro (low | ⟨t,eq,_⟩ | ⟨t,eq,_⟩)
  · exact offLow15 (.caller q) low
  · change 27154738 + 37748736*q = 82+288*(127+288*t) at eq
    omega
  · change 27154738 + 37748736*q = 82+288*(1007+1728*t) at eq
    omega

private inductive Ray32 : ℕ → Prop where
  | caller (q : ℕ) : Ray32 (117780056455474 + 158329674399744*q)

private def test32 (f : Form) := decide (separated 117780056455474 158329674399744 f.constant f.slope)

private theorem miss32 {f : Form} (ok : test32 f = true) {b : ℕ} (mem : Ray32 b) :
    b % f.slope ≠ f.constant % f.slope := by
  have x := of_decide_eq_true ok
  cases mem with
  | caller q => exact excludes x q

private theorem cheapTest32 {gs} (known : Row314JointCheap.Known gs) :
    gs.all (fun g => test32 g.form) = true := by
  cases known <;> decide +kernel

private theorem interiorTest32 {rs} (path : Row314JointInterior.PathData rs) :
    rs.all (fun r => test32 r.gate.form) = true := by
  cases path <;> decide +kernel

private theorem offLow32 {b : ℕ} (mem : Ray32 b) : ¬ LowDonors b := by
  intro low
  rcases lowDonors_subset low with ⟨gs,known,g,hg,hit⟩ | ⟨rs,path,r,hr,hit⟩
  · exact miss32 (List.all_eq_true.mp (cheapTest32 known) g hg) mem hit
  · exact miss32 (List.all_eq_true.mp (interiorTest32 path) r hr) mem hit

/-- No caller of crossed cell 32 is in `Floor LowDonors`. -/
theorem floor32 (q : ℕ) : ¬ Floor LowDonors (B 32 q) := by
  rintro (low | ⟨t,eq,_⟩ | ⟨t,eq,_⟩)
  · exact offLow32 (.caller q) low
  · change 117780056455474 + 158329674399744*q = 82+288*(127+288*t) at eq
    omega
  · change 117780056455474 + 158329674399744*q = 82+288*(1007+1728*t) at eq
    omega

theorem pay_32B {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L q : ℕ)
    (hq : q % 3486784401 = 1704207603)
    (below : TriplingAgreementBelowWith (weight L) P (B 32 q)) : Q P (B 32 q) := by
  obtain ⟨k, rfl⟩ : ∃ k, q = 1704207603 + 3486784401*k := ⟨q/3486784401, by omega⟩
  have hk : Row314MiddleFull32B.Covered k := by unfold Row314MiddleFull32B.Covered; omega
  rw [← Row314MiddleFull32B.b_eq] at below ⊢
  exact (Row314MiddleFull32B.paid_cov inv L k hk (by rw [Row314MiddleFull32B.b_eq]; exact floor32 _)).1 below

theorem pay_32C {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L q : ℕ)
    (hq : q % 3486784401 = 2091628092)
    (below : TriplingAgreementBelowWith (weight L) P (B 32 q)) : Q P (B 32 q) := by
  obtain ⟨k, rfl⟩ : ∃ k, q = 2091628092 + 3486784401*k := ⟨q/3486784401, by omega⟩
  have hk : Row314MiddleFull32C.Covered k := by unfold Row314MiddleFull32C.Covered; omega
  rw [← Row314MiddleFull32C.b_eq] at below ⊢
  exact (Row314MiddleFull32C.paid_cov inv L k hk (by rw [Row314MiddleFull32C.b_eq]; exact floor32 _)).1 below

theorem pay_32D {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L q : ℕ)
    (hq : q % 3486784401 = 2866469070)
    (below : TriplingAgreementBelowWith (weight L) P (B 32 q)) : Q P (B 32 q) := by
  obtain ⟨k, rfl⟩ : ∃ k, q = 2866469070 + 3486784401*k := ⟨q/3486784401, by omega⟩
  have hk : Row314MiddleFull32D.Covered k := by unfold Row314MiddleFull32D.Covered; omega
  rw [← Row314MiddleFull32D.b_eq] at below ⊢
  exact (Row314MiddleFull32D.paid_cov inv L k hk (by rw [Row314MiddleFull32D.b_eq]; exact floor32 _)).1 below

theorem pay_15D {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L q : ℕ)
    (hq : q % 892616806656 = 818507403149)
    (below : TriplingAgreementBelowWith (weight L) P (B 15 q)) : Q P (B 15 q) := by
  obtain ⟨k, rfl⟩ : ∃ k, q = 818507403149 + 892616806656*k := ⟨q/892616806656, by omega⟩
  have hk : Row314MiddleFull15D.Covered k := by unfold Row314MiddleFull15D.Covered; omega
  rw [← Row314MiddleFull15D.b_eq] at below ⊢
  exact (Row314MiddleFull15D.paid_cov inv L k hk (by rw [Row314MiddleFull15D.b_eq]; exact floor15 _)).1 below

theorem pay_15B {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L q : ℕ)
    (hq : q % 2677850419968 = 223429532045 ∨ q % 2677850419968 = 2008663145357)
    (below : TriplingAgreementBelowWith (weight L) P (B 15 q)) : Q P (B 15 q) := by
  obtain ⟨k, rfl⟩ : ∃ k, q = 223429532045 + 892616806656*k := ⟨q/892616806656, by omega⟩
  have hk : Row314MiddleFull15B.Covered k := by unfold Row314MiddleFull15B.Covered; omega
  rw [← Row314MiddleFull15B.b_eq] at below ⊢
  exact (Row314MiddleFull15B.paid_cov inv L k hk (by rw [Row314MiddleFull15B.b_eq]; exact floor15 _)).1 below

theorem pay_32A {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L q : ℕ)
    (hq : q % 387420489 = 307049214)
    (below : TriplingAgreementBelowWith (weight L) P (B 32 q)) : Q P (B 32 q) := by
  obtain ⟨k, rfl⟩ : ∃ k, q = 48768888 + 129140163*k := ⟨q/129140163, by omega⟩
  have hk : Row314MiddleFull32A.Covered k := by unfold Row314MiddleFull32A.Covered; omega
  rw [← Row314MiddleFull32A.b_eq] at below ⊢
  exact (Row314MiddleFull32A.paid_cov inv L k hk (by rw [Row314MiddleFull32A.b_eq]; exact floor32 _)).1 below

/-- The new cut: the whole cell 27, the cell-19 class, and the cell-15 / cell-32 classes above. -/
def Cut (b : ℕ) : Prop :=
  MiddleCrossed27.Whole b ∨ Row314MiddleFull19Cut.Covered19 b ∨
  (∃ q, b = B 32 q ∧ (q % 3486784401 = 1704207603 ∨ q % 3486784401 = 2091628092 ∨
      q % 3486784401 = 2866469070 ∨ q % 387420489 = 307049214)) ∨
  (∃ q, b = B 15 q ∧ (q % 892616806656 = 818507403149 ∨ q % 2677850419968 = 223429532045 ∨
      q % 2677850419968 = 2008663145357))

theorem cut_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    ∀ b, Cut b → TriplingAgreementBelowWith (weight L) P b → Q P b := by
  rintro _ (⟨q,rfl⟩ | ⟨k,rfl⟩ | ⟨q,rfl,h|h|h|h⟩ | ⟨q,rfl,h|h|h⟩) below
  · exact MiddleCrossed27.paid inv L q below
  · exact Row314MiddleFull19Cut.paid inv L k below
  · exact pay_32B inv L q h below
  · exact pay_32C inv L q h below
  · exact pay_32D inv L q h below
  · exact pay_32A inv L q h below
  · exact pay_15D inv L q h below
  · exact pay_15B inv L q (Or.inl h) below
  · exact pay_15B inv L q (Or.inr h) below

/-- The successor residual: `MiddleCrossedThree.Remaining` with the cut removed from the
companion-five Kept mask; same weight, height-one branch and other guards. -/
abbrev Remaining := MiddleCrossed27.WithCut Cut

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    MiddleCrossedThree.Remaining L P ↔ Remaining L P :=
  MiddleCrossed27.cut_iff L (cut_paid inv L)

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne :=
  (MiddleCrossedThree.open_steps_iff_remaining big).trans (remaining_iff invariant L)

#print axioms floor15
#print axioms floor32
#print axioms cut_paid
#print axioms remaining_iff
#print axioms open_steps_iff_remaining
end CollatzConjecture.Row314MiddleCrossed1532Cut
