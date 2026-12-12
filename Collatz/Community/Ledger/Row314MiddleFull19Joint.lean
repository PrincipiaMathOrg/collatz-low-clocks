import Collatz.Community.Ledger.Row314MiddleFull19Cut
import Collatz.Community.Ledger.MiddleCrossed27
import Collatz.Community.Ledger.Row314ShieldFloorCuts

/-! The cell-19 Middle-Kept progression `Original54Crossed.B 19 (1730890 + 3^16 k)` cut from the
newer reductions: `MiddleCrossed27.Remaining` / `.Frontier` (Middle weight, cells 26, 27, 29, 33
already removed) and the joint-rank `Row314ShieldFloor.Remaining'` and
`Row314ShieldFloorCuts` suite at `Row314ShieldFloor.joint L`.

The payments are `Row314MiddleFull19Cut.paid` / `paid_joint` (no premise).
Besides the exact `_iff` reductions we record, for every `k`:
* the caller is in the rank-independent explicit domain of each old obligation
  (Kept via a footprint image, Kept', h ≡ 7 mod 8, nonspecial, not Six, not Checked,
  not in cells 26/27/29/33);
* on `k ≡ 0 mod 3`, `k ≡ 7, 8 mod 9` the caller is already `Swapped` at both weights, so in
  the not-swapped frontiers and in the joint suite the new content is the parallel
  subclasses `k ≡ 1, 2, 4, 5 mod 9`. -/

namespace CollatzConjecture.Row314MiddleFull19Joint
open Original54Crossed (B)
open Original54CrossedRank (Swapped)
open ThreeLowPairRank (Q)
open Row314MiddleFull19 (b b_eq)
open Row314MiddleFull19Cut (Covered19 floor19)
open Row314MiddleFootprints (Kept weight)
open Row314TwoFamilyIndependentFootprints (Shield Checked)
open Row314TariffBottom (parent Goal Sparse)
open Row314ShieldFloor (joint Kept')
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
open private image_kept from Collatz.Community.Ledger.CrossedKept2533
open private cheap_even splice_even from Collatz.Community.Ledger.Row314LocalizedFootprints
open private interior_even from Collatz.Community.Ledger.Row314FlexibleCriterion

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 2048

/-! ## Generic cut lemma for `Row314TariffBottom.Sparse` -/

theorem sparse_cut_iff {W : ℕ → ℕ} {F K Extra Cut P : ℕ → Prop}
    (remove : ∀ h, Cut h → Goal W P h) :
    Sparse W F K Extra P ↔ Sparse W F K (fun h => Extra h ∨ Cut h) P := by
  constructor
  · intro old h tight sp six np nex
    exact old h tight sp six np (fun e => nex (Or.inl e))
  · intro new h tight sp six np nex
    by_cases hit : Cut h
    · exact remove h hit
    exact new h tight sp six np (fun e => e.elim nex hit)

/-- The cut, stated on the index `h` of the caller `82 + 288 h`. -/
def Cut19 (h : ℕ) : Prop := Covered19 (parent h)

theorem goal_joint {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    ∀ h, Cut19 h → Goal (joint L) P h := by
  rintro h ⟨k,eq⟩ below
  have e2 : 82 + 288*h = B 19 (1730890 + 43046721*k) := eq
  change TriplingAgreementBelowWith (joint L) P (82 + 288*h) at below
  change Q P (82 + 288*h)
  rw [e2] at below ⊢
  exact Row314MiddleFull19Cut.paid_joint inv L k below

/-! ## (2) Joint rank `Row314ShieldFloor.joint L` -/

/-- `Row314ShieldFloor.Remaining'` with cell 19 removed. -/
abbrev Remaining' (L : ℕ) (P : ℕ → Prop) :=
  Sparse (joint L) Shield Kept' (fun h => Checked h ∨ Cut19 h) P

theorem remaining'_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Row314ShieldFloor.Remaining' L P ↔ Remaining' L P :=
  sparse_cut_iff (goal_joint inv L)

theorem open_steps_iff_remaining' {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining' L ReachesOne :=
  (Row314ShieldFloor.open_steps_iff_remaining' big).trans (remaining'_iff invariant L)

/-- The newest joint suite (`Row314ShieldFloorCuts.open_steps_iff_suite`) with cell 19 removed. -/
abbrev SuiteRemaining (L : ℕ) (P : ℕ → Prop) :=
  Sparse (joint L) Shield Kept' (fun h => Row314ShieldFloorCuts.Suite L h ∨ Cut19 h) P

theorem suite_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Sparse (joint L) Shield Kept' (Row314ShieldFloorCuts.Suite L) P ↔ SuiteRemaining L P :=
  sparse_cut_iff (goal_joint inv L)

theorem open_steps_iff_suite {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ SuiteRemaining L ReachesOne :=
  (Row314ShieldFloorCuts.open_steps_iff_suite big).trans (suite_iff invariant L)

/-! ## (1) Middle weight: `MiddleCrossed27` (cells 26, 27, 29, 33 removed) -/

def Cut27 (c : ℕ) : Prop := MiddleCrossed27.Whole c ∨ Covered19 c

abbrev Remaining (L : ℕ) (P : ℕ → Prop) := MiddleCrossed27.WithCut Cut27 L P

abbrev Frontier (L : ℕ) (P : ℕ → Prop) :=
  Row314CrossedCallbackReduction.SparseCallbackNotSwapped (weight L) Shield
    (MiddleCrossed27.Rest Cut27) Row314CompSixCuts.Six Checked P

theorem remaining_three_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    MiddleCrossedThree.Remaining L P ↔ Remaining L P := by
  apply MiddleCrossed27.cut_iff (cut:=Cut27)
  rintro _ (⟨q,rfl⟩ | ⟨k,rfl⟩)
  · exact MiddleCrossed27.paid inv L q
  · exact Row314MiddleFull19Cut.paid inv L k

/-- Exact: the cell-27 reduction is equivalent to the one with cell 19 also removed. -/
theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    MiddleCrossed27.Remaining L P ↔ Remaining L P :=
  (MiddleCrossed27.remaining_iff inv L).symm.trans (remaining_three_iff inv L)

theorem frontier_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    MiddleCrossed27.Frontier L P ↔ Frontier L P := by
  constructor
  · intro old h mask sp six np ch ns below
    refine old h ?_ sp six np ch ns below
    rcases mask with one | ⟨five,rest,cut⟩
    · exact .inl one
    exact .inr ⟨five,rest,fun w => cut (.inl w)⟩
  · intro new h mask sp six np ch ns below
    by_cases hit : Covered19 (82 + 288*h)
    · obtain ⟨k,eq⟩ := hit
      rw [eq] at below ⊢
      exact Row314MiddleFull19Cut.paid inv L k below
    refine new h ?_ sp six np ch ns below
    rcases mask with one | ⟨five,rest,w⟩
    · exact .inl one
    exact .inr ⟨five,rest,fun c => c.elim w hit⟩

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne :=
  (MiddleCrossedThree.open_steps_iff_remaining big).trans (remaining_three_iff invariant L)

theorem open_steps_iff_frontier {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Frontier L ReachesOne :=
  (MiddleCrossed27.open_steps_iff_frontier big).trans (frontier_iff invariant L)

/-! ## Non-vacuity: every caller of the class is in the explicit domain of the old obligations -/

/-- The index of the cell-19 caller. -/
def idx (k : ℕ) : ℕ := 237891763967520815 + 5916296284641165312*k

theorem parent_idx (k : ℕ) : parent (idx k) = b k := by
  unfold parent idx b; ring

theorem idx_seven (k : ℕ) : idx k % 8 = 7 := by unfold idx; omega

/-- The 4775 image of every caller is a companion footprint (gate `⟨45981473842, 29386561536⟩`
of `b19683_11115`). -/
theorem image19 (k : ℕ) : Row314StratifiedPrice.Image Row314FootRank.Foot (b k) := by
  refine ⟨137668844888611 + 3423782572130304*k, ?_, ?_⟩
  · change 68512828022645994802 + 1703893329976655609856*k =
      82+288*(1007+1728*(137668844888611 + 3423782572130304*k))
    ring
  · refine ⟨_,Row314FootRank.CompanionBook.of19683_11115,⟨⟨45981473842,29386561536⟩,11,true⟩,?_,?_⟩
    · simp [Row314FootRank.b19683_11115]
    · change (82+288*(4775+8192*(137668844888611 + 3423782572130304*k)))%29386561536 =
        45981473842%29386561536
      rw [show 82+288*(4775+8192*(137668844888611 + 3423782572130304*k)) =
              45981473842+29386561536*(11052724036+274877906944*k) by ring]
      exact Nat.add_mul_mod_self_left _ _ _

theorem kept19 (k : ℕ) : Kept (b k) := image_kept (image19 k)

theorem kept19' (k : ℕ) : Kept' (b k) := Row314MiddleFull19.kept_joint (kept19 k)

theorem not_whole (k : ℕ) : ¬MiddleCrossed27.Whole (b k) := by
  rintro ⟨q,eq⟩
  change 68512828022645994802 + 1703893329976655609856*k = 5110131764530 + 9895604649984*q at eq
  omega

theorem not_covered (k : ℕ) : ¬MiddleCrossedThree.Covered (b k) := by
  rintro ⟨v,q,(rfl|rfl|rfl),eq⟩
  · change 68512828022645994802 + 1703893329976655609856*k = 3787610604850 + 4947802324992*q at eq
    omega
  · change 68512828022645994802 + 1703893329976655609856*k = 4672295750962 + 19791209299968*q at eq
    omega
  · change 68512828022645994802 + 1703893329976655609856*k = 152817770515762 + 316659348799488*q at eq
    omega

theorem not_checked (k : ℕ) : ¬Checked (idx k) := by
  have odd : idx k % 2 = 1 := by unfold idx; omega
  rintro (cheap | splice | inside | ⟨v,shape,found⟩)
  · have even := cheap_even cheap
    omega
  · have even := splice_even splice
    omega
  · have even := interior_even inside
    omega
  unfold idx at shape
  have residue : v % 17179869184 = 29736470495940101 % 17179869184 := by omega
  rcases found with (direct|more)|virtual
  · cases direct <;> omega
  · cases more <;> omega
  · cases virtual <;> omega

theorem guards (k : ℕ) : idx k % 32768 ≠ 20871 ∧ ¬Row314CompSixCuts.Six (idx k) := by
  refine ⟨by unfold idx; omega, ?_⟩
  rintro ⟨w,a|a|a|a|a|a⟩ <;> (unfold idx at a; omega)

/-- Every caller lies in the explicit domain of the joint obligation (`Row314ShieldFloor.Explicit'`). -/
theorem explicit' (k : ℕ) : Row314ShieldFloor.Explicit' (idx k) := by
  refine ⟨.inr ⟨idx_seven k, ?_⟩, (guards k).1, (guards k).2, not_checked k⟩
  rw [parent_idx]; exact kept19' k

/-- Every caller lies in the explicit mask of `MiddleCrossed27.Remaining` (Middle weight). -/
theorem in_middle27 (k : ℕ) :
    ((idx k % 2 = 0 ∧ Shield (parent (idx k))) ∨
      (idx k % 8 = 7 ∧ MiddleCrossed27.Rest MiddleCrossed27.Whole (parent (idx k)))) ∧
    idx k % 32768 ≠ 20871 ∧ ¬Row314CompSixCuts.Six (idx k) ∧ ¬Checked (idx k) := by
  refine ⟨.inr ⟨idx_seven k, ?_⟩, (guards k).1, (guards k).2, not_checked k⟩
  rw [parent_idx]
  exact ⟨⟨kept19 k, not_covered k⟩, not_whole k⟩

/-! ## Overlap: the crossed subclasses were already `Swapped` -/

theorem swapped_crossed (L k : ℕ) (hk : k % 3 = 0 ∨ k % 9 = 7 ∨ k % 9 = 8) :
    Swapped (weight L) (b k) ∧ Swapped (joint L) (b k) := by
  rcases hk with h | h | h
  · obtain ⟨m, rfl⟩ : ∃ m, k = 0 + 3*m := ⟨k/3, by omega⟩
    obtain ⟨cm, cj⟩ := Row314MiddleFull19.cheaper L (0 + 3*m) (Row314MiddleFull19.X0.one _)
      (Row314MiddleFull19.X0.shieldr0 m) (floor19 _) (Row314MiddleFull19.X0.size _)
    obtain ⟨up, low⟩ := Row314MiddleFull19.X0.contacts (0 + 3*m)
    have dp : 0 < Row314MiddleFull19.X0.d (0 + 3*m) := by unfold Row314MiddleFull19.X0.d; omega
    have dr : Row314MiddleFull19.X0.d (0 + 3*m) % 9 = 1 := by unfold Row314MiddleFull19.X0.d; omega
    exact ⟨⟨_, 17, 71, 39, 93, dp, dr, cm, up, low⟩, ⟨_, 17, 71, 39, 93, dp, dr, cj, up, low⟩⟩
  · obtain ⟨m, rfl⟩ : ∃ m, k = 7 + 9*m := ⟨k/9, by omega⟩
    obtain ⟨cm, cj⟩ := Row314MiddleFull19.cheaper L (7 + 9*m) (Row314MiddleFull19.X7.one _)
      (Row314MiddleFull19.X7.shieldr7 m) (floor19 _) (Row314MiddleFull19.X7.size _)
    obtain ⟨up, low⟩ := Row314MiddleFull19.X7.contacts (7 + 9*m)
    have dp : 0 < Row314MiddleFull19.X7.d (7 + 9*m) := by unfold Row314MiddleFull19.X7.d; omega
    have dr : Row314MiddleFull19.X7.d (7 + 9*m) % 9 = 1 := by unfold Row314MiddleFull19.X7.d; omega
    exact ⟨⟨_, 32, 66, 42, 76, dp, dr, cm, up, low⟩, ⟨_, 32, 66, 42, 76, dp, dr, cj, up, low⟩⟩
  · obtain ⟨m, rfl⟩ : ∃ m, k = 8 + 9*m := ⟨k/9, by omega⟩
    obtain ⟨cm, cj⟩ := Row314MiddleFull19.cheaper L (8 + 9*m) (Row314MiddleFull19.X8.one _)
      (Row314MiddleFull19.X8.shieldr8 m) (floor19 _) (Row314MiddleFull19.X8.size _)
    obtain ⟨up, low⟩ := Row314MiddleFull19.X8.contacts (8 + 9*m)
    have dp : 0 < Row314MiddleFull19.X8.d (8 + 9*m) := by unfold Row314MiddleFull19.X8.d; omega
    have dr : Row314MiddleFull19.X8.d (8 + 9*m) % 9 = 1 := by unfold Row314MiddleFull19.X8.d; omega
    exact ⟨⟨_, 32, 72, 42, 82, dp, dr, cm, up, low⟩, ⟨_, 32, 72, 42, 82, dp, dr, cj, up, low⟩⟩

#print axioms sparse_cut_iff
#print axioms remaining'_iff
#print axioms open_steps_iff_remaining'
#print axioms suite_iff
#print axioms open_steps_iff_suite
#print axioms remaining_iff
#print axioms frontier_iff
#print axioms open_steps_iff_remaining
#print axioms open_steps_iff_frontier
#print axioms kept19'
#print axioms explicit'
#print axioms in_middle27
#print axioms swapped_crossed
end CollatzConjecture.Row314MiddleFull19Joint
