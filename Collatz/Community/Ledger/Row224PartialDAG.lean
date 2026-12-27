import Collatz.Community.Ledger.Row224HeightThreeMerged

/-! A partial order on a paired slice of 224 and 314. Only the selected
314 addresses are rebooked. Their exits are all old zeroes outside the
whole 224 entry class, independently of which subprogressions are used. -/
namespace CollatzConjecture.Row224PartialDAG
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates (Form Gate value endpoint upper Safe safe_at)
open ThreeFourLevelRank (Open budget)
open ThreeLevelFunctionRank (Levels W)
open MenuGateCertificates (Cls Leaf Other)
open private endpoints_labels from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private invariant raised from Collatz.Community.Ledger.Row224InsertedLevels

set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

def menu : List Cls := [⟨576,244,15552,11764⟩,⟨1152,1108,62208,18388⟩,
  ⟨2304,1684,20736,17812⟩,⟨9216,532,27648,18964⟩]

def B (k : ℕ) := 11764+15552*k
def C (k : ℕ) := 111538+147456*k

def Certified (k : ℕ) : Prop :=
  ∃ (a m j : ℕ) (gs : List Gate) (u : ℕ), k = a+m*u ∧
    (⟨111538,147456,a,m,j,gs⟩ : Leaf).Valid menu

def Entry (S : ℕ → Prop) (b : ℕ) := ∃ k, S k ∧ b = B k
def Helper (S : ℕ → Prop) (b : ℕ) := ∃ k, S k ∧ b = C k

theorem excluded (S : ℕ → Prop) : ¬Entry S 3700 ∧ ¬Helper S 1234 := by
  unfold Entry Helper B C
  constructor <;> rintro ⟨k,_,e⟩ <;> omega

private theorem safeC (k : ℕ) :
    ThreeCompanionSevenRank.Cheap7 (C k) ∧ ¬ThreeHeightSixGateCertificates.Height6 (C k) ∧
    C k % 9 = 1 :=
  safe_at (f := ⟨111538,147456⟩) (by decide +kernel) k

open Classical in
noncomputable def level (S : ℕ → Prop) (b : ℕ) : ℕ :=
  if Helper S b then 1 else if Entry S b then 2 else
  if Row224InsertedLevels.level b = 0 then 0 else 2 + Row224InsertedLevels.level b

theorem increase (S : ℕ → Prop) (b : ℕ) :
    level S b ≤ 2 + Row224InsertedLevels.level b := by
  unfold level
  split_ifs <;> omega

noncomputable def levels (S : ℕ → Prop) : Levels where
  top := 9
  lvl := level S
  le_top := fun b => (increase S b).trans
    (Nat.add_le_add_left (Row224InsertedLevels.levels.le_top b) 2)
  full := by
    intro b h
    have old : Row224InsertedLevels.level b = 7 := Row224InsertedLevels.levels.full b h
    have nh : ¬Helper S b := by
      rintro ⟨k,_,rfl⟩
      obtain ⟨cheap,six,_⟩ := safeC k
      exact h.elim (fun f => f cheap) six
    have ne : ¬Entry S b := by
      rintro ⟨k,_,rfl⟩
      have z := Row224InsertedLevels.height_three (c:=B k) (by unfold B; omega)
      omega
    rw [level, ite_eq_right nh, ite_eq_right ne, old]
    rfl

noncomputable abbrev weight (S : ℕ → Prop) := W (levels S) budget

theorem untouched {S : ℕ → Prop} {b : ℕ} (r : b%576=244) (ne : ¬Entry S b) :
    level S b = 0 := by
  have nh : ¬Helper S b := by rintro ⟨k,_,rfl⟩; unfold C at r; omega
  rw [level, ite_eq_right nh, ite_eq_right ne, Row224InsertedLevels.height_three r, ite_eq_left rfl]

theorem ground (S : ℕ → Prop) {c : ℕ} (h : Other menu c) : level S c = 0 := by
  simp [Other,menu,Cls.Has] at h
  have r : Row314LevelRemainder.Rest c := by unfold Row314LevelRemainder.Rest; omega
  have z : Row224InsertedLevels.level c = 0 := by
    rw [Row224InsertedLevels.bottom r]
    unfold Row224InsertedLevels.insert
    split_ifs <;> omega
  have nh : ¬Helper S c := by rintro ⟨k,_,e⟩; unfold C at e; omega
  have ne : ¬Entry S c := by rintro ⟨k,_,e⟩; unfold B at e; omega
  rw [level, ite_eq_right nh, ite_eq_right ne, z, ite_eq_left rfl]

theorem steps {S : ℕ → Prop} {k : ℕ} (hk : S k) :
    level S (B k) = 2 ∧ level S (C k) = 1 := by
  have nh : ¬Helper S (B k) := by rintro ⟨i,_,e⟩; unfold B C at e; omega
  constructor
  · rw [level, ite_eq_right nh, ite_eq_left (show Entry S (B k) from ⟨k,hk,rfl⟩)]
  · rw [level, ite_eq_left (show Helper S (C k) from ⟨k,hk,rfl⟩)]

theorem helper_pay {S P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {k : ℕ} (hk : S k) (ok : Certified k)
    (below : TriplingAgreementBelowWith (weight S) P (C k)) : Q P (C k) := by
  obtain ⟨a,m,j,gs,u,rfl,valid⟩ := ok
  apply Leaf.pays inv valid u
  intro c cheap six other pos unit size
  have lt : level S c < level S (C (a+m*u)) := by rw [ground S other, (steps hk).2]; decide
  exact ThreeLevelFunctionRank.buy (levels S) (b:=C (a+m*u)) (.inr (.inr (by unfold C; omega)))
    (by unfold C; omega) lt cheap six pos unit size below

private def left : Form := ⟨11764,15552⟩
private def right : Form := ⟨111538,147456⟩

theorem entry_pay {S P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {k : ℕ} (hk : S k)
    (below : TriplingAgreementBelowWith (weight S) P (B k)) : Q P (B k) := by
  have lt : level S (C k) < level S (B k) := by rw [(steps hk).1, (steps hk).2]; decide
  obtain ⟨cheap,six,unit⟩ := safeC k
  have pay : Q P (C k) := ThreeLevelFunctionRank.buy (levels S) (b:=B k)
    (.inl (by unfold B; omega)) (by unfold B; omega) lt cheap six
    (by unfold C; omega) unit (by unfold B C budget; omega) below
  obtain ⟨a,d⟩ := endpoints_labels inv (f:=left) (k:=k) (j:=6)
    (by decide +kernel) (by decide +kernel)
  obtain ⟨x,y⟩ := endpoints_labels inv (f:=right) (k:=k) (j:=14)
    (by decide +kernel) (by decide +kernel)
  rw [show endpoint left 6 = endpoint right 14 by decide +kernel] at a
  rw [show endpoint (upper left) 6 = endpoint (upper right) 14 by decide +kernel] at d
  exact a.trans (x.symm.trans (pay.trans (y.trans d.symm)))

private theorem positive {b : ℕ} (op : Open b) (paid : Row224InsertedLevels.Paid b) :
    Row224InsertedLevels.level b ≠ 0 := by
  rcases paid with old | add
  · rw [Row224InsertedLevels.level, ite_eq_right (raised op old)]
    omega
  · unfold Row224InsertedLevels.level Row224InsertedLevels.insert
    unfold Row224InsertedLevels.Added at add
    split_ifs <;> omega

def Paid (S : ℕ → Prop) (b : ℕ) := Row224HeightThreeMerged.Paid b ∨ Entry S b
def Rest (S : ℕ → Prop) (b : ℕ) := Row224HeightThreeMerged.Rest b ∧ ¬Entry S b

theorem pay {S P : ℕ → Prop} (ok : ∀ k, S k → Certified k)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (b : ℕ) (op : Open b)
    (paid : Paid S b) (below : TriplingAgreementBelowWith (weight S) P b) : Q P b := by
  classical
  by_cases ne : Entry S b
  · obtain ⟨k,hk,rfl⟩ := ne
    exact entry_pay inv hk below
  by_cases nh : Helper S b
  · obtain ⟨k,hk,rfl⟩ := nh
    exact helper_pay inv hk (ok k hk) below
  rcases paid.resolve_right ne with old | direct
  · apply Row224InsertedLevels.pay inv b op old
    refine Row224InsertedLevels.transport_below (L:=Row224InsertedLevels.levels)
      (M:=levels S) (d:=2) (increase S) ?_ below
    change level S b = 2 + Row224InsertedLevels.level b
    rw [level, ite_eq_right nh, ite_eq_right ne, ite_eq_right (positive op old)]
  · exact Row224HeightThreeMerged.direct_merged_pay inv direct

theorem rest_iff {S : ℕ → Prop} {b : ℕ} :
    (Open b ∧ ¬Paid S b) ↔ Rest S b := by
  rw [Paid, not_or, ← and_assoc, Row224HeightThreeMerged.rest_iff, Rest]

theorem open_steps_iff_rest {S : ℕ → Prop} (ok : ∀ k, S k → Certified k) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    (∀ b, Rest S b → TriplingAgreementBelowWith (weight S) ReachesOne b → Q ReachesOne b) := by
  rw [ThreeLevelFunctionRank.open_steps_iff_rest (levels S) budget (Paid S) (pay ok invariant)]
  exact ⟨fun f b r => f b (rest_iff.mpr r).1 (rest_iff.mpr r).2,
    fun f b op out => f b (rest_iff.mp ⟨op,out⟩)⟩

#print axioms helper_pay
#print axioms entry_pay
#print axioms open_steps_iff_rest
end CollatzConjecture.Row224PartialDAG
