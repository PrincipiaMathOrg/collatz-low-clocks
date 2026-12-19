import Collatz.Community.Ledger.PureBelowQuarterOuterTrits
import Collatz.Community.Ledger.PureEvenRow303Price

namespace CollatzConjecture.PureBelowQuarterCatalogue
open Function Zero81RankPurchases PureEvenRow303Price Original54HeightOneBook TriplingNineStackedThree
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
open private power_phase from Collatz.Community.Ledger.PureBelowQuarterZeroPrefix
open private upper_affine affine_mod labels_contact from Collatz.Community.Ledger.PureBelowQuarterOuterTrits

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

structure Entry where
  first : ℕ
  period : ℕ
  b : ℕ
  db : ℕ
  c : ℕ
  dc : ℕ
  lower : ℕ
  lowerParent : ℕ
  upper : ℕ
  upperParent : ℕ
  crossed : Bool
  tariffPeriod : ℕ

def parent (r : Entry) (q : ℕ) : ℕ := r.b + r.db*q
def donor (r : Entry) (q : ℕ) : ℕ := r.c + r.dc*q

def contactLower (r : Entry) : Prop :=
  if r.crossed then pair r.lower r.lowerParent (9*r.c-1) r.b (9*r.dc) r.db
  else pair r.lower r.lowerParent r.c r.b r.dc r.db

def contactUpper (r : Entry) : Prop :=
  if r.crossed then pair r.upper r.upperParent r.c (9*r.b-1) r.dc (9*r.db)
  else pair r.upper r.upperParent (9*r.c-1) (9*r.b-1) (9*r.dc) (9*r.db)

instance (r : Entry) : Decidable (contactLower r) := by unfold contactLower; infer_instance
instance (r : Entry) : Decidable (contactUpper r) := by unfold contactUpper; infer_instance

private theorem safeLow (c : ℕ) (h : c%1024 ≠ 795) : Safe c := by
  constructor
  · intro mark
    apply h
    have rem := congrArg (fun n : ℕ => n%1024) mark
    rwa [Nat.mod_mod_of_dvd _ (by decide : 1024∣82944)] at rem
  · intro mark
    change c%248832 ∈ [1819,11035,57115,66331,93979,158491,167707,176923,241435] at mark
    simp at mark
    rcases mark with m|m|m|m|m|m|m|m|m <;>
      have rem := congrArg (fun n : ℕ => n%1024) m <;>
      rw [Nat.mod_mod_of_dvd _ (by decide : 1024∣248832)] at rem <;>
      exact h rem

def tariffCheck (r : Entry) : Prop :=
  (r.dc%1024=0 ∧ r.c%1024≠795) ∨
  (0<r.tariffPeriod ∧ 248832∣r.dc*r.tariffPeriod ∧ ∀ i : Fin r.tariffPeriod,
    let x := r.c+r.dc*i.val
    x%82944≠11035 ∧ x%248832 ∉ [1819,11035,57115,66331,93979,158491,167707,176923,241435])

instance (r : Entry) : Decidable (tariffCheck r) := by unfold tariffCheck; infer_instance

private theorem safe {r : Entry} (h : tariffCheck r) (q : ℕ) : Safe (donor r q) := by
  rcases h with ⟨stride, guard⟩ | ⟨pos, period, phases⟩
  · apply safeLow
    intro bad
    exact guard ((affine_mod r.c r.dc q 1024 stride).symm.trans bad)
  · exact safe_affine_period r.c r.dc r.tariffPeriod pos period phases q

/-- Finite conditions verified on the physical affine coefficient data. -/
def Valid (r : Entry) : Prop :=
  r.b+12<r.db ∧
  Nat.powMod 2 (812+66*r.first) r.db=r.b+12 ∧
  ((r.b+12)*Nat.powMod 2 (66*r.period) r.db)%r.db=r.b+12 ∧
  r.b%576=244 ∧ r.db%576=0 ∧
  0<r.c ∧ 4*r.c<r.b ∧ 4*r.dc≤r.db ∧
  r.dc%1152=0 ∧ (r.c%1152)%144=91 ∧
  (3*(r.c%1152)-1)%64≠0 ∧ (r.c%1152)/144%8≠5 ∧
  tariffCheck r ∧ contactLower r ∧ contactUpper r

instance (r : Entry) : Decidable (Valid r) := by unfold Valid; infer_instance

private theorem physical {r : Entry} (small : r.b+12<r.db)
    (init : Nat.powMod 2 (812+66*r.first) r.db=r.b+12)
    (stepPhase : ((r.b+12)*Nat.powMod 2 (66*r.period) r.db)%r.db=r.b+12) (v : ℕ) :
    ∃ q, 2^(812+66*(r.first+r.period*v))-12 = parent r q := by
  let x := (2 : ℕ)^(812+66*(r.first+r.period*v))
  have hr : x%r.db = r.b+12 := by
    change 2^(812+66*(r.first+r.period*v))%r.db = r.b+12
    rw [show 812+66*(r.first+r.period*v) = 812+66*r.first+(66*r.period)*v by ring]
    exact power_phase r.db (r.b+12) (812+66*r.first) (66*r.period) v small init stepPhase
  have split := Nat.mod_add_div x r.db
  rw [hr] at split
  refine ⟨x/r.db, ?_⟩
  change x-12=r.b+r.db*(x/r.db)
  omega

private theorem transport {r : Entry} (lower : contactLower r) (upper : contactUpper r)
    (bp : 0<r.b) (cp : 0<r.c) (q : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (pay : P (donor r q) ↔ P (9*donor r q-1)) :
    P (parent r q) ↔ P (9*parent r q-1) := by
  cases h : r.crossed
  · have hl : pair r.lower r.lowerParent r.c r.b r.dc r.db := by
      simpa [contactLower, h] using lower
    have hu : pair r.upper r.upperParent (9*r.c-1) (9*r.b-1) (9*r.dc) (9*r.db) := by
      simpa [contactUpper, h] using upper
    have lowerEq : shortcutStep^[r.lower] (donor r q) = shortcutStep^[r.lowerParent] (parent r q) := lift hl q
    have upperEq : shortcutStep^[r.upper] (9*donor r q-1) = shortcutStep^[r.upperParent] (9*parent r q-1) := by
      unfold donor parent
      rw [upper_affine r.c r.dc q cp, upper_affine r.b r.db q bp]
      exact lift hu q
    exact (labels_contact inv lowerEq).trans (pay.trans (labels_contact inv upperEq).symm)
  · have hl : pair r.lower r.lowerParent (9*r.c-1) r.b (9*r.dc) r.db := by
      simpa [contactLower, h] using lower
    have hu : pair r.upper r.upperParent r.c (9*r.b-1) r.dc (9*r.db) := by
      simpa [contactUpper, h] using upper
    have lowerEq : shortcutStep^[r.lower] (9*donor r q-1) = shortcutStep^[r.lowerParent] (parent r q) := by
      unfold donor parent
      rw [upper_affine r.c r.dc q cp]
      exact lift hl q
    have upperEq : shortcutStep^[r.upper] (donor r q) = shortcutStep^[r.upperParent] (9*parent r q-1) := by
      unfold donor parent
      rw [upper_affine r.b r.db q bp]
      exact lift hu q
    exact (labels_contact inv lowerEq).trans (pay.symm.trans (labels_contact inv upperEq).symm)

theorem purchase {r : Entry} (valid : Valid r) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (v B : ℕ)
    (hB : B=2^(812+66*(r.first+r.period*v))-12) :
    (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  obtain ⟨small, initial, jump, baseRow, strideRow, cp, baseSize, strideSize,
    stridePhase, rowPhase, heightPhase, feePhase, tariff, lower, upper⟩ := valid
  obtain ⟨q, eq⟩ := physical small initial jump v
  rw [hB, eq]
  have pos : 0<donor r q := cp.trans_le (Nat.le_add_right _ _)
  have size : 4*donor r q < parent r q := by
    unfold donor parent
    rw [Nat.mul_add, ← Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le baseSize (Nat.mul_le_mul_right q strideSize)
  have bp : 0<r.b := by omega
  have smaller : donor r q < parent r q := by omega
  have phase : donor r q%1152 = r.c%1152 := affine_mod r.c r.dc q 1152 stridePhase
  have row : donor r q%144=91 := by
    have h := congrArg (fun z : ℕ => z%144) phase
    rw [Nat.mod_mod_of_dvd _ (by decide : 144∣1152)] at h
    exact h.trans rowPhase
  have nh : ¬64 ∣ 3*donor r q-1 := by
    rintro ⟨m,e⟩
    have modPhase := congrArg (fun z : ℕ => z%64) phase
    rw [Nat.mod_mod_of_dvd _ (by decide : 64∣1152)] at modPhase
    exact heightPhase (by omega)
  have fee : donor r q/144%8≠5 := by omega
  have unit := (donorRowOf (donor r q) row nh fee).2
  have donorFees := bothFeesOf (donor r q) row nh fee (safe tariff q)
  have parentRow : parent r q%576=244 := (affine_mod r.b r.db q 576 strideRow).trans baseRow
  have form : parent r q=244+576*(parent r q/576) := by omega
  have originalParent : EvenCoverActualParent.W (parent r q)=81000*parent r q := by
    rw [form]
    exact HeightThreeNormalForm.price _
  have successorParent : ThreeHeightSixRank.W (parent r q)=4617*parent r q := by
    rw [form]
    exact SuccessorExactEvenGate.callerPrice _
  constructor
  · intro below
    apply transport lower upper bp cp q inv
    apply below _ pos unit
    rw [donorFees.1, originalParent]
    exact Nat.mul_lt_mul_of_pos_left smaller (by decide)
  · intro below
    apply transport lower upper bp cp q inv
    apply below _ pos unit
    rw [donorFees.2, successorParent]
    omega

#print axioms purchase
end CollatzConjecture.PureBelowQuarterCatalogue
