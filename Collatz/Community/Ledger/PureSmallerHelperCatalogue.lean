import Collatz.Community.Ledger.PureBelowQuarterCatalogue

namespace CollatzConjecture.PureSmallerHelperCatalogue
open Function Zero81RankPurchases PureEvenRow303Price TriplingNineStackedThree
open PureBelowQuarterCatalogue (Entry parent donor tariffCheck contactLower contactUpper)
open private physical transport safe from Collatz.Community.Ledger.PureBelowQuarterCatalogue
open private affine_mod from Collatz.Community.Ledger.PureBelowQuarterOuterTrits

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- Cost at both ranks only requires a strictly smaller equilibrating donor. -/
def Valid (r : Entry) : Prop :=
  r.b+12<r.db ∧
  Nat.powMod 2 (812+66*r.first) r.db=r.b+12 ∧
  ((r.b+12)*Nat.powMod 2 (66*r.period) r.db)%r.db=r.b+12 ∧
  r.b%576=244 ∧ r.db%576=0 ∧
  0<r.c ∧ r.c<r.b ∧ r.dc≤r.db ∧
  r.dc%1152=0 ∧ (r.c%1152)%144=91 ∧
  (3*(r.c%1152)-1)%64≠0 ∧ (r.c%1152)/144%8≠5 ∧
  tariffCheck r ∧ contactLower r ∧ contactUpper r

instance (r : Entry) : Decidable (Valid r) := by unfold Valid; infer_instance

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
  have smaller : donor r q < parent r q := by
    unfold donor parent
    exact Nat.add_lt_add_of_lt_of_le baseSize (Nat.mul_le_mul_right q strideSize)
  have bp : 0<r.b := by omega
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

/-- A smaller same-rank helper on the full grade progression 9 modulo 27. -/
def mod27 : Entry :=
  ⟨9, 27, 15220, 31104, 9019, 18432, 9, 5, 8, 4, false, 1⟩

theorem mod27_valid : Valid mod27 := by decide +kernel

theorem mod27_bothRanks {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (v : ℕ) :
    let B := 2^(812+66*(9+27*v))-12
    (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) :=
  purchase mod27_valid inv v _ rfl

#print axioms mod27_bothRanks
#print axioms purchase

def representative : Fin 7 → Entry := ![
  mod27,
  ⟨411,729,509428,839808,357787,589824,14,5,13,4,false,1⟩,
  ⟨593,2187,2512756,2519424,2353051,2359296,16,5,15,4,false,1⟩,
  ⟨1092,2187,2444788,2519424,2289403,2359296,16,5,15,4,false,1⟩,
  ⟨12882,19683,6042484,22674816,5029723,18874368,19,5,18,4,false,1⟩,
  ⟨16287,19683,7881076,22674816,6560155,18874368,19,5,18,4,false,1⟩,
  ⟨17508,19683,11558260,22674816,9621019,18874368,19,5,18,4,false,1⟩]

theorem valid : ∀ i : Fin 7, Valid (representative i) := by decide +kernel

theorem disjoint : ∀ i j : Fin 7, i ≠ j →
    let m := Nat.gcd (representative i).period (representative j).period
    (representative i).first % m ≠ (representative j).first % m := by
  decide +kernel

def Covered (t : ℕ) : Prop :=
  ∃ i : Fin 7, t % (representative i).period = (representative i).first

theorem bothRanks {t : ℕ} {P : ℕ → Prop} (h : Covered t)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    let B := 2^(812+66*t)-12
    (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  obtain ⟨i, hi⟩ := h
  have ht : (representative i).first + (representative i).period * (t / (representative i).period) = t := by
    rw [← hi, Nat.mod_add_div]
  refine purchase (valid i) inv (t / (representative i).period) (2^(812+66*t)-12) ?_
  rw [ht]

#print axioms bothRanks
#print axioms disjoint
end CollatzConjecture.PureSmallerHelperCatalogue
