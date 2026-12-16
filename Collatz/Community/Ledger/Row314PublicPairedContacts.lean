import Collatz.Community.Ledger.Row314OwnOneTwinVariableClock

namespace CollatzConjecture.Row314PublicPairedContacts

open Row314CommonRank (parent Paid)
open Row314SmallerTransfers (Meets)
open ThreeRow224Price (Live)
open Row314CompFiveTwinAutomaton (comp5_live comp5_paid)
open Row314OwnOneTwinVariableClock (own1_live)
open private iterate_value upper_value from Collatz.Ledger.TriplingLowerPositiveAffine

set_option maxRecDepth 10000

private theorem join_eq {a b : TriplingLowerAffineForm} {i j : ℕ} (hit : a.Joins b i j) (v : ℕ) :
    shortcutStep^[i] (a.value v) = shortcutStep^[j] (b.value v) := by
  obtain ⟨left,right,head,rate⟩ := hit
  rw [iterate_value a i v left, iterate_value b j v right, head, rate]

private theorem paired_joins {a b : TriplingLowerAffineForm} {i j : ℕ}
    (apos : 0 < a.seed) (bpos : 0 < b.seed)
    (lo : a.Joins b i j) (hi : a.upper.Joins b.upper i j) (v : ℕ) :
    shortcutStep^[i] (a.value v) = shortcutStep^[j] (b.value v) ∧
      shortcutStep^[i] (9*a.value v-1) = shortcutStep^[j] (9*b.value v-1) := by
  refine ⟨join_eq lo v, ?_⟩
  rw [← upper_value apos v, ← upper_value bpos v]
  exact join_eq hi v

private theorem ranked {L mult : ℕ} {fee : ℕ → ℕ} {hB hC : ℕ}
    (bLive : Live (parent hB)) (cLive : Live (parent hC))
    (lt : hC < hB) (le : fee (parent hC) ≤ fee (parent hB)) (pos : 0 < fee (parent hB))
    (lo : Meets (parent hB) (parent hC))
    (hi : Meets (9*parent hB-1) (9*parent hC-1)) :
    Paid (ThreeRow314Price.weight L fee mult) hB := by
  refine comp5_paid ?_ lo hi
  rw [ThreeRow314Price.at_open314 cLive (by unfold parent; omega),
    ThreeRow314Price.at_open314 bLive (by unfold parent; omega)]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ le)
    (Nat.mul_lt_mul_of_pos_left (by unfold parent; omega) pos)

def ownOneSource (v : ℕ) : ℕ := 908806359286180+1068725302198272*v
def ownOneReceiver (v : ℕ) : ℕ := 10795376309426+12694994583552*v

/-- Both height-one arms reach their corresponding smaller endpoints after 27 steps. -/
theorem ownOne_contacts (v : ℕ) :
    shortcutStep^[27] (parent (ownOneSource v)) = parent (ownOneReceiver v) ∧
      shortcutStep^[27] (9*parent (ownOneSource v)-1) = 9*parent (ownOneReceiver v)-1 := by
  let a : TriplingLowerAffineForm := ⟨261736231474419922,307792887033102336⟩
  let b : TriplingLowerAffineForm := ⟨3109068377114770,3656158440062976⟩
  have eqA : parent (ownOneSource v) = a.value v := by
    simp only [parent, ownOneSource, a, TriplingLowerAffineForm.value]; omega
  have eqB : parent (ownOneReceiver v) = b.value v := by
    simp only [parent, ownOneReceiver, b, TriplingLowerAffineForm.value]; omega
  rw [eqA, eqB]
  exact paired_joins (a := a) (b := b) (i := 27) (j := 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v

theorem ownOne_paid {W : ℕ → ℕ} (v : ℕ)
    (lt : W (parent (ownOneReceiver v)) < W (parent (ownOneSource v))) :
    Paid W (ownOneSource v) :=
  comp5_paid lt ⟨27,0,(ownOne_contacts v).1⟩ ⟨27,0,(ownOne_contacts v).2⟩

theorem ownOne_paid_of_fee {L mult : ℕ} {fee : ℕ → ℕ} (v : ℕ)
    (le : fee (parent (ownOneReceiver v)) ≤ fee (parent (ownOneSource v)))
    (pos : 0 < fee (parent (ownOneSource v))) :
    Paid (ThreeRow314Price.weight L fee mult) (ownOneSource v) :=
  ranked (own1_live (by unfold ownOneSource; omega)) (own1_live (by unfold ownOneReceiver; omega))
    (by unfold ownOneSource ownOneReceiver; omega) le pos
    ⟨27,0,(ownOne_contacts v).1⟩ ⟨27,0,(ownOne_contacts v).2⟩

def compFiveSource (v : ℕ) : ℕ := 7+8*(358224691+2147483648*v)
def compFiveReceiver (v : ℕ) : ℕ := 7+8*(5313024+31850496*v)

/-- Both companion-five arms reach their corresponding smaller endpoints after 14 steps. -/
theorem compFive_contacts (v : ℕ) :
    shortcutStep^[14] (parent (compFiveSource v)) = parent (compFiveReceiver v) ∧
      shortcutStep^[14] (9*parent (compFiveSource v)-1) = 9*parent (compFiveReceiver v)-1 := by
  let a : TriplingLowerAffineForm := ⟨825349690162,4947802324992⟩
  let b : TriplingLowerAffineForm := ⟨12241209394,73383542784⟩
  have eqA : parent (compFiveSource v) = a.value v := by
    simp only [parent, compFiveSource, a, TriplingLowerAffineForm.value]; omega
  have eqB : parent (compFiveReceiver v) = b.value v := by
    simp only [parent, compFiveReceiver, b, TriplingLowerAffineForm.value]; omega
  rw [eqA, eqB]
  exact paired_joins (a := a) (b := b) (i := 14) (j := 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v

theorem compFive_paid_at_weight {W : ℕ → ℕ} (v : ℕ)
    (lt : W (parent (compFiveReceiver v)) < W (parent (compFiveSource v))) :
    Paid W (compFiveSource v) :=
  comp5_paid lt ⟨14,0,(compFive_contacts v).1⟩ ⟨14,0,(compFive_contacts v).2⟩

theorem compFive_paid_of_fee {L mult : ℕ} {fee : ℕ → ℕ} (v : ℕ)
    (le : fee (parent (compFiveReceiver v)) ≤ fee (parent (compFiveSource v)))
    (pos : 0 < fee (parent (compFiveSource v))) :
    Paid (ThreeRow314Price.weight L fee mult) (compFiveSource v) :=
  ranked (comp5_live (by unfold compFiveSource; omega)) (comp5_live (by unfold compFiveReceiver; omega))
    (by unfold compFiveSource compFiveReceiver; omega) le pos
    ⟨14,0,(compFive_contacts v).1⟩ ⟨14,0,(compFive_contacts v).2⟩

#print axioms ownOne_contacts
#print axioms ownOne_paid_of_fee
#print axioms compFive_contacts
#print axioms compFive_paid_of_fee
end CollatzConjecture.Row314PublicPairedContacts
