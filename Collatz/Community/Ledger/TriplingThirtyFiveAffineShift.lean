import Collatz.Community.Ledger.TriplingChargedClassRank

namespace CollatzConjecture.TriplingThirtyFiveAffineShift
open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open private follow from Collatz.Community.Ledger.TriplingTowerForkRoute
open private g_label from Collatz.Community.Ledger.TriplingChargedClassRank

/-- The thirty-five classes obtained by removing the two pure ternary marks
and adjoining `(16,10)` to the joint-fourths list. -/
def marks : List (ℕ × ℕ) :=
  [(4,1),(8192,2031),(262144,194543),
   (1099511627776,1099511627759),(1099511627776,1099511627768),
   (1099511627776,1099511627775),(1099511627776,0),(72,55),
   (128,0),(16,9),(16,3),(32,6),(32,2),(64,4),(64,44),
   (128,88),(128,72),(256,144),(256,48),(512,96),(512,32),
   (1024,64),(1024,704),(1024,192),(4608,3520),(4608,2368),
   (2304,1504),(2304,928),(1024,576),(512,352),(512,288),
   (256,16),(256,176),(128,8),(16,10)]

private theorem checked :
    follow (pay marks 92 144) (413,648) (digits "OHHIDIIGH") = some (409,648) := by
  decide +kernel

/-- One original-budget comparison shifts the full `r = 7 (mod 12)` family.
No global interval theorem is assumed. -/
theorem shift_twelve {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (prices : Prices marks V)
    {B : ℕ} (below : TriplingAgreementBelowWith V P B) (j : ℕ)
    (budget : 12*(7+12*j)+7 < V B) :
    P (54*(7+12*j)+35) ↔ P (54*(7+12*j)+31) := by
  have room : 92+144*j ≤ V B := by omega
  have h := g_label hp prices room below (k:=j) checked
  change P (413+648*j) ↔ P (409+648*j) at h
  rw [show 54*(7+12*j)+35 = 413+648*j by omega,
      show 54*(7+12*j)+31 = 409+648*j by omega]
  exact h

/-- The full family also fits the original `38r` interval wallet. -/
theorem shift_twelve_of_interval_budget {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (prices : Prices marks V)
    {B : ℕ} (below : TriplingAgreementBelowWith V P B) (j : ℕ)
    (budget : 38*(7+12*j) ≤ V B) :
    P (54*(7+12*j)+35) ↔ P (54*(7+12*j)+31) :=
  shift_twelve hp prices below j (by omega)

/-- The earlier `r = 7 (mod 24)` interface is retained. -/
theorem shift {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (prices : Prices marks V)
    {B : ℕ} (below : TriplingAgreementBelowWith V P B) (j : ℕ)
    (budget : 12*(7+24*j)+7 < V B) :
    P (54*(7+24*j)+35) ↔ P (54*(7+24*j)+31) := by
  have eq : 7+12*(2*j)=7+24*j := by omega
  have h := shift_twelve hp prices below (2*j)
  rw [eq] at h
  exact h budget

theorem shift_of_interval_budget {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (prices : Prices marks V)
    {B : ℕ} (below : TriplingAgreementBelowWith V P B) (j : ℕ)
    (budget : 38*(7+24*j) ≤ V B) :
    P (54*(7+24*j)+35) ↔ P (54*(7+24*j)+31) :=
  shift hp prices below j (by omega)

#print axioms shift_twelve
#print axioms shift_twelve_of_interval_budget
#print axioms shift
#print axioms shift_of_interval_budget
end CollatzConjecture.TriplingThirtyFiveAffineShift
