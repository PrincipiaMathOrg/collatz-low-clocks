import Collatz.Community.Ledger.HeightOneE4DyadicPort
import Collatz.Community.Ledger.HeightOneE4TensorPort
import Collatz.Community.Ledger.OneFamilySparseCofinal243Ports

namespace CollatzConjecture.OneFamilySparseQ0MixedClock
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd OneFamilySparseCofinal243Ports
open private row from Collatz.Community.Ledger.OneFamilySparse15063Direct
open private funded from Collatz.Community.Ledger.OneFamilySparseCofinal243Ports

def buyer (j : ℕ) := 1668279911824451971052073560746+548769767649297602669195056644096*j
def degree (v : ℕ) := 10+144*v+547101487737473150698142983083350

/-- The exact pair of original interval purchases on this entire mixed family. -/
theorem funded_buyer (j : ℕ) {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (buyer j)) : Q P (buyer j) := by
  have lo := funded (a:=⟨4772987113450389779239865,1570042899082081611640534563,0⟩)
    (b:=1668279911824451971052073560746) (d:=548769767649297602669195056644096) (x:=4772987113450389779239865) (s:=1570042899082081611640534563) (by decide +kernel) j inv below
  have up := funded (a:=⟨7526764852333483695013887,2475880078570760549798248448,75⟩)
    (b:=1668279911824451971052073560746) (d:=548769767649297602669195056644096) (x:=25337001160833864310353367203830) (s:=8334440846173707340538399922782208) (by decide +kernel) j inv below
  have left := row 1668279911824451971052073560746 548769767649297602669195056644096 20 4772987113450389779239865 1570042899082081611640534563 j (by decide) (by decide +kernel)
  have right := row 15014519206420067739468662046713 4938927908843678424022755509796864 4 25337001160833864310353367203830 8334440846173707340538399922782208 j (by decide) (by decide +kernel)
  have hx : 9*buyer j-1=15014519206420067739468662046713+4938927908843678424022755509796864*j := by dsimp [buyer];omega
  have low := label_iterate inv 20 (buyer j)
  change shortcutStep^[20] (buyer j)=_ at left
  rw [left] at low
  have high := label_iterate inv 4 (15014519206420067739468662046713+4938927908843678424022755509796864*j)
  rw [right] at high
  change P (buyer j) ↔ P (9*buyer j-1)
  rw [hx];exact (low.trans lo).trans (high.trans up).symm

/-- The two shifted E4 readings recover both physical factors in the original buyer period. -/
theorem original (v : ℕ) {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (10+144*v))
    (two : padicValRat 2 (HeightOneE4DyadicPort.charge (degree v) 20) ≤ 0)
    (three : padicValRat 3 (HeightOneE4TensorPort.charge (degree v) 56) ≤ 0) :
    Q P (10+144*v) := by
  have pos : 0<degree v := by dsimp [degree];omega
  have dy := (HeightOneE4DyadicPort.charge_selects _ _ pos).mp two
  have tr := (HeightOneE4TensorPort.charge_selects _ _ pos).mp three
  obtain ⟨j,hj⟩ := (show Nat.Coprime (2^20) (3^56) from by decide).mul_dvd_of_dvd_of_dvd dy tr
  change 10+144*v+547101487737473150698142983083350=548769767649297602669195056644096*j at hj
  cases j with
  | zero => omega
  | succ j =>
    have eqn : 10+144*v=buyer j := by dsimp [buyer];rw [Nat.mul_succ] at hj;omega
    rw [eqn] at below ⊢
    exact funded_buyer j inv below

#print axioms funded_buyer
#print axioms original
end CollatzConjecture.OneFamilySparseQ0MixedClock
