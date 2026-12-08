import Collatz.Community.Ledger.TriplingInitialInterval38
import Collatz.Ledger.TriplingUpperHalvingReturn
import Collatz.Community.Ledger.TriplingOriginalBudgetBridge

namespace CollatzConjecture.TriplingClockThirteenDepthOnePhaseThree
open TriplingAffineRoute TriplingDescentWords
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

private def word (s : String) : Tree := .leaf (s.toList.map fun c =>
  match c with
  | 'D' => 0 | 'H' => 1 | 'O' => 2 | 'I' => 3 | 'G' => 4 | 'R' => 5 | _ => 6)
private def tree : Tree := .two
  (.two (word "OOHHOOHOHOHOHGOHHIDIDDIDDDDIIIIRHHHH")
    (word "OOHHOOHOHOHODDIDDIDROOHHHOHGIDDIDIRHOR"))
  (word "OOHHOOHOHOHODDIDDIDROOHHHOHGIDDIDIRHOR")
private def check (a s _ : ℕ) (w : List ℕ) := checkIntervalRoute a s 2 38 w
private theorem valid : accepts check 0 tree 113171 147456=true := by decide +kernel

/-- Complete admitted physical profile (depth,phase,clock)=(1,3,13).
The route is paid from the original parent budget 2*u, for every compatible W. -/
theorem triplingClockThirteenEntireDepthOnePhaseThree {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {u v : ℕ} (admitted : (2*u)%9=1) (oddv : Odd v)
    (physical : 3^3*u=1+2^13*v) (below : TriplingAgreementBelowWith W P (2*u)) :
    P (2*u) ↔ P (9*(2*u)-1) := by
  have hp2 : 27*u ≡ 27*113171 [MOD 16384] := by
    change (27*u)%16384=(27*113171)%16384
    norm_num at physical ⊢
    obtain ⟨w,hw'⟩ := oddv
    omega
  have hu2 := Nat.ModEq.cancel_left_div_gcd (by decide : 0<16384) hp2
  norm_num at hu2
  have hu9 : u ≡ 113171 [MOD 9] := by
    change u%9=113171%9
    rw [Nat.mul_mod] at admitted
    omega
  have hm := (Nat.modEq_and_modEq_iff_modEq_mul
    (by decide : Nat.Coprime 9 16384)).mp ⟨hu9,hu2⟩
  change u%147456=113171%147456 at hm
  norm_num at hm
  have raw : 113171+147456*(u/147456)=u := by rw [←hm,Nat.mod_add_div]
  have rank : 2*u≤W (2*u) := (extendedTriplingWeight_ge _).trans (hw.1 _)
  obtain ⟨a,s,k,w,repr,pass⟩ := covers_tree tree 113171 147456 (u/147456) valid
  have eu : u=a+s*k := raw.symm.trans repr
  change checkIntervalRoute a s 2 38 w=true at pass
  have budget : 2*(a+s*k)≤W (2*u) := by simpa only [←eu] using rank
  obtain ⟨y,pos,price,labels⟩ := TriplingOriginalBudgetBridge.interval_route_sound_of_budget hp hw pass k budget below
  rw [←eu] at labels
  have low := labels.trans (TriplingInitialInterval38.initial_interval hp hw below pos
    (price.trans_le budget))
  have smallV : 38*v<2*u := by norm_num at physical; omega
  have upper := TriplingInitialInterval38.initial_interval hp hw below oddv.pos (smallV.trans_le rank)
  have hu : 0<u := by rw [←raw]; omega
  have moved : P (9*(2*u)-1) ↔ P v := by
    simpa using (triplingUpperHalving_upperLabel hp (h:=1) hu (by decide : 2≤13)
      (by decide : 3=1+2 ∨ 3=1+3) physical)
  have baseLabel : P (2*u) ↔ P u := by simpa [shortcutStep] using hp (2*u)
  exact baseLabel.trans (low.trans (upper.symm.trans moved.symm))

#print axioms triplingClockThirteenEntireDepthOnePhaseThree
end CollatzConjecture.TriplingClockThirteenDepthOnePhaseThree
