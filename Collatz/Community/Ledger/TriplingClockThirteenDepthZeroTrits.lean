import Collatz.Community.Ledger.TriplingInitialInterval38
import Collatz.Ledger.TriplingUpperHalvingReturn
import Collatz.Community.Ledger.TriplingOriginalBudgetBridge

namespace CollatzConjecture.TriplingClockThirteenDepthZeroTrits
open TriplingAffineRoute TriplingDescentWords
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

private def paths : List String := ["OHOOHODDIRHOOHODDIIIIGHOOHHHOHOHODDIDDIDIIIRHHH",
  "OHOOHODDIRHODDDDIDIRHOHOHHHH",
  "OHOOHODDIRHOOHOHOHODDIDDIDRDIDROOHOOOHHHOHH",
  "OHOOHODDIRHOOHODDIIIDDIDDIDIDROOHOHHHOHHHH",
  "OHOOHODDIRHOOHOHOHODDIDDIDRDDDIIIDIIIIGHOOHHOHHHHHH",
  ""]
private def word (i : ℕ) : Tree := .leaf ((paths[i]?.getD "").toList.map fun c =>
  match c with
  | 'D' => 0 | 'H' => 1 | 'O' => 2 | 'I' => 3 | 'G' => 4 | 'R' => 5 | _ => 6)
private def trie : Tree := (.three (.three (word 0) (.three (word 1) (word 0) (word 0)) (word 0)) (.three (word 0) (word 2) (.three (word 2) (.three (.three (word 2) (.three (word 2) (word 2) (.three (word 2) (.three (word 2) (word 2) (.three (word 2) (word 2) (.three (word 2) (.three (word 5) (word 2) (word 2)) (word 2)))) (word 2))) (word 2)) (word 2) (word 2)) (word 2))) (.three (word 0) (.three (word 0) (word 0) (.three (.three (word 0) (.three (word 0) (word 3) (word 4)) (word 0)) (word 0) (word 0))) (word 0)))
private def check (a s _ : ℕ) (w : List ℕ) :=
  decide (a%1594323=1 ∧ s%1594323=0) || checkIntervalRoute a s 1 38 w
private theorem valid : accepts check 0 trie 60985 147456=true := by decide +kernel
/-- Outside the single depth-thirteen ternary cylinder the lower endpoint of the physical
clock-thirteen square phase has a funded route to the initial interval. -/
private theorem paidOff {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {u v : ℕ} (admitted : u%9=1) (oddv : Odd v) (physical : 9*u=1+8192*v)
    (off : u%1594323≠1) (below : TriplingAgreementBelowWith W P u) : P u ↔ P (9*u-1) := by
  have r2 : (9*60985)%16384=8193 := by decide
  have gcd : Nat.gcd 16384 9=1 := by decide
  have hp2 : 9*u ≡ 9*60985 [MOD 16384] := by
    change (9*u)%16384=(9*60985)%16384
    rw [physical,r2]
    obtain ⟨w,hw'⟩ := oddv
    omega
  have hu2 := Nat.ModEq.cancel_left_div_gcd (by decide : 0<16384) hp2
  rw [gcd,Nat.div_one] at hu2
  have hu9 : u ≡ 60985 [MOD 9] := admitted.trans (by decide)
  have hm := (Nat.modEq_and_modEq_iff_modEq_mul
    (by decide : Nat.Coprime 9 16384)).mp ⟨hu9,hu2⟩
  change u%147456=60985%147456 at hm
  rw [Nat.mod_eq_of_lt (by decide : 60985<147456)] at hm
  have raw : 60985+147456*(u/147456)=u := by rw [←hm,Nat.mod_add_div]
  have rank : u≤W u := (extendedTriplingWeight_ge _).trans (hw.1 _)
  obtain ⟨a,s,k,w,repr,pass⟩ := covers_tree trie 60985 147456 (u/147456) valid
  have eu : u=a+s*k := raw.symm.trans repr
  have congr : (a+s*k)%1594323≠1 := eu ▸ off
  have hc : ¬(a%1594323=1 ∧ s%1594323=0) := by
    rintro ⟨e,f⟩
    exact congr (by simp [Nat.add_mod, Nat.mul_mod, e, f])
  have checked : checkIntervalRoute a s 1 38 w=true := by simpa [check,hc] using pass
  have budget : 1*(a+s*k)≤W u := by simpa only [one_mul,←eu] using rank
  obtain ⟨y,pos,price,labels⟩ := TriplingOriginalBudgetBridge.interval_route_sound_of_budget hp hw checked k budget below
  rw [←eu] at labels
  have low := labels.trans (TriplingInitialInterval38.initial_interval hp hw below pos
    (price.trans_le budget))
  have smallV : 38*v<u := by omega
  have upper := TriplingInitialInterval38.initial_interval hp hw below oddv.pos (smallV.trans_le rank)
  have hu : 0<u := by rw [←raw]; omega
  have moved : P (9*u-1) ↔ P v := by
    simpa using (triplingUpperHalving_upperLabel hp (h:=0) (d:=2) hu (by decide : 2≤13)
      (by decide : 2=0+2 ∨ 2=0+3) physical)
  exact low.trans (upper.symm.trans moved.symm)

/-- Only the two exact valuation-thirteen trits of the admitted parent are left. -/
theorem triplingClockThirteenDepthZeroSquareOutsideExactTernaryThirteen
    {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {u v : ℕ} (admitted : u%9=1) (oddv : Odd v)
    (physical : 9*u=1+8192*v) (outside : u%1594323≠1 ∨ u%4782969=1)
    (below : TriplingAgreementBelowWith W P u) : P u ↔ P (9*u-1) := by
  rcases outside with h | h
  · exact paidOff hp hw admitted oddv physical h below
  · have raised : extendedTriplingWeight u = 1048576*u := by
      unfold extendedTriplingWeight
      simp [h]
    have cap := hw.1 u
    rw [raised] at cap
    have hu : 0<u := Nat.pos_of_ne_zero (fun e => by simp [e] at admitted)
    have low := TriplingInitialInterval38.initial_interval hp hw below hu
      ((Nat.mul_lt_mul_of_pos_right (by decide : 38<1048576) hu).trans_le cap)
    have hpos : 0<9*u-1 := by
      have ev : 0<v := oddv.pos
      rw [physical]
      omega
    have bound : 38*(9*u-1) ≤ 342*u := by
      calc _ ≤ 38*(9*u) := Nat.mul_le_mul_left 38 (Nat.sub_le _ _)
           _ = _ := by rw [← Nat.mul_assoc]
    have high := TriplingInitialInterval38.initial_interval hp hw below hpos
      ((bound.trans_lt (Nat.mul_lt_mul_of_pos_right (by decide : 342<1048576) hu)).trans_le cap)
    exact low.trans high.symm

#print axioms triplingClockThirteenDepthZeroSquareOutsideExactTernaryThirteen
end CollatzConjecture.TriplingClockThirteenDepthZeroTrits
