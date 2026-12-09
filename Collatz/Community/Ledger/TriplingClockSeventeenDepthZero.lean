import Collatz.Community.Ledger.TriplingInitialInterval38
import Collatz.Ledger.TriplingUpperHalvingReturn

namespace CollatzConjecture.TriplingClockSeventeenDepthZero
open TriplingAffineRoute TriplingDescentWords
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

private def word (s : String) : Tree := .leaf (s.toList.map fun c =>
  match c with
  | 'D' => 0 | 'H' => 1 | 'O' => 2 | 'I' => 3 | 'G' => 4 | 'R' => 5 | _ => 6)
private def seed (i : Fin 2) : ℕ := if i.val=0 then 2199097 else 907795
private def tree (i : Fin 2) : Tree := if i.val=0 then (.two (.two (word "OHOOHOHOHOHOHOHOHHOODDDDDDIIDIRHOHHHOHH") (.two (word "OHOOHOHOHOHOHOHOHHOHHI") (word "OHOOHOHOHOHOHOHOHHOHODDIIIDDDIDDDDIIRHHOHOHOHOHOOHH"))) (.two (word "OHOOHOHOHOHOHOHOHHHODDIIDDDIDDDDIIRHHOHOHOHOHODDIDDDDIIRHHOH") (word "OHOOHOHOHOHOHOHOHHHH"))) else (word "OOHHOOHOHOHOHODDIDDIDIRHOHOHOHOHOHH")
private def check (a s _ : ℕ) (w : List ℕ) := checkIntervalRoute a s 1 38 w
private def good (i : Fin 2) : Prop :=
  0<seed i ∧ seed i<2359296 ∧ seed i%9=1 ∧
  (3^(i.val+2)*seed i)%262144=131073 ∧ Nat.gcd 262144 (3^(i.val+2))=1 ∧
  accepts check 0 (tree i) (seed i) 2359296=true
private instance (i : Fin 2) : Decidable (good i) := by unfold good; infer_instance
private theorem allRows : ∀ i : Fin 2, good i := by decide +kernel

/-- Both admitted depth-zero profiles at upper clock seventeen, with every odd cofactor. -/
theorem triplingClockSeventeenDepthZeroBothPhysicalPhases {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {D u v : ℕ} (phase : D=2 ∨ D=3) (admitted : u%9=1) (oddv : Odd v)
    (physical : 3^D*u=1+2^17*v) (below : TriplingAgreementBelowWith W P u) :
    P u ↔ P (9*u-1) := by
  let i : Fin 2 := ⟨D-2,by omega⟩
  have hD : i.val+2=D := by dsimp [i]; omega
  obtain ⟨positive,small,r9,r2,gcd,valid⟩ := allRows i
  rw [hD] at r2 gcd
  have hp2 : 3^D*u ≡ 3^D*seed i [MOD 262144] := by
    change (3^D*u)%262144=(3^D*seed i)%262144
    rw [physical,r2]
    obtain ⟨w,hw'⟩ := oddv
    change (1+131072*v)%262144=131073
    omega
  have hu2 := Nat.ModEq.cancel_left_div_gcd (by decide : 0<262144) hp2
  rw [gcd,Nat.div_one] at hu2
  have hu9 : u ≡ seed i [MOD 9] := admitted.trans r9.symm
  have hm := (Nat.modEq_and_modEq_iff_modEq_mul
    (by decide : Nat.Coprime 9 262144)).mp ⟨hu9,hu2⟩
  change u%2359296=seed i%2359296 at hm
  rw [Nat.mod_eq_of_lt small] at hm
  have raw : seed i+2359296*(u/2359296)=u := by rw [←hm,Nat.mod_add_div]
  have rank : u≤W u := (extendedTriplingWeight_ge _).trans (hw.1 _)
  obtain ⟨a,s,k,w,repr,pass⟩ := covers_tree (tree i) (seed i) 2359296 (u/2359296) valid
  have eu : u=a+s*k := raw.symm.trans repr
  change checkIntervalRoute a s 1 38 w=true at pass
  have budget : 1*(a+s*k)≤W u := by simpa only [one_mul,←eu] using rank
  obtain ⟨y,pos,price,labels⟩ := TriplingAffineRoute.interval_route_sound hp hw pass k
    (by simpa only [one_mul, ← eu] using below)
  rw [←eu] at labels
  have low := labels.trans (TriplingInitialInterval38.initial_interval hp hw below pos
    (price.trans_le budget))
  have cap : 38*3^D≤131072 := by rcases phase with rfl|rfl <;> decide
  have h1 : 131072*(38*v)<38*(3^D*u) := by
    rw [physical]
    change 131072*(38*v)<38*(1+131072*v)
    omega
  have h2 := Nat.mul_le_mul_right u cap
  rw [Nat.mul_assoc] at h2
  have smallV : 38*v<u := Nat.lt_of_mul_lt_mul_left (h1.trans_le h2)
  have upper := TriplingInitialInterval38.initial_interval hp hw below oddv.pos (smallV.trans_le rank)
  have hu : 0<u := by rw [←raw]; omega
  have moved : P (9*u-1) ↔ P v := by
    simpa using (triplingUpperHalving_upperLabel hp (h:=0) hu (by decide : 2≤17)
      (by simpa using phase) physical)
  exact low.trans (upper.symm.trans moved.symm)

#print axioms triplingClockSeventeenDepthZeroBothPhysicalPhases
end CollatzConjecture.TriplingClockSeventeenDepthZero
