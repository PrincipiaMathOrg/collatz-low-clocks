import Collatz.Community.Ledger.TriplingInitialInterval38
import Collatz.Ledger.TriplingEarlySignedCutoff
import Collatz.Community.Ledger.TriplingOriginalBudgetBridge

/-!
# Binary repairs inside the exceptional ternary classes at upper clock 13
Each listed residue has a completely checked route paid from its original parent.
These are partial repairs; no claim covers the complementary binary residues.
-/
namespace CollatzConjecture.TriplingClockThirteenBinaryRepairs
open TriplingAffineRoute

private structure Row where
  depth : ℕ
  bits : ℕ
  residue : ℕ
  word : String
private def row (i : Fin 23) : Row := match i.val with
  | 0 => ⟨24,5,18,"OOOOOOOOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIIIIIIIDGOHHOHOOHOOHOOHOOHOOHOOOHOHOHHOHOOHOOHHOHHIDDDIDIDDIRHOOOOOHODDIIIIIIDDIIDDDIDIIIIIIIIIIIIIII"⟩
  | 1 => ⟨24,6,32,"OOOOOOOOOOOOOOOOOOOOOHOHHOOHOHHOOHHHHHHHHIDDDIIDIDDIRHOOOOOOOHODDIIIIIIIIDDIIDDDIDIIIIIIIIIIIIIII"⟩
  | 2 => ⟨24,6,52,"OOOOOOOOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIIIIIIIDGOHHOHOOHOOHOOHOOHOOHOOOHOHOHHOHOOHOOHOHHHHIDDDDIIDIDDIIRHHOHHHHHHOHHH"⟩
  | 3 => ⟨24,6,26,"OOOOOOOOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIIIIIIIDGOHHOHOOHOOHOOHOOHOOHOOOHOHOHHOHOOHOOHHOOHHIDIDDIDIDDIRHOOOOOHODDIIIIIIDDIIDDDIDIIIIIIIIIIIIIII"⟩
  | 4 => ⟨24,6,6,"OOOOOOOOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIIIIIIIDGOHHOHOOHOOHOOHOOHOOHOOOHOHOHHOHOOHOOHHHGOHHIDIIDIDIDDIRHOOOOOHHIDIIIIIDIDIDDIDIDDDDIIDDIIIRHHHOOOOOOOHOHOOHHOHHHHHHHOHHHO"⟩
  | 5 => ⟨24,6,22,"OOOOOOOOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIIIIIIIDGOHHOHOOHOOHOOHOOHOOHOOOHOHOHHOHOOHOOHHHHHODDIIDIIIIIDIDIDDIDIDDDDIIDDIIIRHHHOOOOOOOHOHOOHHOHHHHHHHOHHOO"⟩
  | 6 => ⟨24,6,54,"OOOOOOOOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIIIIIIIDGOHHOHOOHOOHOOHOOHOOHOOOHOHOHHOHOOHOOHHHHHHII"⟩
  | 7 => ⟨24,6,46,"OOOOOOOOOOOOOOOOOOOOOHOHHOOHOHHOOHHHOHHHHIIDIDIDIDDIRHOOOOOHHIDIIIIIDIDROOHOOHOHHOHHH"⟩
  | 8 => ⟨24,7,80,"OOOOOOOOOOOOOOOOOOOOOHOHHOOHOHHOOHHHHHHOHHIDIDDIIDIDDIRHOOOOOOOHHIDIIIIIIIDIDIDDIDIDDDDIIDDIIIRHHHOOOOOOOHOHOOHHOHHHHHHHHHOHHH"⟩
  | 9 => ⟨24,7,4,"OOOOOOOOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIIIIIIIDGOHHOHOOHOOHOOHOOHOOHOOOHOHOHHOHOOHOOHOHHOHHIDIDDDIIDIDDIIRHHOHHHHHHOHOHH"⟩
  | 10 => ⟨24,7,100,"OOOOOOOOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIIIIIIIDGOHHOHOOHOOHOOHOOHOOHOOOHOHOHHOHOOHOOHOHHORHODDDDIDIDDIDIIIDIDIDDDDDIDIIIIDIIIDIIDIDIIIIIDIIDIRHOHHHHHOHOOHOHOHOHOHOHOHOHOHHHOOHOOHHOOOOHOHOHOHO"⟩
  | 11 => ⟨24,7,28,"OOOOOOOOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIIIIIIIDGOHHOHOOHOOHOOHOOHOOHOOOHOHOHHOHOOHOOHOHOHGIDDIDIIIIDIDIDDIDDDIIIIIIIIIIIIIIIIIIIDDIDIIIIIIII"⟩
  | 12 => ⟨24,7,60,"OOOOOOOOOOOOOOOOOOOOOHOHHOOHOHHOOHHHHOHHHODDIDDIDIIIIDIDIDDIDDDIIIIIIIIIIIIIIIIIIIDDIDIIIIIIII"⟩
  | 13 => ⟨24,7,10,"OOOOOOOOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIIIIIIIDGOHHOHOOHOOHOOHOOHOOHOOOHOHOHHOHOOHOOHHOOOHHIDIRHOH"⟩
  | 14 => ⟨24,7,38,"OOOOOOOOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIIIIIIIDGOHHOHOOHOOHOOHOOHOOHOOOHOHOHHOHOOHOOHHHHOHODDIIIDIIIIIDIDIDDIDIDDDDIIDDIIIRHHHOOOOOOOHOHOOHHOHHHHHHHOHHHHH"⟩
  | 15 => ⟨24,7,102,"OOOOOOOOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIIIIIIIDGOHHOHOOHOOHOOHOOHOOHOOOHOHOHHOHOOHOOHHHHOHHIDDDIIDDDDDIIDDDIDIIIDIIIDIIIIDDDIIIDIIIIDIDIIIIIIIIIIIII"⟩
  | 16 => ⟨24,7,62,"OOOOOOOOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIIIIIIIDGOHHOHOOHOOHOOHOOHOOHOOOHOHOHHOHOOHOOHHHOOHHIDDDIDIDIDDIRHOOOOOHHIDIIIIIDIDIDDIDIDDDDIIDDIIIRHHHOOOOOOOHOHOOHHOHHHHHHHOHOOHO"⟩
  | 17 => ⟨24,7,126,"OOOOOOOOOOOOOOOOOOOOOHOHHOOHOHHOOHHHOHHOHHIDIDROOHODDIRDIDIIIIIDIDIDDIDIDDDDIIDDIIIRHHHOOOOOOOHOHOOHHOHHHHHHHOHOOHH"⟩
  | 18 => ⟨24,7,105,"OOOOOOOOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIIIIIIIDGOHHOHOOHOOHOOHOOHOOHOOOHOHOHHOHOOHOOOHOHHHHIDDIDIDIDIDDIIRHHOHHHHOOHHOHO"⟩
  | 19 => ⟨24,7,21,"OOOOOOOOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIIIIIIIDGOHHOHOOHOOHOOHOOHOOHOOOHOHOHHOHOOHOOOHHHHHHIDDDDIIDDDDIIDDDIDIIIDIIIDIIIIDDDIIIDIIIIDIDIIIIIIIIIIIII"⟩
  | 20 => ⟨24,7,71,"OOOOOOOOOOOOOOOOOOOOOHOHHOOHOHHOOHHOHHHHHHIIDDIDDDDDIIIDIIIDROOOHHHHOOOOHODDIIIIIDDIIDDDIDIIIIIIIIIIIIIII"⟩
  | 21 => ⟨38,7,56,"OOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOHOHHOOHOHHOOHHHHOHHHODDIDDIDIIIIDIDIDDIDDDIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIDDIDIIIIIIII"⟩
  | _ => ⟨38,7,87,"OOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIDGOHHOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOHOHOHOOOHOOHOOHHHOHHODDDDIDIIIIIIDDIDIDDIDIIIIIIIIIIIIIIIIII"⟩

private def base (i : Fin 23) : EarlySignedAffine := if (row i).depth=24 then
  ⟨461902534219399168,1314732507698036736⟩ else
  ⟨5732780294471415758848,21540577406124633882624⟩
private def lower (i : Fin 23) : EarlySignedAffine := if (row i).depth=24 then
  ⟨27531536473,78364164096⟩ else ⟨20855733217,78364164096⟩
private def site (i : Fin 23) : EarlySignedAffine :=
  ⟨(base i).seed/8-1,(base i).stride/8⟩
private def upper (i : Fin 23) : EarlySignedAffine :=
  ⟨9*(base i).seed-1,9*(base i).stride⟩
private def digits (s : String) : List ℕ := s.toList.map fun c =>
  match c with
  | 'D' => 0 | 'H' => 1 | 'O' => 2 | 'I' => 3 | 'G' => 4 | 'R' => 5 | _ => 6

/-- Checked binary residues inside the two exceptional ternary progressions. -/
def chargedClockThirteenBinaryRepairCovered (d j : ℕ) : Prop :=
  ∃ i : Fin 23, (row i).depth=d ∧ j%2^(row i).bits=(row i).residue

private def good (i : Fin 23) : Prop :=
  let r := row i
  0<(base i).seed ∧ 0<(lower i).seed ∧
  (base i).seed=2^r.depth*(lower i).seed ∧
  (base i).stride=2^r.depth*(lower i).stride ∧
  38*(lower i).seed<(base i).seed ∧ 38*(lower i).stride≤(base i).stride ∧
  (base i).seed=8*((site i).seed+1) ∧ (base i).stride=8*(site i).stride ∧
  earlySignedCheck (base i) (site i) 0 (r.depth+14,r.depth+11) (upper i) []=true ∧
  checkIntervalRoute ((site i).seed+(site i).stride*r.residue)
    ((site i).stride*2^r.bits) 8 38 (digits r.word)=true
private instance (i : Fin 23) : Decidable (good i) := by unfold good; infer_instance
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem allRows : ∀ i : Fin 23, good i := by decide +kernel

private theorem strip {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) (d u : ℕ) :
    P (2^d*u) ↔ P u := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,Nat.mul_comm (2^d) 2,Nat.mul_assoc]
    exact (hp _).trans (by simpa [shortcutStep] using ih)

/-- Every listed binary class is paid at the original parent, including its ternary charge. -/
theorem triplingClockThirteenChargedClassBinaryRepairs {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (d j : ℕ) (covered : chargedClockThirteenBinaryRepairCovered d j)
    (B : ℕ := if d=24 then 461902534219399168+1314732507698036736*j
      else 5732780294471415758848+21540577406124633882624*j)
    (below : TriplingAgreementBelowWith W P B)
    (baseEq : B=if d=24 then 461902534219399168+1314732507698036736*j
      else 5732780294471415758848+21540577406124633882624*j := by rfl) :
    P B ↔ P (9*B-1) := by
  obtain ⟨i,depth,residue⟩ := covered
  obtain ⟨positive,lowPositive,baseSeed,baseStride,lowSeed,lowStride,siteSeed,siteStride,join,route⟩ := allRows i
  have start : (base i).value j=B := by
    rw [baseEq]
    simp only [base,depth,EarlySignedAffine.value]
    split <;> rfl
  have finish : (upper i).value j=9*B-1 := by
    rw [←start]
    simp only [upper,EarlySignedAffine.value,Nat.mul_add,Nat.mul_assoc]
    omega
  have rawj : (row i).residue+2^(row i).bits*(j/2^(row i).bits)=j := by
    rw [←residue,Nat.mod_add_div]
  let k := j/2^(row i).bits
  have rawSite : (site i).seed+(site i).stride*(row i).residue+
      ((site i).stride*2^(row i).bits)*k=(site i).value j := by
    calc
      _ = (site i).seed+(site i).stride*((row i).residue+2^(row i).bits*k) := by ring
      _ = (site i).value j := by rw [rawj];rfl
  have rank : B≤W B := (extendedTriplingWeight_ge _).trans (hw.1 _)
  have siteBudget : 8*(site i).value j≤B := by
    rw [←start]
    change 8*((site i).seed+(site i).stride*j)≤(base i).seed+(base i).stride*j
    rw [siteSeed,siteStride]
    simp only [Nat.mul_add,Nat.mul_assoc]
    omega
  have budget : 8*((site i).seed+(site i).stride*(row i).residue+
      ((site i).stride*2^(row i).bits)*k)≤W B := by rw [rawSite];exact siteBudget.trans rank
  obtain ⟨y,pos,price,labels⟩ := TriplingOriginalBudgetBridge.interval_route_sound_of_budget hp hw route k budget below
  rw [rawSite] at labels
  have paid := labels.trans (TriplingInitialInterval38.initial_interval hp hw below pos (price.trans_le budget))
  have moved := earlySignedCheck_sound hp hw join j start.le below
  rw [finish] at moved
  have lowRaw : (base i).value j=2^(row i).depth*(lower i).value j := by
    simp only [EarlySignedAffine.value,Nat.mul_add,baseSeed,baseStride,Nat.mul_assoc]
  have lowPrice : 38*(lower i).value j<B := by
    rw [←start]
    simpa only [EarlySignedAffine.value,Nat.mul_add,←Nat.mul_assoc] using
      Nat.add_lt_add_of_lt_of_le lowSeed (Nat.mul_le_mul_right j lowStride)
  have lowPos : 0<(lower i).value j := by dsimp [EarlySignedAffine.value]; omega
  have low : P B ↔ P 1 := by
    rw [←start,lowRaw]
    exact (strip hp _ _).trans (TriplingInitialInterval38.initial_interval hp hw below lowPos (lowPrice.trans_le rank))
  exact low.trans (moved.trans paid).symm

#print axioms triplingClockThirteenChargedClassBinaryRepairs
end CollatzConjecture.TriplingClockThirteenBinaryRepairs
