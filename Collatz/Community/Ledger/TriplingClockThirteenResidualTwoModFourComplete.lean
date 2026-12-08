import Collatz.Community.Ledger.TriplingClockFourCofactors
import Collatz.Community.Ledger.TriplingClockThirteenDepthZeroPhaseThreeResidual

/-! Complete original-rank return for the physical residual parameter j=2 modulo 4.
The exceptional word uses the supplied native gate at 6X−5; all subsequent edges
on that word are ordinary forward or inverse shortcut edges. -/
namespace CollatzConjecture.TriplingClockThirteenResidualTwoModFourComplete
open TriplingDescentWords TriplingClockThirteenDepthZeroPhaseThreeResidual
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000
private def word (s : String) : Tree := .leaf (s.toList.map fun c =>
  match c with
  | 'D' => 0 | 'H' => 1 | 'O' => 2 | 'I' => 3 | 'G' => 4 | 'R' => 5 | _ => 6)

private def w0 := word "ODGOHHIDIIOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOHHHODDIDDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIDDIDIRHOHOHOHHH"
private def w1 := word "ODGOHHIDIIOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOHHOHODDIIDDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIDDIDIRHOHOHOHHH"
private def w2 := word "ODGOHHIDIIOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOHHORDIDIIIIIIIII"
private def w3 := word "ODGOHHIDIIOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOHHHHIDGOHHIDIIDIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIDDIIIDIIGHOHOOHHHHHHI"
private def w4 := word "ODGOHHIDIIOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOHHOHHODDDDIDIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDDIIDIRHOHHHOOHOHH"
private def w5 := word "ODGOHHIDIIOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOHHHHHHIDIDDDIDIIDIIDIIDIIDIIDIIDIIDIIDIDDIIDGOHHHHHOHHHHI"
private def w6 := word "ODGOHHIDIIOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOHHHHHODDIIDDIIIIIIIIIII"
private def w7 := word "ODGOHHIDIIOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOHHOHHHODDIDDDDIIIIIIIIIIIIIIIII"
private def w8 := word "ODGOHHIDIIOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOHHOHHHGIDDIDIIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIDDIIIIRHH"
private def w9 := word "ODGOHHIDIIOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOHHORHHHI"
private def w10 := word "ODGOHHIDIIOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOHHORHHHH"
private def w11 := word "ODGOHHIDIIOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOHHOHHHHHHI"
private def w12 := word "ODGOHHIDIIOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOHHOHHHHHODDIIDIDDDIIIIIIIIIII"
private def w13 := word "ODGOHHIDIIOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOHHOOOOHHOOHHHODDIDDIDIDIDDDDIIIIIIIIIIIIIIIIIIIIII"
private def w14 := word "ODGOHHIDIIGHOHOOOOHOOOHHHOOOOHOOOHHHOOOOHOOOHHHOOOOHOOOHHHOOOOHOOOOHOHOHOOHOHHHOHHHHIIIII"
private def routes : Tree := (.two (.two (.two w1 (.two (.two (.two (.two w11 w12) w8) w7) w4)) (.two w2 (.two w2 (.two (.two w9 (.two w9 (.two w9 (.two w9 (.two w9 (.two (.two w13 w9) w9)))))) (.two (.two (.two w10 (.two (.two (.two w10 (.two w10 (.two (.two w10 (.two w10 (.two (.two w10 (.two (.two (.two (.two w10 (.two w10 (.two (.two (.two (.two (.two w10 (.two (.two (.two (.two w10 (.two w10 (.two w10 (.two (.two (.two (.two (.two w10 (.two (.two w10 (.two w10 w14)) w10)) w10) w10) w10) w10)))) w10) w10) w10)) w10) w10) w10) w10))) w10) w10) w10)) w10))) w10))) w10) w10)) w10) w10))))) (.two w0 (.two w3 (.two w5 w6))))
private def parentForm (a s : ℕ) : TriplingClockFourCofactors.Form :=
  (1856362122510240297066084883+2823366561775568012263292928*a,2823366561775568012263292928*s)
private def startForm (a s : ℕ) : TriplingClockFourCofactors.Form :=
  (165196287513423483466940415+251249294865037729606926336*a,251249294865037729606926336*s)
private def check (a s _ : ℕ) (w : List ℕ) : Bool :=
  TriplingClockFourCofactors.checkRelativeRoute (parentForm a s) (startForm a s) 38 w

private theorem verified : accepts check 0 routes 0 1 = true := by decide +kernel

/-- Every member of j=2 modulo 4 is paid at its original physical parent,
for every shortcut-invariant predicate and compatible raised weight. -/
theorem triplingClockThirteenResidualEntireTwoModFour {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (j : ℕ) (row : j%4=2) (below : TriplingAgreementBelowWith W P (residualParent13 j)) :
    P (residualParent13 j) ↔ P (9*residualParent13 j-1) := by
  let l := j/4
  let k := 3015671397721735913997+4786794979138807529472*j
  have hj : j=2+4*l := by dsimp [l]; omega
  have raw : residualParent13 j=96787+147456*k := by unfold residualParent13; dsimp [k]; omega
  have target := triplingClockThirteenDepthZeroPhaseThreeSingleLabel hp hw k (by rwa [←raw])
  rw [←raw] at target
  apply target.mpr
  obtain ⟨a,s,t,w,h,ok⟩ := covers_tree routes 0 1 l verified
  have rep : l=a+s*t := by simpa using h
  have parent : TriplingClockFourCofactors.value (parentForm a s) t=residualParent13 j := by
    unfold TriplingClockFourCofactors.value parentForm residualParent13
    simp only
    rw [hj,rep]; ring
  have start : TriplingClockFourCofactors.value (startForm a s) t=27*(319+486*k) := by
    unfold TriplingClockFourCofactors.value startForm
    simp only
    dsimp [k]
    rw [hj,rep]; ring
  obtain ⟨y,pos,fee,labels⟩ := TriplingClockFourCofactors.relative_route_sound hp hw
    (parent:=parentForm a s) (start:=startForm a s) (fee:=38) (w:=w) ok t (by rwa [parent])
  rw [parent] at fee
  rw [start] at labels
  exact labels.trans (TriplingInitialInterval38.initial_interval hp hw below pos
    (fee.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _))))

#print axioms triplingClockThirteenResidualEntireTwoModFour
end CollatzConjecture.TriplingClockThirteenResidualTwoModFourComplete
