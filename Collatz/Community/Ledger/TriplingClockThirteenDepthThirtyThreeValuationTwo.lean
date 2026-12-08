import Collatz.Community.Ledger.TriplingClockThirteenDepthThirtyThreeBinaryPhases

/-! The two subprogressions of the remaining 2-adic valuation-two phase
are paid by a direct route and a pair of signed-neighbor routes. -/
namespace CollatzConjecture.TriplingClockThirteenDepthThirtyThreeValuationTwo
open TriplingClockThirteenDepthThirtyThreeBinaryPhases TriplingClockThirteenAdaptiveInterval
open TriplingAffineRoute

private def b11 : Form := (200142288673381518671872,581595589965365114830848)
private def up11 : Form := (1801280598060433668046847,5234360309688286033477632)
private def direct : String := "OOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOHHHHHHHHHHHHHODDIIDDIDIIDDIDIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIDDGOOHOOOHHHOOOOHOOOHHHOOOOHOOOHHHOHOHOHOOHHOHOOHHHOHODDIDDIDIDDIRDIDIDDIDIIIIIIIIIIIII"

private def row27 : Row := ⟨⟨490940083656064076087296,581595589965365114830848⟩,⟨245470041828032038043644,290797794982682557415424⟩,⟨7481438403203567771339,8862938119652501095929⟩,(47,46),(51,0),
  "","IIDIDDDDDDDIDDIIDIDIIIIIIIIIIIIIIIIII"⟩

private def digits (w : String) := w.toList.map (fun c =>
  match c with
  | 'D' => 0 | 'H' => 1 | 'O' => 2 | 'I' => 3 | 'G' => 4 | 'R' => 5 | _ => 6)

set_option maxHeartbeats 1500000 in
private theorem checked : row27.Valid ∧ TriplingClockFourCofactors.checkRelativeRoute b11 up11 38 (digits direct)=true := by
  decide +kernel

private theorem strip {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (e u : ℕ) : P (2^e*u) ↔ P u := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ',Nat.mul_assoc];exact (hp _).trans (by simpa [shortcutStep] using ih)

private theorem direct11 {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (value b11 j)) :
    P (value b11 j) ↔ P (9*value b11 j-1) := by
  obtain ⟨y,yp,fee,eq⟩ := TriplingClockFourCofactors.relative_route_sound hp hw checked.2 j below
  let B:=value b11 j
  have rank : B≤W B := (extendedTriplingWeight_ge _).trans (hw.1 _)
  have small := TriplingInitialInterval38.initial_interval hp hw below yp (fee.trans_le rank)
  have upper : value up11 j=9*B-1 := by dsimp [up11,b11,B,value];omega
  change P (value up11 j) ↔ P y at eq
  rw [upper] at eq
  have origin : B=2^6*(B/64) := by dsimp [B,b11,value];omega
  have bp : 0<B := by dsimp [B,b11,value];omega
  have first := strip hp 6 (B/64)
  rw [←origin] at first
  have lower := TriplingInitialInterval38.initial_interval hp hw below
    (by clear * - origin bp;omega : 0<B/64)
    ((by clear * - origin bp;omega : 38*(B/64)<B).trans_le rank)
  exact first.trans (lower.trans (small.symm.trans eq.symm))

/-- Complete the missing native-head class four modulo sixteen. -/
theorem lastValuationTwo {P : ℕ→Prop} {W : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (parent j)) (phase : nativeHead j%16=4) :
    P (parent j) ↔ P (9*parent j-1) := by
  have mod : nativeHead j%16=(1+9*j)%16 := by unfold nativeHead;rw [Nat.add_mod,Nat.mul_mod];norm_num
  have choices : j%32=11 ∨ j%32=27 := by rw [mod] at phase;clear * - phase;omega
  rcases choices with q|q
  · have val := Nat.mod_add_div j 32
    rw [q] at val
    have coord : value b11 (j/32)=parent j := by dsimp [value,b11,parent];rw [←val];omega
    rw [←coord] at below ⊢
    exact direct11 hp hw _ below
  · have val := Nat.mod_add_div j 32
    rw [q] at val
    have coord : row27.parent.value (j/32)=parent j := by dsimp [EarlySignedAffine.value,row27,parent];rw [←val];omega
    rw [←coord] at below ⊢
    exact funded hp hw checked.1 _ below

/-- All native valuations at least two and one odd modulo-eight class. -/
theorem evenAndOddPhases {P : ℕ→Prop} {W : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (parent j))
    (phase : nativeHead j%4=0 ∨ nativeHead j%8=5) : P (parent j) ↔ P (9*parent j-1) := by
  by_cases last : nativeHead j%16=4
  · exact lastValuationTwo hp hw j below last
  · apply depthThirtyThreePaidHeadPhases hp hw j below
    clear * - phase last
    omega

/-- Original physical coordinates for the residual on which the signed
phase comparison is applied. -/
theorem physicalEvenAndOddPhases {P : ℕ→Prop} {W : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {B u v : ℕ} (base : B=2^33*u) (physical : 3^35*u=1+2^13*v) (odd : Odd v)
    (charge : B%129140163=48427570)
    (guard : let X:=nativeHead (B/18174862186417659838464)
             X%4=0 ∨ X%8=5)
    (below : TriplingAgreementBelowWith W P B) : P B ↔ P (9*B-1) := by
  have eq : 3^35*u ≡ 3^35*5779 [MOD 16384] := by
    change (3^35*u)%16384=8193
    rw [physical]
    obtain ⟨t,ht⟩ := odd
    clear * - ht;omega
  have ue := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 16384 (3^35)) eq
  have bin : B ≡ 218804622787260448768 [MOD 140737488355328] := by
    rw [base]
    exact (ue.mul_left' (2^33)).trans (by decide)
  have tri : B ≡ 218804622787260448768 [MOD 129140163] := charge
  have comb := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 140737488355328 129140163)).mp ⟨bin,tri⟩
  change B%18174862186417659838464=218804622787260448768 at comb
  let j:=B/18174862186417659838464
  have coord : B=parent j := by unfold parent j;rw [←comb,Nat.mod_add_div]
  rw [coord] at below ⊢
  exact evenAndOddPhases hp hw j below guard

#print axioms physicalEvenAndOddPhases

end CollatzConjecture.TriplingClockThirteenDepthThirtyThreeValuationTwo
