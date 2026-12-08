import Collatz.Community.Ledger.TriplingClockThirteenDepthThirtyThreeBinaryPhases

/-! A complete binary slice of the remaining depth-thirty-nine charge.
On each of its two parity classes, both neighbors of the signed head
have routes to the original initial interval. -/
namespace CollatzConjecture.TriplingClockThirteenDepthThirtyNineSignedNeighbors
open TriplingClockThirteenAdaptiveInterval

def parent (j : ℕ) := 1156398064150664338997248+1163191179930730229661696*j

private def row0 : Row := ⟨⟨5809162783873585257644032,37222117757783367349174272⟩,⟨2904581391936792628822012,18611058878891683674587136⟩,⟨672243255989140144179707,4307387926151115532621494⟩,(53,52),(56,0),
  "HII",
  "IDDIIDDIIIDIIDDIIIIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDDGOOHOHHHHOHHOHOOHOOHOOHOOHOOHOOHOOHOOHHOOHHOHOHHOOOHHOOHODDIIIDDIDIDIDIIDIIDDDIIDDDIIDIRHOHHHOHOHOHHOHOOHOHHOHHOHOOOO"⟩

private def row1 : Row := ⟨⟨24420221662765268932231168,37222117757783367349174272⟩,⟨12210110831382634466115580,18611058878891683674587136⟩,⟨2825937219064697910490454,4307387926151115532621494⟩,(53,52),(56,0),
  "ODDIIDDDIIIIDIDDDIIDIDIIIIDDDIIIDIIIIDDDIIIDIIIIDDDIIDDIIIIRHHHHOHHHHHHHHHHHHHHHHHHHHHHHHHHHHHHHHHHOOHOHHHHOOHOOOOHOH",
  "IDDIIDDIIIDIIDDIIIIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDDGOOHOHHHHOHHOHOOHOOHOOHOOHOOHOOHOOHOOHHOOHHOHOHHOOOHHOOHHI"⟩

set_option maxHeartbeats 1700000 in
private theorem checked : row0.Valid ∧ row1.Valid := by decide +kernel

/-- On the charge progression the index class four modulo sixteen is funded. -/
theorem depthThirtyNineFour {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (parent j)) (guard : j%16=4) :
    P (parent j) ↔ P (9*parent j-1) := by
  obtain ⟨ok0,ok1⟩ := checked
  have sides : j%32=4 ∨ j%32=20 := by clear * - guard;omega
  rcases sides with q|q
  · have div:=Nat.mod_add_div j 32
    rw [q] at div
    have coord : row0.parent.value (j/32)=parent j := by
      dsimp only [row0,parent,EarlySignedAffine.value];rw [←div];omega
    rw [←coord] at below ⊢
    exact funded hp hw ok0 _ below
  · have div:=Nat.mod_add_div j 32
    rw [q] at div
    have coord : row1.parent.value (j/32)=parent j := by
      dsimp only [row1,parent,EarlySignedAffine.value];rw [←div];omega
    rw [←coord] at below ⊢
    exact funded hp hw ok1 _ below

/-- Original physical coordinates of the signed slice. -/
theorem depthThirtyNinePhysicalFour {P : ℕ→Prop} {W : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {B u v : ℕ} (base : B=2^39*u) (physical : 3^41*u=1+2^13*v) (odd : Odd v)
    (charge : B%129140163=48427570) (guard : (B/1163191179930730229661696)%16=4)
    (below : TriplingAgreementBelowWith W P B) : P B ↔ P (9*B-1) := by
  have eq : 3^41*u ≡ 3^41*10571 [MOD 16384] := by
    change (3^41*u)%16384=8193
    rw [physical];obtain ⟨t,ht⟩:=odd;clear * - ht;omega
  have ue:=Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 16384 (3^41)) eq
  have bin : B ≡ 1156398064150664338997248 [MOD 9007199254740992] := by rw [base];exact (ue.mul_left' (2^39)).trans (by decide)
  have tri : B ≡ 1156398064150664338997248 [MOD 129140163] := charge
  have comb:=(Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 9007199254740992 129140163)).mp ⟨bin,tri⟩
  change B%1163191179930730229661696=1156398064150664338997248 at comb
  let j:=B/1163191179930730229661696
  have coord : B=parent j := by unfold parent j;rw [←comb,Nat.mod_add_div]
  rw [coord] at below ⊢
  exact depthThirtyNineFour hp hw j below guard

#print axioms depthThirtyNinePhysicalFour
end CollatzConjecture.TriplingClockThirteenDepthThirtyNineSignedNeighbors
