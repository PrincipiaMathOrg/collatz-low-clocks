import Collatz.Community.Ledger.TriplingClockEightMiddleSigned
import Collatz.Community.Ledger.TriplingDyadicRankHighClocks
import Collatz.Community.Ledger.TriplingDyadicRankInterval
import Collatz.Community.Ledger.TriplingClockTenEvenProfiles

/-! Complete depth-three fifth-exponent clock-eight comparison, with every
purchase priced at the original parent. The finite cover includes all cofactors. -/
namespace CollatzConjecture.TriplingClockEightDepthThreeFifth
open TriplingAffineRoute TriplingAffinePairRoute TriplingClockNineZeroPriceBank
open private decode from Collatz.Community.Ledger.TriplingDyadicRankHighClocks
open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval
open private coordinates from Collatz.Community.Ledger.TriplingClockTenEvenProfiles
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
private def leaf (s : String) : TriplingDescentWords.Tree := .leaf (decode s)
private def book : TriplingDescentWords.Tree :=
(.two (.two (leaf "OHODDIRH") (.two (.two (leaf "IGHOHHHHII") (.two (.two (leaf "IGHOHHHOHHI") (leaf "OHHOHOH")) (leaf "OHHOHHIDI"))) (leaf "OHHH"))) (.two (.two (.two (leaf "IDIDIIDDGOOHOHHOROOHODDIRHOOHHIDII") (.two (.two (leaf "OOOHHHODDDDDDDDIIRHHOHOHHHOH") (leaf "OOOHHHHI")) (.two (leaf "IGHOOHHHHODDDDIDIDDIIRHHOHHI") (leaf "IGHOOHHHHH")))) (.two (.two (.two (.two (.two (leaf "OOOOOOOHODDIIIIIIIRH") (.three (leaf "OOOOOOOHHIDIIIIIIIOOOOOOOHOIDIIIIIIDDIDIDDGOOHHHHHOHHHHOHOIDIII") (leaf "OOOOOOOHHIDIIIIIIIOOOOOOOHOIDIIIIIIDGOHHOHOOOHDIIDDIIDDIDDDIIDIIIRHHHOHHOOHOOHOHOHOOOII") (leaf "OOOOOOOHHIDIIIIIIIOOOOOOOHOIDIIIIIIDDIDIDDGOOHHHHHOHHHHOHOIDIII"))) (.two (.two (leaf "IDIDIIDDGOOHOHHOHOHOOOOHODDIIIRHHHIIIID") (.two (leaf "DDIDGOHOOOHHHOOOOHODDIIIRHHHIIIIIID") (.two (.two (.two (leaf "DDIDGOHOOOHHHOOOOHODDIIIRHHHIIIIIID") (.two (leaf "IDIDIIDDGOOHOHHOHOHGHOOHHOHHHHHHIIIIIIIIIDDD") (leaf "IDDDIIDGOHHHGOHOHOHOOHOHHHOHHHHIIIIIIIIIIDDD"))) (leaf "DDIDGOHOOOHHHOOOOHODDIIIRHHHIIIIIID")) (leaf "DDIDGOHOOOHHHOOOOHODDIIIRHHHIIIIIID")))) (leaf "IDIDIIDDGOOHOHHOHOHOOOOHODDIIIRHHHIIIID"))) (.two (.three (leaf "OOOOOOHHIDIIIIIIOOOOOOHOIDIIIIIDDIDIDDGOOHHHHHOHHHHHOI") (leaf "OOOOOOHHIDIIIIIIOOOOOOHOIDIIIIIDDIDIDDGOOHHHHHOHHHHHOI") (leaf "OOOOOOHHIDIIIIIIOOOOOOHOIDIIIIIDGOHHOHOHHDDDDIIDDIDDDIIDIIIRHHHOHHOOHOOHOHOHHO")) (leaf "OOOOOOHODDIIIIIIRH"))) (.two (.three (leaf "OOOOOHHIDIIIIIOOOOOHOIDIIIIDGOHHOHHOIDDIIDIIDIDDDIIIGHOOOHOHHOOOOHHHOIDDDIIIRHHHOOHH") (leaf "OOOOOHHIDIIIIIOOOOOHOIDIIIIDGOHHOHHOIDDIIDIIDIDDDIIIGHOOOHOHHOOOOHHHOIDDDIIIRHHHOOHH") (.three (leaf "OOOOOHHIDIIIIIOOOOOHOIDIIIIDDDDIDDDDIIDROOOOHHOOHOHOOOOHHOIIDIIDDIDDDIIDIIIRHHHOHHOOHOOHOHOOH") (leaf "OOOOOHHIDIIIIIOOOOOHOIDIIIIDDDDIDDDDIIDROOOOHHOOHOHOOOOHHOIIDIIDDIDDDIIDIIIRHHHOHHOOHOOHOHOOHDIDDDDDDDDIIIIIDIRHOHHOHOHHOOOOHHOODDDDDDIIDDDIDDIIRHHOHHHOHOHOHHHHHDIDDDDDDDDIIDIIDDDHHHOOHOOHHHH") (leaf "OOOOOHHIDIIIIIOOOOOHODDIIIIIIGHOOHOOOOIIIDDIIDDIDIDIDDIIIRHHHOOOHOOHHHHHHHHOHDIDDDDDDDDIIDIIDDDHHHOOHOOHHHH"))) (leaf "OOOOOHODDIIIIIRH"))) (.two (leaf "OOOOHODDIIIIRH") (.three (.three (leaf "OOOOHHIDIIIIOOOOHODDIIIIIGHOOHOHOIDDDIIDDIDIDIDDIIIRHHHOOOHOOHHHHHHHOOIIDDDDDDDIIDIIDDDHHHOOHOOHHHH") (leaf "OOOOHHIDIIIIOOOOHOIDIIIDGOHHOOOIIIIDIIDIDDDIIIGHOOOHOHHOOOOHOOIIDIIIRHHHOHHIDIDDIDDDIDIDGOHOHHHHHHOHHHDIDDDIDIDDGOOHHHHHHHHIDIDIIDDIDDDIRHOOHOHHHHOHOOIIDDDDDDDIIDIIDDDHHHOOHOOHHHH") (leaf "OOOOHHIDIIIIOOOOHOIDIIIDGOHHOOOIIIIDIIDIDDDIIIGHOOOHOHHOOOOHOOIIDIIIRHHHOHHDDIIIDIIDDDIDIDDGOOHHHHHHHOHOOHHHDIDDDIDIDDGOOHHHHHHHHIDIDIIDDIDDDIRHOOHOHHHHOHOOIIDDDDDDDIIDIIDDDHHHOOHOOHHHH")) (leaf "OOOOHHIDIIIIOOOOHOIDIIIDGOHHOOOIIIIDIIDIDDDIIIGHOOOHOHHOOOOHOOIIDIIIRHHHOHH") (leaf "OOOOHHIDIIIIOOOOHOIDIIIDGOHHOOOIIIIDIIDIDDDIIIGHOOOHOHHOOOOHOOIIDIIIRHHHOHH"))))) (.two (.two (leaf "IDIDIIDDGOOHOHHOROOHHHHI") (.two (leaf "OOHHHODDDDDDIDIRHOHOHHH") (leaf "OOHHHHID"))) (leaf "OOHODDIIRH"))))
private def test (a s _ : ℕ) (p : List ℕ) : Bool :=
  accepts rule (.interval p []) (6616+36864*a,36864*s) (785+4374*a,4374*s) (1,0)
private theorem checked : TriplingDescentWords.accepts test 0 book 0 1=true := by decide +kernel

/-- This whole progression is funded at any original parent with the displayed
budget. There is no auxiliary-parent induction hypothesis. -/
theorem receiver {P : ℕ→Prop} {base : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {parent : ℕ} (k : ℕ)
    (room : 6616+36864*k≤rank base parent)
    (below : TriplingAgreementBelowWith (rank base) P parent) :
    P (785+4374*k)↔P 1 := by
  obtain ⟨a,s,j,p,t,ok⟩:=TriplingDescentWords.covers_tree book 0 1 k checked
  simp only [zero_add,one_mul] at t
  have bvalue : value (6616+36864*a,36864*s) j=6616+36864*k := by
    rw [t];dsimp only [value];ring
  have vvalue : value (785+4374*a,4374*s) j=785+4374*k := by
    rw [t];dsimp only [value];ring
  have hit:=sound hp (prices hb) below
    (fun n pos cost => initial_interval hp (prices hb) below pos cost)
    (.interval p []) _ _ _ j (bvalue ▸ room) ok
  rw [vvalue] at hit
  simpa only [value,zero_mul,Nat.add_zero] using hit

/-- Both cofactors are funded for the entire physical depth-three, exponent-five row. -/
theorem cofactors {P : ℕ→Prop} {base : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {u v : ℕ}
    (odd : Odd v) (adm : (8*u)%9=1) (shape : 243*u=1+256*v)
    (below : TriplingAgreementBelowWith (rank base) P (8*u)) :
    (P u↔P 1) ∧ (P v↔P 1) := by
  have vm := Nat.odd_iff.mp odd
  have um : 243*u ≡ 243*315 [MOD 512] := by change (243*u)%512=(243*315)%512;omega
  have ur : u%512=315 := um.cancel_left_of_coprime (by decide)
  have nine : 8*u ≡ 8*8 [MOD 9] := by change (8*u)%9=(8*8)%9;omega
  have un : u%9=8 := nine.cancel_left_of_coprime (by decide)
  obtain ⟨k,uk⟩:=coordinates (q:=u) (M:=512) (N:=9) (r:=827) (by decide) (by decide) ur un
  change u=827+4608*k at uk
  have vk : v=785+4374*k := by clear * -shape uk;omega
  have bk : 8*u=6616+36864*k := by omega
  have floor := (extendedTriplingWeight_ge (8*u)).trans ((hb.1 _).trans (bounds hb _).1)
  have funded : P (262+1458*k)↔P 1 := by
    have h:=labels hp (shortcutFork_halvings 1 (131+729*k))
    rw [show 2^1*(131+729*k)=262+1458*k by omega] at h
    exact h.trans (initial_interval hp (prices hb) below (by omega)
      ((show 38*(131+729*k)<8*u by clear * -uk;omega).trans_le floor))
  have low := TriplingClockEightPairReduction.middle_labels (D:=5) hp (Or.inr rfl) shape
    (show 3*(262+1458*k)=v+1 by omega)
  exact ⟨low.trans funded,by rw [vk];exact receiver hp hb k (bk ▸ floor) below⟩

/-- The full parent comparison, with no residual cofactor or price guard. -/
theorem agreement {P : ℕ→Prop} {base : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {u v : ℕ}
    (odd : Odd v) (adm : (8*u)%9=1) (shape : 243*u=1+256*v)
    (below : TriplingAgreementBelowWith (rank base) P (8*u)) :
    P (8*u)↔P (9*(8*u)-1) := by
  obtain ⟨pu,pv⟩:=cofactors hp hb odd adm shape below
  have up := triplingUpperHalving_upperLabel hp (h:=3) (d:=5) (v:=v)
    (show 0<u by omega) (by decide : 2≤8) (Or.inl rfl) shape
  have lo := labels hp (shortcutFork_halvings 3 u)
  exact lo.trans (pu.trans (pv.symm.trans up.symm))

#print axioms receiver
#print axioms cofactors
#print axioms agreement
end CollatzConjecture.TriplingClockEightDepthThreeFifth
