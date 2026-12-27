import Collatz.Community.Ledger.Row314RebookedFootprints
import Collatz.Community.Ledger.FifthShieldNovelty

namespace CollatzConjecture.FifthShieldRebooked
open FifthShieldContacts (b d h)
open Row314RebookedFootprints (Shield)
open Row314FlexibleCriterion (Here)
open Row314LocalizedFootprints (LowDonors GradedDonors Checked)
open Row314OwnOneFullGradeTable (grade)
open Row314FootRank (b6561_191 b729_278)
open Row314TariffBottom (Tight parent)
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 35000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1600

theorem shield (t : ℕ) : Shield (b t) ∧ Shield (d t) := by
  obtain ⟨_,_,_,_,_,_,br,dr,brow,drow⟩:=FifthShieldContacts.source t
  constructor
  · apply Shield.seed
    apply Or.inl
    exact ⟨brow,b6561_191,.of6561_191,by decide +kernel,
      b6561_191[18]'(by decide +kernel),List.getElem_mem (by decide +kernel),br⟩
  · apply Shield.seed
    apply Or.inl
    exact ⟨drow,b729_278,.of729_278,by decide +kernel,
      b729_278[8]'(by decide +kernel),List.getElem_mem (by decide +kernel),dr⟩

private theorem live_h1 (x : ℕ) (row : x%576=82) : Live x := by
  have eq : x=82+576*(x/576) := by omega
  refine ⟨Or.inr (Or.inr ⟨2*(x/576),by omega,?_⟩),Or.inr (by omega)⟩
  rintro (⟨a,ha⟩|⟨a,ha⟩|⟨g,w,ha,_⟩)
  · omega
  · omega
  · have dv : 64∣4^(g+11)*w := dvd_mul_of_dvd_left
        (show (4:ℕ)^3∣4^(g+11) from Nat.pow_dvd_pow 4 (by omega)) _
    omega

private theorem price {x : ℕ} (row : x%576=82) (seed : Shield x) (L : ℕ) :
    Here Shield L x=2^30*x := by
  rw [show Here Shield L x=Row314FlexiblePrice.price Shield LowDonors GradedDonors grade x*x from
    ThreeRow314Price.at_open314 (live_h1 x row) (by omega)]
  rw [Row314FlexiblePrice.at_low grade row seed] <;> rfl

theorem actual (L t : ℕ) : Here Shield L (b t)=2^30*b t ∧
    Here Shield L (d t)=2^30*d t ∧ 598*Here Shield L (d t)<Here Shield L (b t) ∧ Here Shield L (b t)<599*Here Shield L (d t) := by
  obtain ⟨_,_,_,_,_,cheap,_,_,br,dr⟩:=FifthShieldContacts.source t
  obtain ⟨bs,ds⟩:=shield t
  have a:=price br bs L
  have c:=price dr ds L
  refine ⟨a,c,?_⟩
  rw [a,c]
  have bounds : 598*d t<b t ∧ b t<599*d t := by unfold b d;omega
  omega

theorem paid {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (L t : ℕ)
    (below : TriplingAgreementBelowWith (Here Shield L) P (b t)) : Q P (b t) := by
  obtain ⟨_,_,_,pos,res,_⟩:=FifthShieldContacts.source t
  apply FifthShieldContacts.purchase inv t
  exact below (d t) pos res (by have fee:=(actual L t).2.2.1;omega)

theorem clear_six (t : ℕ) : ¬Row314CompSixCuts.Six (h t) := by
  rintro ⟨u,a|a|a|a|a|a⟩ <;> (unfold h at a;omega)
private theorem old_length : RebookedCrossedCuts.oldOne.length=307 := by decide +kernel

private def oldAt (i : Fin 307) : ℕ×ℕ :=
  RebookedCrossedCuts.oldOne[i.val]'(by simpa only [old_length] using i.isLt)

private theorem at_mem (i : Fin 307) : oldAt i∈RebookedCrossedCuts.oldOne :=
  List.getElem_mem (by simpa only [old_length] using i.isLt)

theorem clear_of_test {x : ℕ} (even : x%2=0)
    (test : ∀ a m,(a,m)∈RebookedCrossedCuts.oldOne → x%m≠a%m) : ¬Checked x := by
  have eqoff {a m t : ℕ} (eq : x=a+m*t) (mem : (a,m)∈RebookedCrossedCuts.oldOne) : False :=
    test _ _ mem (by rw [eq];simp)
  have modoff {a m : ℕ} (eq : x%m=a) (mem : (a,m)∈RebookedCrossedCuts.oldOne) (small : a < m) : False :=
    test _ _ mem (eq.trans (Nat.mod_eq_of_lt small).symm)
  rintro (c|s|inside|⟨v,eq,_⟩)
  · obtain ⟨v,shape⟩:=c
    rcases shape with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq
    · exact eqoff eq (at_mem 108)
    · exact eqoff eq (at_mem 109)
    · exact eqoff eq (at_mem 110)
    · exact eqoff eq (at_mem 111)
    · exact eqoff eq (at_mem 112)
    · exact eqoff eq (at_mem 113)
    · exact eqoff eq (at_mem 114)
    · exact eqoff eq (at_mem 115)
    · exact eqoff eq (at_mem 116)
    · exact eqoff eq (at_mem 117)
    · exact eqoff eq (at_mem 118)
    · exact eqoff eq (at_mem 119)
    · exact eqoff eq (at_mem 120)
    · exact eqoff eq (at_mem 121)
    · exact eqoff eq (at_mem 122)
    · exact eqoff eq (at_mem 123)
    · exact eqoff eq (at_mem 124)
    · exact eqoff eq (at_mem 125)
    · exact eqoff eq (at_mem 126)
    · exact eqoff eq (at_mem 127)
    · exact eqoff eq (at_mem 128)
    · exact eqoff eq (at_mem 129)
    · exact eqoff eq (at_mem 130)
  · obtain ⟨v,shape⟩:=s
    rcases shape with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq
    · exact eqoff eq (at_mem 131)
    · exact eqoff eq (at_mem 132)
    · exact eqoff eq (at_mem 133)
    · exact eqoff eq (at_mem 134)
    · exact eqoff eq (at_mem 135)
    · exact eqoff eq (at_mem 136)
    · exact eqoff eq (at_mem 137)
    · exact eqoff eq (at_mem 138)
    · exact eqoff eq (at_mem 139)
    · exact eqoff eq (at_mem 140)
    · exact eqoff eq (at_mem 141)
    · exact eqoff eq (at_mem 142)
    · exact eqoff eq (at_mem 143)
    · exact eqoff eq (at_mem 144)
    · exact eqoff eq (at_mem 145)
    · exact eqoff eq (at_mem 146)
    · exact eqoff eq (at_mem 147)
    · exact eqoff eq (at_mem 148)
    · exact eqoff eq (at_mem 149)
    · exact eqoff eq (at_mem 150)
    · exact eqoff eq (at_mem 151)
    · exact eqoff eq (at_mem 152)
    · exact eqoff eq (at_mem 153)
    · exact eqoff eq (at_mem 154)
    · exact eqoff eq (at_mem 155)
    · exact eqoff eq (at_mem 156)
    · exact eqoff eq (at_mem 157)
    · exact eqoff eq (at_mem 158)
    · exact eqoff eq (at_mem 159)
    · exact eqoff eq (at_mem 160)
    · exact eqoff eq (at_mem 161)
    · exact eqoff eq (at_mem 162)
    · exact eqoff eq (at_mem 163)
    · exact eqoff eq (at_mem 164)
    · exact eqoff eq (at_mem 165)
    · exact eqoff eq (at_mem 166)
    · exact eqoff eq (at_mem 167)
    · exact eqoff eq (at_mem 168)
    · exact eqoff eq (at_mem 169)
    · exact eqoff eq (at_mem 170)
    · exact eqoff eq (at_mem 171)
    · exact eqoff eq (at_mem 172)
    · exact eqoff eq (at_mem 173)
    · exact eqoff eq (at_mem 174)
    · exact eqoff eq (at_mem 175)
    · exact eqoff eq (at_mem 176)
    · exact eqoff eq (at_mem 177)
    · exact eqoff eq (at_mem 178)
    · exact eqoff eq (at_mem 179)
    · exact eqoff eq (at_mem 180)
    · exact eqoff eq (at_mem 181)
    · exact eqoff eq (at_mem 182)
    · exact eqoff eq (at_mem 183)
    · exact eqoff eq (at_mem 184)
    · exact eqoff eq (at_mem 185)
    · exact eqoff eq (at_mem 186)
    · exact eqoff eq (at_mem 187)
    · exact eqoff eq (at_mem 188)
    · exact eqoff eq (at_mem 189)
    · exact eqoff eq (at_mem 190)
    · exact eqoff eq (at_mem 191)
    · exact eqoff eq (at_mem 192)
    · exact eqoff eq (at_mem 193)
    · exact eqoff eq (at_mem 194)
    · exact eqoff eq (at_mem 195)
    · exact eqoff eq (at_mem 196)
    · exact eqoff eq (at_mem 197)
    · exact eqoff eq (at_mem 198)
    · exact eqoff eq (at_mem 199)
    · exact eqoff eq (at_mem 200)
    · exact eqoff eq (at_mem 201)
    · exact eqoff eq (at_mem 202)
    · exact eqoff eq (at_mem 203)
    · exact eqoff eq (at_mem 204)
    · exact eqoff eq (at_mem 205)
    · exact eqoff eq (at_mem 206)
    · exact eqoff eq (at_mem 207)
    · exact eqoff eq (at_mem 208)
    · exact eqoff eq (at_mem 209)
    · exact eqoff eq (at_mem 210)
    · exact eqoff eq (at_mem 211)
    · exact eqoff eq (at_mem 212)
    · exact eqoff eq (at_mem 213)
    · exact eqoff eq (at_mem 214)
    · exact eqoff eq (at_mem 215)
    · exact eqoff eq (at_mem 216)
    · exact eqoff eq (at_mem 217)
    · exact eqoff eq (at_mem 218)
    · exact eqoff eq (at_mem 219)
    · exact eqoff eq (at_mem 220)
    · exact eqoff eq (at_mem 221)
    · exact eqoff eq (at_mem 222)
    · exact eqoff eq (at_mem 223)
    · exact eqoff eq (at_mem 224)
    · exact eqoff eq (at_mem 225)
    · exact eqoff eq (at_mem 226)
    · exact eqoff eq (at_mem 227)
    · exact eqoff eq (at_mem 228)
    · exact eqoff eq (at_mem 229)
    · exact eqoff eq (at_mem 230)
    · exact eqoff eq (at_mem 231)
    · exact eqoff eq (at_mem 232)
    · exact eqoff eq (at_mem 233)
    · exact eqoff eq (at_mem 234)
    · exact eqoff eq (at_mem 235)
    · exact eqoff eq (at_mem 236)
    · exact eqoff eq (at_mem 237)
    · exact eqoff eq (at_mem 238)
    · exact eqoff eq (at_mem 239)
    · exact eqoff eq (at_mem 240)
    · exact eqoff eq (at_mem 241)
    · exact eqoff eq (at_mem 242)
    · exact eqoff eq (at_mem 243)
    · exact eqoff eq (at_mem 244)
    · exact eqoff eq (at_mem 245)
    · exact eqoff eq (at_mem 246)
    · exact eqoff eq (at_mem 247)
    · exact eqoff eq (at_mem 248)
    · exact eqoff eq (at_mem 249)
    · exact eqoff eq (at_mem 250)
    · exact eqoff eq (at_mem 251)
    · exact eqoff eq (at_mem 252)
    · exact eqoff eq (at_mem 253)
    · exact eqoff eq (at_mem 254)
    · exact eqoff eq (at_mem 255)
    · exact eqoff eq (at_mem 256)
    · exact eqoff eq (at_mem 257)
    · exact eqoff eq (at_mem 258)
    · exact eqoff eq (at_mem 259)
    · exact eqoff eq (at_mem 260)
    · exact eqoff eq (at_mem 261)
    · exact eqoff eq (at_mem 262)
    · exact eqoff eq (at_mem 263)
    · exact eqoff eq (at_mem 264)
    · exact eqoff eq (at_mem 265)
    · exact eqoff eq (at_mem 266)
    · exact eqoff eq (at_mem 267)
    · exact eqoff eq (at_mem 268)
    · exact eqoff eq (at_mem 269)
    · exact eqoff eq (at_mem 270)
    · exact eqoff eq (at_mem 271)
    · exact eqoff eq (at_mem 272)
    · exact eqoff eq (at_mem 273)
    · exact eqoff eq (at_mem 274)
    · exact eqoff eq (at_mem 275)
    · exact eqoff eq (at_mem 276)
    · exact eqoff eq (at_mem 277)
    · exact eqoff eq (at_mem 278)
    · exact eqoff eq (at_mem 279)
    · exact eqoff eq (at_mem 280)
    · exact eqoff eq (at_mem 281)
    · exact eqoff eq (at_mem 282)
    · exact eqoff eq (at_mem 283)
    · exact eqoff eq (at_mem 284)
    · exact eqoff eq (at_mem 285)
    · exact eqoff eq (at_mem 286)
    · exact eqoff eq (at_mem 287)
    · exact eqoff eq (at_mem 288)
    · exact eqoff eq (at_mem 289)
    · exact eqoff eq (at_mem 290)
    · exact eqoff eq (at_mem 291)
    · exact eqoff eq (at_mem 292)
    · exact eqoff eq (at_mem 293)
    · exact eqoff eq (at_mem 294)
    · exact eqoff eq (at_mem 295)
    · exact eqoff eq (at_mem 296)
    · exact eqoff eq (at_mem 297)
    · exact eqoff eq (at_mem 298)
    · exact eqoff eq (at_mem 299)
    · exact eqoff eq (at_mem 300)
    · exact eqoff eq (at_mem 301)
    · exact eqoff eq (at_mem 302)
    · exact eqoff eq (at_mem 303)
    · exact eqoff eq (at_mem 304)
    · exact eqoff eq (at_mem 305)
    · exact eqoff eq (at_mem 306)
  · rcases inside with x|x|x
    · unfold Row314JointInterior.Part0 at x
      rcases x with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq
      · exact modoff eq (at_mem 0) (by decide)
      · exact modoff eq (at_mem 1) (by decide)
      · exact modoff eq (at_mem 2) (by decide)
      · exact modoff eq (at_mem 3) (by decide)
      · exact modoff eq (at_mem 4) (by decide)
      · exact modoff eq (at_mem 5) (by decide)
      · exact modoff eq (at_mem 6) (by decide)
      · exact modoff eq (at_mem 7) (by decide)
      · exact modoff eq (at_mem 8) (by decide)
      · exact modoff eq (at_mem 9) (by decide)
      · exact modoff eq (at_mem 10) (by decide)
      · exact modoff eq (at_mem 11) (by decide)
      · exact modoff eq (at_mem 12) (by decide)
      · exact modoff eq (at_mem 13) (by decide)
      · exact modoff eq (at_mem 14) (by decide)
      · exact modoff eq (at_mem 15) (by decide)
      · exact modoff eq (at_mem 16) (by decide)
      · exact modoff eq (at_mem 17) (by decide)
      · exact modoff eq (at_mem 18) (by decide)
      · exact modoff eq (at_mem 19) (by decide)
      · exact modoff eq (at_mem 20) (by decide)
      · exact modoff eq (at_mem 21) (by decide)
      · exact modoff eq (at_mem 22) (by decide)
      · exact modoff eq (at_mem 23) (by decide)
      · exact modoff eq (at_mem 24) (by decide)
      · exact modoff eq (at_mem 25) (by decide)
      · exact modoff eq (at_mem 26) (by decide)
      · exact modoff eq (at_mem 27) (by decide)
      · exact modoff eq (at_mem 28) (by decide)
      · exact modoff eq (at_mem 29) (by decide)
      · exact modoff eq (at_mem 30) (by decide)
      · exact modoff eq (at_mem 31) (by decide)
      · exact modoff eq (at_mem 32) (by decide)
      · exact modoff eq (at_mem 33) (by decide)
      · exact modoff eq (at_mem 34) (by decide)
    · unfold Row314JointInterior.Part1 at x
      rcases x with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq
      · exact modoff eq (at_mem 35) (by decide)
      · exact modoff eq (at_mem 36) (by decide)
      · exact modoff eq (at_mem 37) (by decide)
      · exact modoff eq (at_mem 38) (by decide)
      · exact modoff eq (at_mem 39) (by decide)
      · exact modoff eq (at_mem 40) (by decide)
      · exact modoff eq (at_mem 41) (by decide)
      · exact modoff eq (at_mem 42) (by decide)
      · exact modoff eq (at_mem 43) (by decide)
      · exact modoff eq (at_mem 44) (by decide)
      · exact modoff eq (at_mem 45) (by decide)
      · exact modoff eq (at_mem 46) (by decide)
      · exact modoff eq (at_mem 47) (by decide)
      · exact modoff eq (at_mem 48) (by decide)
      · exact modoff eq (at_mem 49) (by decide)
      · exact modoff eq (at_mem 50) (by decide)
      · exact modoff eq (at_mem 51) (by decide)
      · exact modoff eq (at_mem 52) (by decide)
      · exact modoff eq (at_mem 53) (by decide)
      · exact modoff eq (at_mem 54) (by decide)
      · exact modoff eq (at_mem 55) (by decide)
      · exact modoff eq (at_mem 56) (by decide)
      · exact modoff eq (at_mem 57) (by decide)
      · exact modoff eq (at_mem 58) (by decide)
      · exact modoff eq (at_mem 59) (by decide)
      · exact modoff eq (at_mem 60) (by decide)
      · exact modoff eq (at_mem 61) (by decide)
      · exact modoff eq (at_mem 62) (by decide)
      · exact modoff eq (at_mem 63) (by decide)
      · exact modoff eq (at_mem 64) (by decide)
      · exact modoff eq (at_mem 65) (by decide)
      · exact modoff eq (at_mem 66) (by decide)
      · exact modoff eq (at_mem 67) (by decide)
      · exact modoff eq (at_mem 68) (by decide)
      · exact modoff eq (at_mem 69) (by decide)
    · unfold Row314JointInterior.Part2 at x
      exact modoff x (at_mem 70) (by decide)
  · omega

theorem clear_checked (t : ℕ) : ¬Checked (h t) :=
  clear_of_test (FifthShieldContacts.source t).2.1 (fun _ _ mem=>FifthShieldNovelty.old_clear mem t)

theorem current (L t : ℕ) :
    Live (parent (h t)) ∧ Tight Shield (Row314StratifiedPrice.Keep LowDonors GradedDonors) (h t) ∧
    (h t)%32768≠20871 ∧ ¬Row314CompSixCuts.Six (h t) ∧ ¬Checked (h t) ∧
    Here Shield L (d t)<Here Shield L (parent (h t)) := by
  obtain ⟨eq,even,ns,_,_,_,_,_,br,_⟩:=FifthShieldContacts.source t
  have chart : parent (h t)=b t := eq.symm
  refine ⟨chart.symm ▸ live_h1 _ br,Or.inl ⟨even,chart.symm ▸ (shield t).1⟩,ns,
    clear_six t,clear_checked t,?_⟩
  rw [chart];have fee:=(actual L t).2.2.1;omega

def Remaining (L : ℕ) (P : ℕ→Prop) : Prop :=
  ∀ x, Tight Shield (Row314StratifiedPrice.Keep LowDonors GradedDonors) x →
    x%32768≠20871 → ¬Row314CompSixCuts.Six x → ¬Row314CommonRank.Paid (Here Shield L) x →
    ¬Checked x → (∀ t,x≠h t) → Row314TariffBottom.Goal (Here Shield L) P x

theorem reduces {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (L : ℕ) :
    Row314RebookedFootprints.Remaining L P ↔ Remaining L P := by
  classical
  constructor
  · intro old x tight ns six prior checked _
    exact old x tight ns six prior checked
  · intro rest x tight ns six prior checked below
    by_cases yes : ∃ t,x=h t
    · obtain ⟨t,rfl⟩:=yes
      have chart : parent (h t)=b t := (FifthShieldContacts.source t).1.symm
      rw [chart] at below ⊢
      exact paid inv L t below
    · exact rest x tight ns six prior checked (by simpa using yes) below

theorem open_steps {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne :=
  (Row314RebookedFootprints.open_steps_iff_remaining big).trans (reduces invariant L)

#print axioms current
#print axioms actual
#print axioms paid
#print axioms open_steps
end CollatzConjecture.FifthShieldRebooked
