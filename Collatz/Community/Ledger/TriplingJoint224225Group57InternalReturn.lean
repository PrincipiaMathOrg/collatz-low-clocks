import Collatz.Community.Ledger.TriplingJoint224225Seven

namespace CollatzConjecture.TriplingJoint224225Group57InternalReturn
open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open TriplingLowClockTree (NCover)

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def internalValue (k : ℕ) : ℕ := (81*(87279+165888*k)+97)/32

theorem internal_formula (k : ℕ) : internalValue k = 64*(3452+6561*k) := by
  unfold internalValue
  rw [show 81*(87279+165888*k)+97 = 32*(64*(3452+6561*k)) by ring]
  simp

/-- The three exact low valuations and the complementary high valuation. -/
theorem height_bands (j : ℕ) :
    internalValue (1+2*j)%128=64 ∧ internalValue (2+4*j)%256=128 ∧
    internalValue (8*j)%512=256 ∧ 512 ∣ internalValue (4+8*j) := by
  simp only [internal_formula]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show 64*(3452+6561*(1+2*j))=64+128*(5006+6561*j) by ring,
        Nat.add_mul_mod_self_left]
  · rw [show 64*(3452+6561*(2+4*j))=128+256*(4143+6561*j) by ring,
        Nat.add_mul_mod_self_left]
  · rw [show 64*(3452+6561*(8*j))=256+512*(431+6561*j) by ring,
        Nat.add_mul_mod_self_left]
  · exact ⟨3712+6561*j, by ring⟩

theorem band_exhaustion (k : ℕ) :
    k=1+2*(k/2) ∨ k=2+4*(k/4) ∨ k=8*(k/8) ∨ k=4+8*(k/8) := by
  have h : k%8=0 ∨ k%8=1 ∨ k%8=2 ∨ k%8=3 ∨ k%8=4 ∨ k%8=5 ∨ k%8=6 ∨ k%8=7 := by omega
  rcases h with h|h|h|h|h|h|h|h <;> omega

def coverH6 : NCover := (.two (.two (.two (.word (digits "ODGOHHOOOHHOHOHHHH")) (.three (.word (digits "OOOOHODDIIIDDDDIDIDIDROOHODDIRHOOHOHHHH")) (.three (.word (digits "OOOOHOOOOOOHHIDIIIDDDDIDIDDIRHOOOOOHODDIIIIIIIDDDIDDIRHOOOOHHHHHH")) (.three (.word (digits "OOOODDDDIDDDIDIIDDIIIRHHHOOOOOHHHHHH")) (.word (digits "ODGOHHIDIIDIDIIDDIRHI")) (.word (digits "OOOOHODDIIIIDDIIDDIDDIRHOOOOHOHHHH"))) (.word (digits "ODGOHHIDIIDIDIIIDIDGOHOHOOHOOHHOHHIDDDIDIIDIRHOHHH"))) (.word (digits "OOOOHOOOOOOHHIDIIIIDDDDIIDIDDIIDIRHOHH")))) (.word (digits "ODGOHHIDIIGHOHGHOHOHOOHODDIRHOOOHHIDIIIDIDDIIDDDIDIIDIRHOHHH"))) (.two (.two (.three (.word (digits "OOOOHODDIIIDDDDIDIDIDROOHODDIRHOOHOHHHH")) (.three (.three (.word (digits "OOOODDDDIDDDIDIIDDIIIRHHHOOOOOHHHHHH")) (.word (digits "ODGOHHIDIIDIDIIDDIRHI")) (.word (digits "OOOOHODDIIIIDDIIDDIDDIRHOOOOHOHHHH"))) (.word (digits "ODGOHHIDIIDIDIIIDIDGOHOHOOHOOHHOHHIDDDIDIIDIRHOHHH")) (.three (.three (.word (digits "OODDDDIDIDDIDDIIDIRHOHHHOOOOHOHHHH")) (.word (digits "ODGOHHIDIIDIDIIDDIIIIDGOHHOHHHHOHHH")) (.word (digits "ODGOHHIDIIDIDIIIDIIIDGOHHOOOHHHHOR"))) (.word (digits "ODGOHHIDIIDIDIIIDIIDGOHHHOOHHOOOHHIDIR")) (.word (digits "ODGOHHIDIIDIDIIDDIIIDGOHHIDIIGHOHOOHHHGOHHOHHOHHIDDDIDIIDIRHOHHH")))) (.three (.two (.three (.word (digits "OOOOHODDIIIDDDGOOOHHOHHOHHHHOHODDIIIDIDDIIIDIIDIIIDGOHHIDIIDIDIRHOHOOOHOHHHH")) (.three (.word (digits "OOOOHODDIIIIDDIIDDIIDDDIRHOOHOOOHOHHHH")) (.word (digits "ODGOHHOOOHHIDIIDDIDDDIDIIIIIDIRHI")) (.two (.two (.three (.word (digits "OOOOHODDIIIIIDIDGIDDIDIDDIIIRHHHII")) (.three (.word (digits "OOOOHODDIIIIDDIIDDIIDIDIIDIIDGOHHHOOOOOOHHHOOHHHHHHH")) (.two (.word (digits "ODGOHHOOOHHIDIIDGOHHHOOOOOOHHIDIIIIDGOHHOHHOOOHHIDIIDDIDIIDIIIIDIIDGOHHHOOHOHHHHOHOHHI")) (.two (.fork (digits "OOOOHOOOOOOHOOHHIDIOHOHOHHIDH") (digits "") (digits "OIDIDIIIDIII")) (.word (digits "OOOOHOOOOOOHOOHHHOHODDIDDIDIDDIIIDDDIDIDIIIIIDIDIDIIDIRHOHHHHI")))) (.word (digits "ODDDDIIDDDIDDIIIDIRHOHHOOOHODDIIIR"))) (.word (digits "OOOOHODDIIIIIDIDDDDIIIDDIRHOOOHOOOHOHHHH"))) (.fork (digits "OOOOHOOOOOOHOOHHIDIOHOHHIDH") (digits "") (digits "OIDIIIDIII"))) (.two (.fork (digits "OOOOHOOOOOOHOOHHIDIOH") (digits "ODDIDIDDIIDIIDIIIIIDGOHHOHOHHHHOOOHHIDIII") (digits "ODGOHHIDIIDIDROOHODDIIDDIDIIDDIIDIRHOHHHOOHODDIRH")) (.word (digits "ODGOHHOOOHHOHOHOOHHHH"))))) (.three (.word (digits "ODGOHHIDIIDIDIIIDDDIDIIGHOHOHHOHOOOOOOHHIDIIIIDGOHHOHHOHHIDDDIDIIDIRHOHHH")) (.word (digits "OOOOHODDIIIIDDIIDDIIDIDROOHODDIRH")) (.word (digits "ODGOHHOOOHHIDIIDDIDDDIDIIIIIDIIIDGOHHOOOHHOHHHOHHHHI")))) (.word (digits "ODGOHHOOOHHOHOHGIDDIDIIDIDIDIDIRHOHOOHOHOOHOOHHHHI"))) (.word (digits "OOOODDDDIDDDIDIIIDIRHOHHOOHOHHHH")) (.two (.three (.three (.word (digits "ODDDDIIDDDIIDIRHOHHH")) (.word (digits "OOOOHODDIIIIDDIIIDDDIDDDIRHOOHOHHOHH")) (.three (.word (digits "OOOOHODDIIIIIDIDGOHOHOOOOOOHHIDIIIDDDDDDIIIIIIDIDDIIIRHHHOOOHOHHOHH")) (.word (digits "OOOOHODDIIIIIDIDDDDIIIDGOHHIDIIDIDROOHODDIRHOOOHOHHOHH")) (.word (digits "OOOOHODDIIIIDDIIDDIIDDDIDDIRHOOOOHHHHOHH")))) (.word (digits "OOOOHODDIIIDDDGOOOHHOHHOHHHHOHODDIIIDIDDIIDDIIDDIDIDIDIDIIRHHOOHHOOHOHHHH")) (.three (.word (digits "OOOOHOOOOOOHODDIIIIIIDDIDIDIDIDIIIIDDIRHOOOHOHHOHH")) (.word (digits "OOOOHODDIIIIDDIIIDDDIDIDROOHOHHOHH")) (.three (.word (digits "ODDDDIIDDDIDDIIIRHHH")) (.word (digits "ODGOHHIDIIDIDIIIODDIIDIDROOHODDIRH")) (.word (digits "OOOOHODDIIIDDDGOOOHHOHHOHHHHOHODDIIIDIDDIIIDIDDIIIIDDIIIDIDROOHOOHHOOHOHHHH"))))) (.word (digits "ODGOHHOOOHHOHOHGIDDIDIIDIDIDIDIRHOHOOHOHOOHOOHHHHI"))))) (.word (digits "ODGOHHIDIIGHOHGHOHOHOOHODDIRHOOOOHHIDIIIIDIDDIIDDDIDIIDIRHOHHH"))) (.word (digits "OOOOHODDIIIDDDGOOOHHOHHOHHHHOHHIDDDIDDIRHOOOOHHIDIII"))))

theorem checkedH6 : gSafe TriplingJoint224225Seven.marks 38 38 coverH6 253167 331776 = true := by
  decide +kernel

def coverH7 : NCover := (.two (.two (.two (.word (digits "OOOOHOOOOOOOHHIDIIIIIDGOHHOHOHHHH")) (.three (.word (digits "OOOOHODDIIIDDDDIDIDIDROOHODDIRHOOHOHHHH")) (.word (digits "OOOOHOOOOOOOHHIDIIIIIDDDDIIDIDDIIDIRHOHH")) (.three (.three (.word (digits "ODGOHHIDIIDIDIIDDIRHI")) (.word (digits "OOOODDDDIDDDIDIIDDIIIRHHHOOOOOHHHHHH")) (.word (digits "OOOOHODDIIIIDDIIDDIDDIRHOOOOHOHHHH"))) (.word (digits "OOOOHOOOOOOOHHIDIIIIDDDDIDIDDIRHOOOOOHODDIIIIIIIDDDIDDIRHOOOOHHHHHH")) (.word (digits "ODGOHHIDIIDIDIIIDIDGOHOHOOHOOHHOHHIDDDIDIIDIRHOHHH"))))) (.word (digits "OOOOHOOOOOOOHHIDIIIIIDGOHHIDIIDIDIIDIDGOHOHOHOHOOHOHHHHHHIDDDIIDIDDIIDDDIDIIDIRHOHHH"))) (.two (.two (.fork (digits "OOOOHODDIIIIIOODDDGOOOHHIDIIOOHOOHHIDIOHOOHHIDIOHOHHIDHOHOH") (digits "H") (digits "ODDIDIIDIIDIIIIIDGOHHOHOHHHHOOOOHHIDIIII")) (.fork (digits "OOOOHODDIIIIIOODDDGOOOHHIDIIOOHOOHHIDIOHOOHHIDIOHOHHIDHOHOH") (digits "ODDIDIDIDDIRHOOOOOHHHH") (digits "ODDIDIIDIIDIIIIIDGOHHOHOHHHHOOOOHHHH"))) (.fork (digits "OOOOHODDIIIIIOODDDGOOOHHIDIIOOHOOHHIDIOHOOHHIDIOHOHHIDHOHOHHIDH") (digits "") (digits "OIDIIII"))))

theorem checkedH7 : gSafe TriplingJoint224225Seven.marks 38 38 coverH7 419055 663552 = true := by
  decide +kernel

def coverH8 : NCover := (.word (digits "OOOOHODDIIIDDDGOOOHHOHHOHHHHHHIII"))

theorem checkedH8 : gSafe TriplingJoint224225Seven.marks 38 38 coverH8 87279 1327104 = true := by
  decide +kernel

def coverHigh : NCover := (.word (digits "ODGOHHIDIIGHOHOOHOHOOOOHODDIIIRHHHI"))

theorem checkedHigh : gSafe TriplingJoint224225Seven.marks 38 38 coverHigh 750831 1327104 = true := by
  decide +kernel

def coreCover : NCover := .two (.two (.two coverH8 coverHigh) coverH7) coverH6

theorem checkedCore : gSafe TriplingJoint224225Seven.marks 38 38 coreCover 87279 165888 = true := by
  change (((gSafe TriplingJoint224225Seven.marks 38 38 coverH8 87279 1327104 &&
            gSafe TriplingJoint224225Seven.marks 38 38 coverHigh 750831 1327104) &&
            gSafe TriplingJoint224225Seven.marks 38 38 coverH7 419055 663552) &&
            gSafe TriplingJoint224225Seven.marks 38 38 coverH6 253167 331776) = true
  simp only [checkedH8, checkedHigh, checkedH7, checkedH6, Bool.true_and]

theorem descentCore {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (below : TriplingAgreementBelowWith TriplingJoint224225Seven.rank P B) (k : ℕ)
    (budget : 38*(87279+165888*k) ≤ TriplingJoint224225Seven.rank B) :
    ∃ y, 0<y ∧ y<87279+165888*k ∧ (P (87279+165888*k) ↔ P y) := by
  obtain ⟨y,pos,lt,lab⟩ := gSafe_sound hp (prices TriplingJoint224225Seven.marks)
    below coreCover 87279 165888 k checkedCore budget
  exact ⟨y,pos,by omega,lab⟩

private def part01 : NCover := (.word (digits "OOOOHHI"))

private theorem part01_checked : gSafe TriplingJoint224225Seven.marks 38 38 part01 1743 5184 = true := by
  decide +kernel

private def part02 : NCover := (.two (.two (.two (.word (digits "OOOOHOOOOOHHOHHH")) (.word (digits "ODGOHHOOOHHOHHOHOHH"))) (.word (digits "OOOOHOOOOOHHOHODDIDDDDIDIIDDIIDIRHOHHHOOHOHOHHI"))) (.word (digits "ODGOHHOOOHHOHHOHHI")))

private theorem part02_checked : gSafe TriplingJoint224225Seven.marks 38 38 part02 4335 1990656 = true := by
  decide +kernel

private def part03 : NCover := (.three (.two (.word (digits "ODGOHHOOOHHOHHOHHI")) (.two (.word (digits "OOOOHOOOOOHHOHODDIDDDDIDIIDDIIDIRHOHHHOOHOHOHHI")) (.two (.word (digits "ODGOHHOOOHHOHHOHOHH")) (.word (digits "OOOOHOOOOOHHOHHH"))))) (.word (digits "OOOODDDDIDDDIDIIIDIRHOHHOOHOHHHH")) (.two (.word (digits "ODGOHHOOOHHOHHOHHI")) (.two (.two (.word (digits "OOOOHOOOOOHHOHHH")) (.word (digits "ODGOHHOOOHHOHHOHOHH"))) (.word (digits "OOOOHOOOOOHHOHODDIDDDDIDIIDDIIDIRHOHHHOOHOHOHHI")))))

private theorem part03_checked : gSafe TriplingJoint224225Seven.marks 38 38 part03 667887 1990656 = true := by
  decide +kernel

private def part04 : NCover := (.three (.word (digits "OOOOHOOOOOHHOHODDIDDDDIDIIDDIIDIRHOHHHOOHOHOHHI")) (.word (digits "OOOOHOOOOOHHOHODDIDDDDIDIIDDIIDIRHOHHHOOHOHOHHI")) (.three (.word (digits "OOOOHOOOOOHHOHODDIDDDDIDIIDDIIDIRHOHHHOOHOHOHHI")) (.word (digits "OOOOHOOOOOHHOHODDIDDDDIDIIDDIIDIRHOHHHOOHOHOHHI")) (.word (digits "OOOOHOOOOOHHOHODDIDDDDIDIIDDIIDIRHOHHHOOHOHOHHI"))))

private theorem part04_checked : gSafe TriplingJoint224225Seven.marks 38 38 part04 1331439 7962624 = true := by
  decide +kernel

private def part05 : NCover := (.two (.three (.three (.word (digits "OOOOHOOOOOHHOHHH")) (.word (digits "OOOOHOOOOOHHOHHH")) (.word (digits "OOOOHOOOOOHHOHHH"))) (.word (digits "OOOOHOOOOOHHOHHH")) (.word (digits "OOOOHOOOOOHHOHHH"))) (.three (.word (digits "ODGOHHOOOHHOHHOHOHH")) (.three (.word (digits "ODGOHHOOOHHOHHOHOHH")) (.word (digits "ODGOHHOOOHHOHHOHOHH")) (.word (digits "ODGOHHOOOHHOHHOHOHH"))) (.word (digits "ODGOHHOOOHHOHHOHOHH"))))

private theorem part05_checked : gSafe TriplingJoint224225Seven.marks 38 38 part05 5312751 7962624 = true := by
  decide +kernel

private def join01 : NCover := .two part04 part05

private theorem join01_checked : gSafe TriplingJoint224225Seven.marks 38 38 join01 1331439 3981312 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 part04 1331439 7962624 &&
          gSafe TriplingJoint224225Seven.marks 38 38 part05 5312751 7962624) = true
  simp only [part04_checked, part05_checked, Bool.true_and]

private def part06 : NCover := (.three (.word (digits "ODGOHHOOOHHOHHOHHI")) (.word (digits "ODGOHHOOOHHOHHOHHI")) (.three (.word (digits "ODGOHHOOOHHOHHOHHI")) (.word (digits "ODGOHHOOOHHOHHOHHI")) (.word (digits "ODGOHHOOOHHOHHOHHI"))))

private theorem part06_checked : gSafe TriplingJoint224225Seven.marks 38 38 part06 3322095 3981312 = true := by
  decide +kernel

private def join02 : NCover := .two join01 part06

private theorem join02_checked : gSafe TriplingJoint224225Seven.marks 38 38 join02 1331439 1990656 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 join01 1331439 3981312 &&
          gSafe TriplingJoint224225Seven.marks 38 38 part06 3322095 3981312) = true
  simp only [join01_checked, part06_checked, Bool.true_and]

private def join03 : NCover := .three part02 part03 join02

private theorem join03_checked : gSafe TriplingJoint224225Seven.marks 38 38 join03 4335 663552 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 part02 4335 1990656 &&
          gSafe TriplingJoint224225Seven.marks 38 38 part03 667887 1990656 &&
          gSafe TriplingJoint224225Seven.marks 38 38 join02 1331439 1990656) = true
  simp only [part02_checked, part03_checked, join02_checked, Bool.true_and]

private def part07 : NCover := (.three (.two (.word (digits "OOOOHOOOOOHHHHI")) (.word (digits "OOOOHOOOOOHHHODDDDDDIDIIDDIIDIRHOHHHOOHOHOHHI"))) (.fork (digits "OOOOHOOOOOHHI") (digits "H") (digits "OODDDDIDIIDDIIDIRHOHHHOOHOHOHHI")) (.three (.fork (digits "OOOOHOOOOOHHI") (digits "H") (digits "OODDDDIDIIDDIIDIRHOHHHOOHOHOHHI")) (.fork (digits "OOOOHOOOOOHHI") (digits "H") (digits "OODDDDIDIIDDIIDIRHOHHHOOHOHOHHI")) (.fork (digits "OOOOHOOOOOHHI") (digits "H") (digits "OODDDDIDIIDDIIDIRHOHHHOOHOHOHHI"))))

private theorem part07_checked : gSafe TriplingJoint224225Seven.marks 38 38 part07 336111 663552 = true := by
  decide +kernel

private def join04 : NCover := .two join03 part07

private theorem join04_checked : gSafe TriplingJoint224225Seven.marks 38 38 join04 4335 331776 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 join03 4335 663552 &&
          gSafe TriplingJoint224225Seven.marks 38 38 part07 336111 663552) = true
  simp only [join03_checked, part07_checked, Bool.true_and]

private def part08 : NCover := (.two (.two (.two (.two (.word (digits "OOOOHODDIIIDDDGOOOHHOHHOHHHOOHHOHHIDDDIDIIDDIRHOOOHHH")) (.word (digits "OOOOHOOOOOHOHHOOODDDDIDDDIDIIIIIDIRHOHHOHOHOHHH"))) (.word (digits "ODGOHHOOOHHOHHHOHOH"))) (.word (digits "ODGOHHOOOHHOHHHOHH"))) (.two (.two (.word (digits "ODGOHHOOOHHOHHHGHOHODDIDDIDIDIIDIDIDIDIRHOHOOHOHOOHODDIRHOOOHHH")) (.word (digits "ODGOHHOOOHHOHHHOOHH"))) (.two (.word (digits "OOOOHODDIIIDDDGOOOHHOHHOHHHOOHODDIRDIDIIDIDGOHOHOHOHHOOHHIDIIDIIDDIRHOOOHHH")) (.two (.word (digits "ODGOHHOOOHHOHHHOOOHHI")) (.word (digits "ODGOHHIDIIGHOHGHOHOHOOHHOOOHHIDIRHI"))))))

private theorem part08_checked : gSafe TriplingJoint224225Seven.marks 38 38 part08 170223 5971968 = true := by
  decide +kernel

private def part09 : NCover := (.two (.two (.two (.word (digits "OOOOHODDIIIDDDGOOOHHOHHOHHHOOHODDIRDIDIIDIDGOHOHOHOHHOOHHIDIIDIIDDIRHOOOHHH")) (.two (.word (digits "ODGOHHIDIIGHOHGHOHOHOOHHOOOHHIDIRHI")) (.word (digits "ODGOHHOOOHHOHHHOOOHHI")))) (.two (.word (digits "ODGOHHOOOHHOHHHOOHH")) (.word (digits "ODGOHHOOOHHOHHHGHOHODDIDDIDIDIIDIDIDIDIRHOHOOHOHOOHODDIRHOOOHHH")))) (.two (.two (.word (digits "ODGOHHOOOHHOHHHOHOH")) (.two (.word (digits "OOOOHODDIIIDDDGOOOHHOHHOHHHOOHHOHHIDDDIDIIDDIRHOOOHHH")) (.word (digits "OOOOHOOOOOHOHHOOODDDDIDDDIDIIIIIDIRHOHHOHOHOHHH")))) (.word (digits "ODGOHHOOOHHOHHHOHH"))))

private theorem part09_checked : gSafe TriplingJoint224225Seven.marks 38 38 part09 2160879 5971968 = true := by
  decide +kernel

private def part10 : NCover := (.word (digits "OOOODDDDIDDDIDIIIDIRHOHHOOHOHHHH"))

private theorem part10_checked : gSafe TriplingJoint224225Seven.marks 38 38 part10 4151535 5971968 = true := by
  decide +kernel

private def join05 : NCover := .three part08 part09 part10

private theorem join05_checked : gSafe TriplingJoint224225Seven.marks 38 38 join05 170223 1990656 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 part08 170223 5971968 &&
          gSafe TriplingJoint224225Seven.marks 38 38 part09 2160879 5971968 &&
          gSafe TriplingJoint224225Seven.marks 38 38 part10 4151535 5971968) = true
  simp only [part08_checked, part09_checked, part10_checked, Bool.true_and]

private def part11 : NCover := (.two (.three (.three (.word (digits "ODGOHHOOOHHOHHHGHOHODDIDDIDIDIIDIDIDIDIRHOHOOHOHOOHODDIRHOOOHHH")) (.word (digits "ODGOHHOOOHHOHHHGHOHODDIDDIDIDIIDIDIDIDIRHOHOOHOHOOHODDIRHOOOHHH")) (.word (digits "ODGOHHOOOHHOHHHGHOHODDIDDIDIDIIDIDIDIDIRHOHOOHOHOOHODDIRHOOOHHH"))) (.word (digits "ODGOHHOOOHHOHHHGHOHODDIDDIDIDIIDIDIDIDIRHOHOOHOHOOHODDIRHOOOHHH")) (.word (digits "ODGOHHOOOHHOHHHGHOHODDIDDIDIDIIDIDIDIDIRHOHOOHOHOOHODDIRHOOOHHH"))) (.three (.word (digits "ODGOHHOOOHHOHHHOOHH")) (.three (.word (digits "ODGOHHOOOHHOHHHOOHH")) (.word (digits "ODGOHHOOOHHOHHHOOHH")) (.word (digits "ODGOHHOOOHHOHHHOOHH"))) (.word (digits "ODGOHHOOOHHOHHHOOHH"))))

private theorem part11_checked : gSafe TriplingJoint224225Seven.marks 38 38 part11 833775 7962624 = true := by
  decide +kernel

private def part12 : NCover := (.two (.three (.word (digits "ODGOHHIDIIGHOHGHOHOHOOHHOOOHHIDIRHI")) (.three (.word (digits "ODGOHHIDIIGHOHGHOHOHOOHHOOOHHIDIRHI")) (.word (digits "ODGOHHIDIIGHOHGHOHOHOOHHOOOHHIDIRHI")) (.word (digits "ODGOHHIDIIGHOHGHOHOHOOHHOOOHHIDIRHI"))) (.word (digits "ODGOHHIDIIGHOHGHOHOHOOHHOOOHHIDIRHI"))) (.three (.word (digits "ODGOHHOOOHHOHHHOOOHHI")) (.word (digits "ODGOHHOOOHHOHHHOOOHHI")) (.three (.word (digits "ODGOHHOOOHHOHHHOOOHHI")) (.word (digits "ODGOHHOOOHHOHHHOOOHHI")) (.word (digits "ODGOHHOOOHHOHHHOOOHHI")))))

private theorem part12_checked : gSafe TriplingJoint224225Seven.marks 38 38 part12 4815087 15925248 = true := by
  decide +kernel

private def part13 : NCover := (.three (.three (.word (digits "OOOOHODDIIIDDDGOOOHHOHHOHHHOOHODDIRDIDIIDIDGOHOHOHOHHOOHHIDIIDIIDDIRHOOOHHH")) (.word (digits "OOOOHODDIIIDDDGOOOHHOHHOHHHOOHODDIRDIDIIDIDGOHOHOHOHHOOHHIDIIDIIDDIRHOOOHHH")) (.word (digits "OOOOHODDIIIDDDGOOOHHOHHOHHHOOHODDIRDIDIIDIDGOHOHOHOHHOOHHIDIIDIIDDIRHOOOHHH"))) (.word (digits "OOOOHODDIIIDDDGOOOHHOHHOHHHOOHODDIRDIDIIDIDGOHOHOHOHHOOHHIDIIDIIDDIRHOOOHHH")) (.word (digits "OOOOHODDIIIDDDGOOOHHOHHOHHHOOHODDIRDIDIIDIDGOHOHOHOHHOOHHIDIIDIIDDIRHOOOHHH")))

private theorem part13_checked : gSafe TriplingJoint224225Seven.marks 38 38 part13 12777711 15925248 = true := by
  decide +kernel

private def join06 : NCover := .two part12 part13

private theorem join06_checked : gSafe TriplingJoint224225Seven.marks 38 38 join06 4815087 7962624 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 part12 4815087 15925248 &&
          gSafe TriplingJoint224225Seven.marks 38 38 part13 12777711 15925248) = true
  simp only [part12_checked, part13_checked, Bool.true_and]

private def join07 : NCover := .two part11 join06

private theorem join07_checked : gSafe TriplingJoint224225Seven.marks 38 38 join07 833775 3981312 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 part11 833775 7962624 &&
          gSafe TriplingJoint224225Seven.marks 38 38 join06 4815087 7962624) = true
  simp only [part11_checked, join06_checked, Bool.true_and]

private def part14 : NCover := (.three (.word (digits "ODGOHHOOOHHOHHHOHOH")) (.three (.word (digits "ODGOHHOOOHHOHHHOHOH")) (.word (digits "ODGOHHOOOHHOHHHOHOH")) (.word (digits "ODGOHHOOOHHOHHHOHOH"))) (.word (digits "ODGOHHOOOHHOHHHOHOH")))

private theorem part14_checked : gSafe TriplingJoint224225Seven.marks 38 38 part14 2824431 15925248 = true := by
  decide +kernel

private def part15 : NCover := (.two (.three (.word (digits "OOOOHODDIIIDDDGOOOHHOHHOHHHOOHHOHHIDDDIDIIDDIRHOOOHHH")) (.three (.word (digits "OOOOHODDIIIDDDGOOOHHOHHOHHHOOHHOHHIDDDIDIIDDIRHOOOHHH")) (.word (digits "OOOOHODDIIIDDDGOOOHHOHHOHHHOOHHOHHIDDDIDIIDDIRHOOOHHH")) (.word (digits "OOOOHODDIIIDDDGOOOHHOHHOHHHOOHHOHHIDDDIDIIDDIRHOOOHHH"))) (.word (digits "OOOOHODDIIIDDDGOOOHHOHHOHHHOOHHOHHIDDDIDIIDDIRHOOOHHH"))) (.three (.word (digits "OOOOHOOOOOHOHHOOODDDDIDDDIDIIIIIDIRHOHHOHOHOHHH")) (.word (digits "OOOOHOOOOOHOHHOOODDDDIDDDIDIIIIIDIRHOHHOHOHOHHH")) (.three (.word (digits "OOOOHOOOOOHOHHOOODDDDIDDDIDIIIIIDIRHOHHOHOHOHHH")) (.word (digits "OOOOHOOOOOHOHHOOODDDDIDDDIDIIIIIDIRHOHHOHOHOHHH")) (.word (digits "OOOOHOOOOOHOHHOOODDDDIDDDIDIIIIIDIRHOHHOHOHOHHH")))))

private theorem part15_checked : gSafe TriplingJoint224225Seven.marks 38 38 part15 10787055 15925248 = true := by
  decide +kernel

private def join08 : NCover := .two part14 part15

private theorem join08_checked : gSafe TriplingJoint224225Seven.marks 38 38 join08 2824431 7962624 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 part14 2824431 15925248 &&
          gSafe TriplingJoint224225Seven.marks 38 38 part15 10787055 15925248) = true
  simp only [part14_checked, part15_checked, Bool.true_and]

private def part16 : NCover := (.three (.three (.word (digits "ODGOHHOOOHHOHHHOHH")) (.word (digits "ODGOHHOOOHHOHHHOHH")) (.word (digits "ODGOHHOOOHHOHHHOHH"))) (.word (digits "ODGOHHOOOHHOHHHOHH")) (.word (digits "ODGOHHOOOHHOHHHOHH")))

private theorem part16_checked : gSafe TriplingJoint224225Seven.marks 38 38 part16 6805743 7962624 = true := by
  decide +kernel

private def join09 : NCover := .two join08 part16

private theorem join09_checked : gSafe TriplingJoint224225Seven.marks 38 38 join09 2824431 3981312 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 join08 2824431 7962624 &&
          gSafe TriplingJoint224225Seven.marks 38 38 part16 6805743 7962624) = true
  simp only [join08_checked, part16_checked, Bool.true_and]

private def join10 : NCover := .two join07 join09

private theorem join10_checked : gSafe TriplingJoint224225Seven.marks 38 38 join10 833775 1990656 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 join07 833775 3981312 &&
          gSafe TriplingJoint224225Seven.marks 38 38 join09 2824431 3981312) = true
  simp only [join07_checked, join09_checked, Bool.true_and]

private def part17 : NCover := (.two (.two (.word (digits "ODGOHHOOOHHOHHHOHH")) (.two (.two (.word (digits "OOOOHOOOOOHOHHOOODDDDIDDDIDIIIIIDIRHOHHOHOHOHHH")) (.word (digits "OOOOHODDIIIDDDGOOOHHOHHOHHHOOHHOHHIDDDIDIIDDIRHOOOHHH"))) (.word (digits "ODGOHHOOOHHOHHHOHOH")))) (.two (.two (.word (digits "ODGOHHOOOHHOHHHOOHH")) (.word (digits "ODGOHHOOOHHOHHHGHOHODDIDDIDIDIIDIDIDIDIRHOHOOHOHOOHODDIRHOOOHHH"))) (.two (.word (digits "OOOOHODDIIIDDDGOOOHHOHHOHHHOOHODDIRDIDIIDIDGOHOHOHOHHOOHHIDIIDIIDDIRHOOOHHH")) (.two (.word (digits "ODGOHHIDIIGHOHGHOHOHOOHHOOOHHIDIRHI")) (.word (digits "ODGOHHOOOHHOHHHOOOHHI"))))))

private theorem part17_checked : gSafe TriplingJoint224225Seven.marks 38 38 part17 1497327 1990656 = true := by
  decide +kernel

private def join11 : NCover := .three join05 join10 part17

private theorem join11_checked : gSafe TriplingJoint224225Seven.marks 38 38 join11 170223 663552 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 join05 170223 1990656 &&
          gSafe TriplingJoint224225Seven.marks 38 38 join10 833775 1990656 &&
          gSafe TriplingJoint224225Seven.marks 38 38 part17 1497327 1990656) = true
  simp only [join05_checked, join10_checked, part17_checked, Bool.true_and]

private def part18 : NCover := (.word (digits "ODGOHHOOOHHOHHHH"))

private theorem part18_checked : gSafe TriplingJoint224225Seven.marks 38 38 part18 501999 663552 = true := by
  decide +kernel

private def join12 : NCover := .two join11 part18

private theorem join12_checked : gSafe TriplingJoint224225Seven.marks 38 38 join12 170223 331776 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 join11 170223 663552 &&
          gSafe TriplingJoint224225Seven.marks 38 38 part18 501999 663552) = true
  simp only [join11_checked, part18_checked, Bool.true_and]

private def join13 : NCover := .two join04 join12

private theorem join13_checked : gSafe TriplingJoint224225Seven.marks 38 38 join13 4335 165888 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 join04 4335 331776 &&
          gSafe TriplingJoint224225Seven.marks 38 38 join12 170223 331776) = true
  simp only [join04_checked, join12_checked, Bool.true_and]

private def join14 : NCover := .two join13 coreCover

private theorem join14_checked : gSafe TriplingJoint224225Seven.marks 38 38 join14 4335 82944 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 join13 4335 165888 &&
          gSafe TriplingJoint224225Seven.marks 38 38 coreCover 87279 165888) = true
  simp only [join13_checked, checkedCore, Bool.true_and]

private def part19 : NCover := (.two (.word (digits "ODGOHHOOOHHOOHHHHI")) (.two (.three (.fork (digits "ODGOHHOOOHHOOHHHODDIDDIDIDROOHOHHHOH") (digits "") (digits "ODDIDIIDIDIDROOHODDIRH")) (.fork (digits "ODGOHHOOOHHOOHHHODDIDDIDIDROOHOHHHOH") (digits "") (digits "ODDIDIIDIDIDROOHODDIRH")) (.fork (digits "ODGOHHOOOHHOOHHHODDIDDIDIDROOHOHHHOH") (digits "") (digits "ODDIDIIDIDIDROOHODDIRH"))) (.three (.word (digits "ODGOHHOOOHHOOHHHODDIDDIDIDROOHOHHHOHH")) (.word (digits "ODGOHHOOOHHOOHHHODDIDDIDIDROOHOHHHOHH")) (.word (digits "ODGOHHOOOHHOOHHHODDIDDIDIDROOHOHHHOHH")))))

private theorem part19_checked : gSafe TriplingJoint224225Seven.marks 38 38 part19 45807 663552 = true := by
  decide +kernel

private def part20 : NCover := (.three (.word (digits "ODGOHHIDIIDIDIIIDIDGOHOHOOHOOHHOHHOHHOHHHH")) (.three (.three (.word (digits "OODDDDIDIDDIDDIIDIRHOHHHOOOOHOHHHH")) (.word (digits "ODGOHHIDIIDIDIIDDIIIIDGOHHOHHHHOHHI")) (.word (digits "ODGOHHIDIIDIDIIIDIIIDGOHHOOOHHHHOR"))) (.word (digits "ODGOHHIDIIDIDIIIDIIDGOHHHOOHHOOOHHIDIR")) (.word (digits "ODGOHHIDIIDIDIIDDIIIDGOHHOOHHOOOOOHHIDIIIIDGOHHOHHOHHOHHOHHHH"))) (.two (.three (.word (digits "OOOODDDDIDDDIDIIDDIIIRHHHOOOOOHHIDIIIIII")) (.fork (digits "") (digits "") (digits "ODDIIDDIDDIRHOOOOHOHHHH")) (.word (digits "ODGOHHIDIIDIDIIDDIRHOOOHH"))) (.word (digits "OOOOHOOOOHODDIIIIDGOHHOHHHHHHI"))))

private theorem part20_checked : gSafe TriplingJoint224225Seven.marks 38 38 part20 377583 1990656 = true := by
  decide +kernel

private def part21 : NCover := (.two (.word (digits "OOOOHOOOOHODDIIIIDGOHHOHHHHHHI")) (.two (.two (.word (digits "ODGOHHOOOHHOOHHOOHODDIIIDDIDIDROOHOHHHH")) (.fork (digits "ODGOHHOOOHHOOHHOOHHI") (digits "") (digits "ODDDDIDDIDIDIRHOHOOHHOHOHHH"))) (.two (.word (digits "OOOOHOOOOHOOHHHH")) (.two (.two (.word (digits "ODGOHHOOOHHOOHHOOOOHODDIIIIIDDIDIDROOHOHHHH")) (.two (.two (.word (digits "OOOOHOOOOHOOHHHOOOHHIDII")) (.word (digits "OOOOHOOOOHOOHHHOOOHODDIIDDDDDDIIIDIRHOHHIDDDIRH"))) (.two (.word (digits "OOOOHODDIIIDDDGOOOHHOHHOHHOHHHOHOOHODDIRHI")) (.two (.word (digits "OOOOHODDIIIDDDGOOOHHOHHOHHOHHHOHOOHODDIRHI")) (.word (digits "OOOOHOOOOHOOHHHOOOOHODDIIIIDDIDIIDIDGOHOHOHOHHOOHHIDIIDIIDDIRHOOOHHH")))))) (.two (.word (digits "OOOOHOOOOHOOHHHOHH")) (.word (digits "OOOOHOOOOHOOHHHOHODDIDDDDIIDDIDIDIIDIRHOHHHH")))))))

private theorem part21_checked : gSafe TriplingJoint224225Seven.marks 38 38 part21 1041135 5971968 = true := by
  decide +kernel

private def part22 : NCover := (.word (digits "OOOODDDDIDDDIDIIIDIRHOHHOOHOHHHH"))

private theorem part22_checked : gSafe TriplingJoint224225Seven.marks 38 38 part22 3031791 5971968 = true := by
  decide +kernel

private def part23 : NCover := (.two (.word (digits "OOOOHOOOOHODDIIIIDGOHHOHHHHHHI")) (.two (.two (.two (.two (.two (.two (.word (digits "OOOOHOOOOHOOHHHOOOHODDIIDDDDDDIIIDIRHOHHIDDDIRH")) (.word (digits "OOOOHOOOOHOOHHHOOOHHIDII"))) (.two (.two (.word (digits "OOOOHODDIIIDDDGOOOHHOHHOHHOHHHOHOOHODDIRHI")) (.word (digits "OOOOHOOOOHOOHHHOOOOHODDIIIIDDIDIIDIDGOHOHOHOHHOOHHIDIIDIIDDIRHOOOHHH"))) (.word (digits "OOOOHODDIIIDDDGOOOHHOHHOHHOHHHOHOOHODDIRHI")))) (.word (digits "ODGOHHOOOHHOOHHOOOOHODDIIIIIDDIDIDROOHOHHHH"))) (.two (.word (digits "OOOOHOOOOHOOHHHOHODDIDDDDIIDDIDIDIIDIRHOHHHH")) (.word (digits "OOOOHOOOOHOOHHHOHH")))) (.word (digits "OOOOHOOOOHOOHHHH"))) (.two (.word (digits "ODGOHHOOOHHOOHHOOHODDIIIDDIDIDROOHOHHHH")) (.fork (digits "ODGOHHOOOHHOOHHOOHHI") (digits "") (digits "ODDDDIDDIDIDIRHOHOOHHOHOHHH")))))

private theorem part23_checked : gSafe TriplingJoint224225Seven.marks 38 38 part23 5022447 5971968 = true := by
  decide +kernel

private def join15 : NCover := .three part21 part22 part23

private theorem join15_checked : gSafe TriplingJoint224225Seven.marks 38 38 join15 1041135 1990656 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 part21 1041135 5971968 &&
          gSafe TriplingJoint224225Seven.marks 38 38 part22 3031791 5971968 &&
          gSafe TriplingJoint224225Seven.marks 38 38 part23 5022447 5971968) = true
  simp only [part21_checked, part22_checked, part23_checked, Bool.true_and]

private def part24 : NCover := (.three (.word (digits "OOOOHODDIIIIDDIIDDIIDDGOOHOHOHOHHHHHOHOOHOHHHH")) (.word (digits "OOOOHODDIIIIDDIIDDIIDDGOOHOHOHOHHHHHOHOOHOHHHH")) (.three (.word (digits "OOOOHODDIIIIDDIIDDIIDDGOOHOHOHOHHHHHOHOOHOHHHH")) (.word (digits "OOOOHODDIIIIDDIIDDIIDDGOOHOHOHOHHHHHOHOOHOHHHH")) (.word (digits "OOOOHODDIIIIDDIIDDIIDDGOOHOHOHOHHHHHOHOOHOHHHH"))))

private theorem part24_checked : gSafe TriplingJoint224225Seven.marks 38 38 part24 1704687 1990656 = true := by
  decide +kernel

private def join16 : NCover := .three part20 join15 part24

private theorem join16_checked : gSafe TriplingJoint224225Seven.marks 38 38 join16 377583 663552 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 part20 377583 1990656 &&
          gSafe TriplingJoint224225Seven.marks 38 38 join15 1041135 1990656 &&
          gSafe TriplingJoint224225Seven.marks 38 38 part24 1704687 1990656) = true
  simp only [part20_checked, join15_checked, part24_checked, Bool.true_and]

private def join17 : NCover := .two part19 join16

private theorem join17_checked : gSafe TriplingJoint224225Seven.marks 38 38 join17 45807 331776 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 part19 45807 663552 &&
          gSafe TriplingJoint224225Seven.marks 38 38 join16 377583 663552) = true
  simp only [part19_checked, join16_checked, Bool.true_and]

private def part25 : NCover := (.two (.word (digits "ODGOHHOOOHHOOHODDIIIDGOHHIDIIDIDIDIDIRHOHOOHOHGHOHOHHHHIIDIDDDDDIIIDDDIRHOR")) (.fork (digits "OOOOHOOOOHOHHIDH") (digits "") (digits "DIOHODDIIDIDIDROOHODDIIIOORH")))

private theorem part25_checked : gSafe TriplingJoint224225Seven.marks 38 38 part25 211695 331776 = true := by
  decide +kernel

private def join18 : NCover := .two join17 part25

private theorem join18_checked : gSafe TriplingJoint224225Seven.marks 38 38 join18 45807 165888 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 join17 45807 331776 &&
          gSafe TriplingJoint224225Seven.marks 38 38 part25 211695 331776) = true
  simp only [join17_checked, part25_checked, Bool.true_and]

private def part26 : NCover := (.word (digits "OOOOHOOOOHHHH"))

private theorem part26_checked : gSafe TriplingJoint224225Seven.marks 38 38 part26 128751 663552 = true := by
  decide +kernel

private def part27 : NCover := (.three (.three (.word (digits "OOOOHOOOOHHHOHH")) (.word (digits "OOOOHOOOOHHHOHH")) (.word (digits "OOOOHOOOOHHHOHH"))) (.word (digits "OOOOHOOOOHHHOHH")) (.word (digits "OOOOHOOOOHHHOHH")))

private theorem part27_checked : gSafe TriplingJoint224225Seven.marks 38 38 part27 460527 7962624 = true := by
  decide +kernel

private def part28 : NCover := (.two (.three (.word (digits "OOOOHOOOOHHIDIDDDDIDIDDIRHOOOOOHOOHOHHOHHHH")) (.word (digits "OOOOHOOOOHHIDIDDDDIDIDDIRHOOOOOHOOHOHHOHHHH")) (.three (.word (digits "OOOOHOOOOHHIDIDDDDIDIDDIRHOOOOOHOOHOHHOHHHH")) (.word (digits "OOOOHOOOOHHIDIDDDDIDIDDIRHOOOOOHOOHOHHOHHHH")) (.word (digits "OOOOHOOOOHHIDIDDDDIDIDDIRHOOOOOHOOHOHHOHHHH")))) (.three (.three (.word (digits "OOOOHOOOOHHHOHOH")) (.word (digits "OOOOHOOOOHHHOHOH")) (.word (digits "OOOOHOOOOHHHOHOH"))) (.word (digits "OOOOHOOOOHHHOHOH")) (.word (digits "OOOOHOOOOHHHOHOH"))))

private theorem part28_checked : gSafe TriplingJoint224225Seven.marks 38 38 part28 4441839 7962624 = true := by
  decide +kernel

private def join19 : NCover := .two part27 part28

private theorem join19_checked : gSafe TriplingJoint224225Seven.marks 38 38 join19 460527 3981312 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 part27 460527 7962624 &&
          gSafe TriplingJoint224225Seven.marks 38 38 part28 4441839 7962624) = true
  simp only [part27_checked, part28_checked, Bool.true_and]

private def part29 : NCover := (.three (.word (digits "OOOOHOOOOHHHOOHH")) (.three (.word (digits "OOOOHOOOOHHHOOHH")) (.word (digits "OOOOHOOOOHHHOOHH")) (.word (digits "OOOOHOOOOHHHOOHH"))) (.word (digits "OOOOHOOOOHHHOOHH")))

private theorem part29_checked : gSafe TriplingJoint224225Seven.marks 38 38 part29 2451183 15925248 = true := by
  decide +kernel

private def part30 : NCover := (.two (.three (.word (digits "OOOOHOOOOHHHOOHOHH")) (.word (digits "OOOOHOOOOHHHOOHOHH")) (.three (.word (digits "OOOOHOOOOHHHOOHOHH")) (.word (digits "OOOOHOOOOHHHOOHOHH")) (.word (digits "OOOOHOOOOHHHOOHOHH")))) (.three (.three (.word (digits "OOOOHOOOOHHHOOHODDIR")) (.word (digits "OOOOHOOOOHHHOOHODDIR")) (.word (digits "OOOOHOOOOHHHOOHODDIR"))) (.word (digits "OOOOHOOOOHHHOOHODDIR")) (.word (digits "OOOOHOOOOHHHOOHODDIR"))))

private theorem part30_checked : gSafe TriplingJoint224225Seven.marks 38 38 part30 10413807 31850496 = true := by
  decide +kernel

private def part31 : NCover := (.three (.word (digits "OOOOHOOOOHHHOOHODDIR")) (.word (digits "OOOOHOOOOHHHOOHODDIR")) (.three (.word (digits "OOOOHOOOOHHHOOHODDIR")) (.word (digits "OOOOHOOOOHHHOOHODDIR")) (.word (digits "OOOOHOOOOHHHOOHODDIR"))))

private theorem part31_checked : gSafe TriplingJoint224225Seven.marks 38 38 part31 26339055 31850496 = true := by
  decide +kernel

private def join20 : NCover := .two part30 part31

private theorem join20_checked : gSafe TriplingJoint224225Seven.marks 38 38 join20 10413807 15925248 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 part30 10413807 31850496 &&
          gSafe TriplingJoint224225Seven.marks 38 38 part31 26339055 31850496) = true
  simp only [part30_checked, part31_checked, Bool.true_and]

private def join21 : NCover := .two part29 join20

private theorem join21_checked : gSafe TriplingJoint224225Seven.marks 38 38 join21 2451183 7962624 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 part29 2451183 15925248 &&
          gSafe TriplingJoint224225Seven.marks 38 38 join20 10413807 15925248) = true
  simp only [part29_checked, join20_checked, Bool.true_and]

private def part32 : NCover := (.three (.three (.word (digits "OOOOHOOOOHHIDIDDDDIDIDDIRHOOOOOHOOHOHHOHODDIIDDIDDIRHOOOOHOHHHHII")) (.word (digits "OOOOHOOOOHHIDIDDDDIDIDDIRHOOOOOHOOHOHHOHODDIIDDIDDIRHOOOOHOHHHHII")) (.word (digits "OOOOHOOOOHHIDIDDDDIDIDDIRHOOOOOHOOHOHHOHODDIIDDIDDIRHOOOOHOHHHHII"))) (.word (digits "OOOOHOOOOHHIDIDDDDIDIDDIRHOOOOOHOOHOHHOHODDIIDDIDDIRHOOOOHOHHHHII")) (.word (digits "OOOOHOOOOHHIDIDDDDIDIDDIRHOOOOOHOOHOHHOHODDIIDDIDDIRHOOOOHOHHHHII")))

private theorem part32_checked : gSafe TriplingJoint224225Seven.marks 38 38 part32 6432495 7962624 = true := by
  decide +kernel

private def join22 : NCover := .two join21 part32

private theorem join22_checked : gSafe TriplingJoint224225Seven.marks 38 38 join22 2451183 3981312 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 join21 2451183 7962624 &&
          gSafe TriplingJoint224225Seven.marks 38 38 part32 6432495 7962624) = true
  simp only [join21_checked, part32_checked, Bool.true_and]

private def join23 : NCover := .two join19 join22

private theorem join23_checked : gSafe TriplingJoint224225Seven.marks 38 38 join23 460527 1990656 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 join19 460527 3981312 &&
          gSafe TriplingJoint224225Seven.marks 38 38 join22 2451183 3981312) = true
  simp only [join19_checked, join22_checked, Bool.true_and]

private def part33 : NCover := (.two (.two (.word (digits "OOOOHOOOOHHIDIDDDDIDIDDIRHOOOOOHOOHOHHOHODDIIDDIDDIRHOOOOHOHHHHII")) (.two (.two (.word (digits "OOOOHOOOOHHHOOHODDIR")) (.two (.word (digits "OOOOHOOOOHHHOOHODDIR")) (.word (digits "OOOOHOOOOHHHOOHOHH")))) (.word (digits "OOOOHOOOOHHHOOHH")))) (.two (.word (digits "OOOOHOOOOHHHOHH")) (.two (.word (digits "OOOOHOOOOHHHOHOH")) (.word (digits "OOOOHOOOOHHIDIDDDDIDIDDIRHOOOOOHOOHOHHOHHHH")))))

private theorem part33_checked : gSafe TriplingJoint224225Seven.marks 38 38 part33 1124079 1990656 = true := by
  decide +kernel

private def part34 : NCover := (.two (.two (.two (.word (digits "OOOOHOOOOHHHOHOH")) (.word (digits "OOOOHOOOOHHIDIDDDDIDIDDIRHOOOOOHOOHOHHOHHHH"))) (.word (digits "OOOOHOOOOHHHOHH"))) (.two (.two (.word (digits "OOOOHOOOOHHHOOHH")) (.two (.two (.word (digits "OOOOHOOOOHHHOOHOHH")) (.word (digits "OOOOHOOOOHHHOOHODDIR"))) (.word (digits "OOOOHOOOOHHHOOHODDIR")))) (.word (digits "OOOOHOOOOHHIDIDDDDIDIDDIRHOOOOOHOOHOHHOHODDIIDDIDDIRHOOOOHOHHHHII"))))

private theorem part34_checked : gSafe TriplingJoint224225Seven.marks 38 38 part34 1787631 5971968 = true := by
  decide +kernel

private def part35 : NCover := (.word (digits "OOOODDDDIDDDIDIIIDIRHOHHOOHOHHHH"))

private theorem part35_checked : gSafe TriplingJoint224225Seven.marks 38 38 part35 3778287 5971968 = true := by
  decide +kernel

private def part36 : NCover := (.two (.two (.word (digits "OOOOHOOOOHHHOHH")) (.two (.word (digits "OOOOHOOOOHHHOHOH")) (.word (digits "OOOOHOOOOHHIDIDDDDIDIDDIRHOOOOOHOOHOHHOHHHH")))) (.two (.word (digits "OOOOHOOOOHHIDIDDDDIDIDDIRHOOOOOHOOHOHHOHODDIIDDIDDIRHOOOOHOHHHHII")) (.two (.word (digits "OOOOHOOOOHHHOOHH")) (.two (.word (digits "OOOOHOOOOHHHOOHODDIR")) (.two (.word (digits "OOOOHOOOOHHHOOHOHH")) (.word (digits "OOOOHOOOOHHHOOHODDIR")))))))

private theorem part36_checked : gSafe TriplingJoint224225Seven.marks 38 38 part36 5768943 5971968 = true := by
  decide +kernel

private def join24 : NCover := .three part34 part35 part36

private theorem join24_checked : gSafe TriplingJoint224225Seven.marks 38 38 join24 1787631 1990656 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 part34 1787631 5971968 &&
          gSafe TriplingJoint224225Seven.marks 38 38 part35 3778287 5971968 &&
          gSafe TriplingJoint224225Seven.marks 38 38 part36 5768943 5971968) = true
  simp only [part34_checked, part35_checked, part36_checked, Bool.true_and]

private def join25 : NCover := .three join23 part33 join24

private theorem join25_checked : gSafe TriplingJoint224225Seven.marks 38 38 join25 460527 663552 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 join23 460527 1990656 &&
          gSafe TriplingJoint224225Seven.marks 38 38 part33 1124079 1990656 &&
          gSafe TriplingJoint224225Seven.marks 38 38 join24 1787631 1990656) = true
  simp only [join23_checked, part33_checked, join24_checked, Bool.true_and]

private def join26 : NCover := .two part26 join25

private theorem join26_checked : gSafe TriplingJoint224225Seven.marks 38 38 join26 128751 331776 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 part26 128751 663552 &&
          gSafe TriplingJoint224225Seven.marks 38 38 join25 460527 663552) = true
  simp only [part26_checked, join25_checked, Bool.true_and]

private def part37 : NCover := (.word (digits "OOOOHOOOOHHIDIIDGOHHHOODDDDIDIDIRHOHOOHHHHH"))

private theorem part37_checked : gSafe TriplingJoint224225Seven.marks 38 38 part37 294639 663552 = true := by
  decide +kernel

private def part38 : NCover := (.three (.two (.two (.word (digits "OOOOHOOOOHHIDIIDGOHHHOODDDDIDIDIRHOHOOHHHHOHH")) (.fork (digits "OOOOHOOOOHHOOHHI") (digits "") (digits "ODDIDIDROOHOHHH"))) (.two (.three (.word (digits "OOOODDDDIDDDIDIIDDIIIRHHHOOOOOHHHHHH")) (.word (digits "ODGOHHIDIIDIDIIDDIRHI")) (.fork (digits "") (digits "") (digits "ODDIIDDIDDIRHOOOOHOHHHH"))) (.three (.fork (digits "") (digits "") (digits "ODDIIDDIDDIRHOOOOHOHHHH")) (.word (digits "OOOODDDDIDDDIDIIDDIIIRHHHOOOOOHHHHHH")) (.word (digits "ODGOHHIDIIDIDIIDDIRHI"))))) (.word (digits "ODGOHHIDIIDIDIIIDIDGOHOHOOHOOHHOHHOHHOHHOHH")) (.word (digits "OOOOHOOOOHHIDIDDDDIDIDDIRHOOOOOHODDIIIIIIIDDDIIDIIGROOHODDIRHOOOOHHHHHH")))

private theorem part38_checked : gSafe TriplingJoint224225Seven.marks 38 38 part38 626415 1990656 = true := by
  decide +kernel

private def part39 : NCover := (.three (.word (digits "OOOOHOOOOHHIDIIDGRDDDIIDIDDIIDIRHOHH")) (.word (digits "OOOOHOOOOHHIDIIDGRDDDIIDIDDIIDIRHOHH")) (.word (digits "OOOODDDDIDDDIDIIIDIRHOHHOOHOHHHH")))

private theorem part39_checked : gSafe TriplingJoint224225Seven.marks 38 38 part39 1289967 1990656 = true := by
  decide +kernel

private def part40 : NCover := (.three (.three (.word (digits "OOOOHOOOOHHIDIDDDDIDIDDIRDIDDDIRHOOHOHHHH")) (.fork (digits "OOOOHOOOOHHIDIDDDDIDIDDIRHOOOOOHOOHOHHHHIDDIDI") (digits "HH") (digits "ODDIIIDIDDIIIIIDIRHOH")) (.word (digits "OOOOHOOOOHHIDIDDDDIDIDDIRDIDDDIRHOOHOHHHH"))) (.word (digits "OOOOHOOOOHHIDIDDDDIDIDDIRDIDDDIRHOOHOHHHH")) (.word (digits "OOOOHOOOOHHIDIDDDDIDIDDIRDIDDDIRHOOHOHHHH")))

private theorem part40_checked : gSafe TriplingJoint224225Seven.marks 38 38 part40 1953519 1990656 = true := by
  decide +kernel

private def join27 : NCover := .three part38 part39 part40

private theorem join27_checked : gSafe TriplingJoint224225Seven.marks 38 38 join27 626415 663552 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 part38 626415 1990656 &&
          gSafe TriplingJoint224225Seven.marks 38 38 part39 1289967 1990656 &&
          gSafe TriplingJoint224225Seven.marks 38 38 part40 1953519 1990656) = true
  simp only [part38_checked, part39_checked, part40_checked, Bool.true_and]

private def join28 : NCover := .two part37 join27

private theorem join28_checked : gSafe TriplingJoint224225Seven.marks 38 38 join28 294639 331776 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 part37 294639 663552 &&
          gSafe TriplingJoint224225Seven.marks 38 38 join27 626415 663552) = true
  simp only [part37_checked, join27_checked, Bool.true_and]

private def join29 : NCover := .two join26 join28

private theorem join29_checked : gSafe TriplingJoint224225Seven.marks 38 38 join29 128751 165888 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 join26 128751 331776 &&
          gSafe TriplingJoint224225Seven.marks 38 38 join28 294639 331776) = true
  simp only [join26_checked, join28_checked, Bool.true_and]

private def join30 : NCover := .two join18 join29

private theorem join30_checked : gSafe TriplingJoint224225Seven.marks 38 38 join30 45807 82944 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 join18 45807 165888 &&
          gSafe TriplingJoint224225Seven.marks 38 38 join29 128751 165888) = true
  simp only [join18_checked, join29_checked, Bool.true_and]

private def join31 : NCover := .two join14 join30

private theorem join31_checked : gSafe TriplingJoint224225Seven.marks 38 38 join31 4335 41472 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 join14 4335 82944 &&
          gSafe TriplingJoint224225Seven.marks 38 38 join30 45807 82944) = true
  simp only [join14_checked, join30_checked, Bool.true_and]

private def part41 : NCover := (.two (.two (.two (.word (digits "ODGOHHOOOHHHHHOH")) (.two (.two (.word (digits "ODGOHHOOOHHHHHOOHODDIIDDDDIIDIIIIIDGOHHOHOHHHHHH")) (.word (digits "ODGOHHOOOHHHHHOOHH"))) (.three (.fork (digits "ODGOHHOOOHHHHH") (digits "") (digits "ODDDDIIDIIIIIDGOHHOHOHHHHHH")) (.fork (digits "ODGOHHOOOHHHHH") (digits "") (digits "ODDDDIIDIIIIIDGOHHOHOHHHHHH")) (.three (.fork (digits "ODGOHHOOOHHHHH") (digits "") (digits "ODDDDIIDIIIIIDGOHHOHOHHHHHH")) (.fork (digits "ODGOHHOOOHHHHH") (digits "") (digits "ODDDDIIDIIIIIDGOHHOHOHHHHHH")) (.fork (digits "ODGOHHOOOHHHHH") (digits "") (digits "ODDDDIIDIIIIIDGOHHOHOHHHHHH")))))) (.word (digits "ODGOHHOOOHHHHHH"))) (.two (.two (.word (digits "ODGOHHOOOHHHHOHH")) (.word (digits "OOOOHOOOHOHHH"))) (.word (digits "ODGOHHIDIIGHOHOOHOHOHHHHII"))))

private theorem part41_checked : gSafe TriplingJoint224225Seven.marks 38 38 part41 25071 82944 = true := by
  decide +kernel

private def part42 : NCover := (.two (.three (.fork (digits "OOOOHOOOHHI") (digits "") (digits "ODDIDIDROOHOHHH")) (.three (.fork (digits "OOOOHOOOHHI") (digits "") (digits "ODDIDIDROOHOHHH")) (.fork (digits "OOOOHOOOHHI") (digits "") (digits "ODDIDIDROOHOHHH")) (.fork (digits "OOOOHOOOHHI") (digits "") (digits "ODDIDIDROOHOHHH"))) (.three (.fork (digits "OOOOHOOOHHI") (digits "") (digits "ODDIDIDROOHOHHH")) (.fork (digits "OOOOHOOOHHI") (digits "") (digits "ODDIDIDROOHOHHH")) (.three (.fork (digits "OOOOHOOOHHI") (digits "") (digits "ODDIDIDROOHOHHH")) (.fork (digits "OOOOHOOOHHI") (digits "") (digits "ODDIDIDROOHOHHH")) (.fork (digits "OOOOHOOOHHI") (digits "") (digits "ODDIDIDROOHOHHH"))))) (.two (.word (digits "OOOOHOOOHHHH")) (.word (digits "OOOOHOOOHHHODDIDDIDIDROOHOHHH"))))

private theorem part42_checked : gSafe TriplingJoint224225Seven.marks 38 38 part42 66543 82944 = true := by
  decide +kernel

private def join32 : NCover := .two part41 part42

private theorem join32_checked : gSafe TriplingJoint224225Seven.marks 38 38 join32 25071 41472 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 part41 25071 82944 &&
          gSafe TriplingJoint224225Seven.marks 38 38 part42 66543 82944) = true
  simp only [part41_checked, part42_checked, Bool.true_and]

private def join33 : NCover := .two join31 join32

private theorem join33_checked : gSafe TriplingJoint224225Seven.marks 38 38 join33 4335 20736 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 join31 4335 41472 &&
          gSafe TriplingJoint224225Seven.marks 38 38 join32 25071 41472) = true
  simp only [join31_checked, join32_checked, Bool.true_and]

private def part43 : NCover := (.word (digits "OOOOHOOHHI"))

private theorem part43_checked : gSafe TriplingJoint224225Seven.marks 38 38 part43 14703 41472 = true := by
  decide +kernel

private def part44 : NCover := (.word (digits "ODGOHHIDIIGHOHOOHOHHHHII"))

private theorem part44_checked : gSafe TriplingJoint224225Seven.marks 38 38 part44 35439 82944 = true := by
  decide +kernel

private def part45 : NCover := (.two (.two (.two (.word (digits "OOOOHOOHOOHOHHI")) (.word (digits "ODGOHHIDIIGHOHGHOHOHHOHHIDDDIIIDIIDGOHHHOOHHHOHHHHI"))) (.word (digits "ODGOHHIDIIGHOHOOHOHHHOHHH"))) (.two (.two (.word (digits "OOOOHOOHOOHHIDDDIDDDIDIDDIRHOOOOOHOOOHHHHHHI")) (.two (.two (.word (digits "OOOOHOOHOOHHIDDDIDDDIDIDDIRHOOOOOHOOOHHHHHOHH")) (.word (digits "OOOOHOOHOOHHOHOH"))) (.word (digits "OOOOHOOHOOHHOHH")))) (.word (digits "OOOOHOOHOOHHH"))))

private theorem part45_checked : gSafe TriplingJoint224225Seven.marks 38 38 part45 76911 165888 = true := by
  decide +kernel

private def part46 : NCover := (.two (.two (.two (.two (.two (.word (digits "OOOOHOOHOOOOHODDIIIIDGOHHOHHHOHHODDDDIDIIIIIIDIDROOHODDIRH")) (.word (digits "ODGOHHIDIIGHOHOOHOHHHOOHHHOOHH"))) (.word (digits "ODGOHHOOOHOOOOHHHHHHI"))) (.word (digits "ODGOHHIDIIGHOHOOHOHHHOOHHHOH"))) (.word (digits "ODGOHHIDIIGHOHOOHOHHHOOHHHH"))) (.word (digits "ODGOHHIDIIGHOHOOHOHHHOOHHIDDDDDIIIDIIDGOHHHOOHHHOOOHHIDIDDIDDDIIIIDIIIIDGOHHOHHOHHOHHHHH")))

private theorem part46_checked : gSafe TriplingJoint224225Seven.marks 38 38 part46 159855 1990656 = true := by
  decide +kernel

private def part47 : NCover := (.two (.word (digits "ODGOHHIDIIGHOHOOHOHHHOOHHIDDDDDIIIDIIDGOHHHOOHHHOOOHHIDIDDIDDDIIIIDIIIIDGOHHOHHOHHOHHHHH")) (.two (.two (.word (digits "ODGOHHIDIIGHOHOOHOHHHOOHHHOH")) (.two (.two (.word (digits "ODGOHHIDIIGHOHOOHOHHHOOHHHOOHH")) (.word (digits "OOOOHOOHOOOOHODDIIIIDGOHHOHHHOHHODDDDIDIIIIIIDIDROOHODDIRH"))) (.word (digits "ODGOHHOOOHOOOOHHHHHHI")))) (.word (digits "ODGOHHIDIIGHOHOOHOHHHOOHHHH"))))

private theorem part47_checked : gSafe TriplingJoint224225Seven.marks 38 38 part47 823407 1990656 = true := by
  decide +kernel

private def part48 : NCover := (.three (.three (.word (digits "OOOOHOOHOOOOHDIIIIDIDDIIIDDDDIDIDIDROOHOHOHHOOOOOHOOOHHOHHDDIDDIIIDIIIIIDDIDDDIRHOOHOHHHHHHHOOOHOHHOO")) (.word (digits "OOOOHOOHOOOOHDIIIIDIDDIIIDDDDIDIDIDROOHOHOHHOOOOOHOOOHHOHHDDIDDIIIDIIIIIDDIDDDIRHOOHOHHHHHHHOOOHOHHOO")) (.word (digits "OOOOHOOHOOOOHDIIIIDIDDIIIDDDDIDIDIDROOHOHOHHOOOOOHOOOHHOHHDDIDDIIIDIIIIIDDIDDDIRHOOHOHHHHHHHOOOHOHHOO"))) (.two (.word (digits "OOOOHOOHOOOOHDIIIIDIDDIIIDDDDIDIDIDROOHOHOHHOOOOOHOOOHHOHHDDIDDIIIDIIIIIDDIDDDIRHOOHOHHHHHHHOOOHOHHOO")) (.word (digits "OOOOHOOHOOOOHOIDIIIIDIDDIIIDDDDIDIDIDROOHOHOHHOOOOOHOOOHHOHHOIDDIDDIIIDIIIIIDGOHHOHOHHHOHHOOHHI"))) (.word (digits "OOOOHOOHOOOOHDIIIIDIDDIIIDDDDIDIDIDROOHOHOHHOOOOOHOOOHHOHHDDIDDIIIDIIIIIDDIDDDIRHOOHOHHHHHHHOOOHOHHOO")))

private theorem part48_checked : gSafe TriplingJoint224225Seven.marks 38 38 part48 1486959 1990656 = true := by
  decide +kernel

private def join34 : NCover := .three part46 part47 part48

private theorem join34_checked : gSafe TriplingJoint224225Seven.marks 38 38 join34 159855 663552 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 part46 159855 1990656 &&
          gSafe TriplingJoint224225Seven.marks 38 38 part47 823407 1990656 &&
          gSafe TriplingJoint224225Seven.marks 38 38 part48 1486959 1990656) = true
  simp only [part46_checked, part47_checked, part48_checked, Bool.true_and]

private def part49 : NCover := (.three (.three (.word (digits "OOOOHOOHOOOOOIIIIIDIDDIIIDDDDIDIDIDROOHOHOHHOOOOOHOOOHHOHOIDIDDIIIDIIIIIDDIDDDIRHOOHOHHHHHHHOOOHOHHOH")) (.word (digits "OOOOHOOHOOOOOIIIIIDIDDIIIDDDDIDIDIDROOHOHOHHOOOOOHOOOHHOHOIDIDDIIIDIIIIIDDIDDDIRHOOHOHHHHHHHOOOHOHHOH")) (.word (digits "OOOOHOOHOOOOOIIIIIDIDDIIIDDDDIDIDIDROOHOHOHHOOOOOHOOOHHOHOIDIDDIIIDIIIIIDDIDDDIRHOOHOHHHHHHHOOOHOHHOH"))) (.word (digits "OOOOHOOHOOOOOIIIIIDIDDIIIDDDDIDIDIDROOHOHOHHOOOOOHOOOHHOHOIDIDDIIIDIIIIIDDIDDDIRHOOHOHHHHHHHOOOHOHHOH")) (.word (digits "OOOOHOOHOOOOOIIIIIDIIDIIIDGOHHOOOHOOOOHOIDIIIIDIIIIDIIDIDIIDDIDGOHOOOHOHHOOHHHOOHHHOOOOIIIIDDDIIDDDIRHOOHOOOHHHHHH")))

private theorem part49_checked : gSafe TriplingJoint224225Seven.marks 38 38 part49 491631 1990656 = true := by
  decide +kernel

private def part50 : NCover := (.two (.two (.word (digits "ODGOHHIDIIGHOHOOHOHHHOOHOHHH")) (.two (.word (digits "OOOOHOOHOOOOOHHHHI")) (.word (digits "ODGOHHIDIIGHOHGHOHOHHOHOHOHHHHI")))) (.word (digits "OOOOHOOHOOOOOHOIDIIIIIDIDDIIIDDDGOOOHHOHHOOHHHOOHHDDIIDIDROOHOOOHDIIDDIRHOOOHHIDIII")))

private theorem part50_checked : gSafe TriplingJoint224225Seven.marks 38 38 part50 1155183 3981312 = true := by
  decide +kernel

private def part51 : NCover := (.two (.three (.two (.three (.fork (digits "") (digits "") (digits "ODDIIDDIDDIRHOOOOHOHHHH")) (.word (digits "ODGOHHIDIIDIDIIDDIRHOOOHH")) (.word (digits "OOOODDDDIDDDIDIIDDIIIRHHHOOOOOHHIDIIIIII"))) (.word (digits "OOOOHODDIIIDDDGOOOHHOHHOOHHIDROOHODDIRHOOOOHHIDIIII"))) (.three (.word (digits "OOOOHOOHOOOOOOHDIIIIIIDIIDIIIDGOHHOOOHOOOOHOOHDIIDIIIIDIIIIDIIDIDIIIDIDGOHOHOOHOOHHOHHOHHHHHOOOOHDIIII")) (.word (digits "OOOOHOOHOOOOOOHDIIIIIIDIIDIIIDGOHHOOOHOOOOHOOHDIIDIIIIDIIIIDIIDIDIIIDIDGOHOHOOHOOHHOHHOHHHHHOOOOHDIIII")) (.word (digits "OOOOHOOHOOOOOOHDIIIIIIDIIDIIIDGOHHOOOHOOOOHOOHDIIDIIIIDIIIIDIIDIDIIIDIDGOHOHOOHOOHHOHHOHHHHHOOOOHDIIII"))) (.three (.word (digits "OOOOHOOHOOOOOOHDIIIIIIDIDDIIIDDDGOOOHHOHHOOHHHOOOHDIIIDIDROOHOOHHIDDDIDDDDDIIIIIDIDROOHOOHOHHHOHHOOOOHDIIIIDDIDDDIDIDDIRHOOOOOHOOOHHOHOOOIIIDIDDIIDDIIIIIIIDDDIDDIRHOOOOHHHHHHHHHOOOHOHHOHHH")) (.word (digits "OOOOHOOHOOOOOOHDIIIIIIDIDDIIIDDDGOOOHHOHHOOHHHOOOHDIIIDIDROOHOOHHIDDDIDDDDDIIIIIDIDROOHOOHOHHHOHHOOOOHDIIIIDDIDDDIDIDDIRHOOOOOHOOOHHOHOOOIIIDIDDIIDDIIIIIIIDDDIDDIRHOOOOHHHHHHHHHOOOHOHHOHHH")) (.word (digits "OOOOHOOHOOOOOOHDIIIIIIDIDDIIIDDDGOOOHHOHHOOHHHOOOHDIIIDIDROOHOOHHIDDDIDDDDDIIIIIDIDROOHOOHOHHHOHHOOOOHDIIIIDDIDDDIDIDDIRHOOOOOHOOOHHOHOOOIIIDIDDIIDDIIIIIIIDDDIDDIRHOOOOHHHHHHHHHOOOHOHHOHHH")))) (.word (digits "OOOOHOOHOOOOOOOIIIIIIIDIDDIIIDDDGOOOHHOHHOOHHHOOOOIIIIDIDROOHOOHOIDIDDIRHOOOOOIIIIIDDIDDDIDIIDIIGHOHOOOOOHHHHHOHHHHII")))

private theorem part51_checked : gSafe TriplingJoint224225Seven.marks 38 38 part51 3145839 3981312 = true := by
  decide +kernel

private def join35 : NCover := .two part50 part51

private theorem join35_checked : gSafe TriplingJoint224225Seven.marks 38 38 join35 1155183 1990656 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 part50 1155183 3981312 &&
          gSafe TriplingJoint224225Seven.marks 38 38 part51 3145839 3981312) = true
  simp only [part50_checked, part51_checked, Bool.true_and]

private def part52 : NCover := (.word (digits "OOOODDDDIDDDIDIIIDIRHOHHOOHOHHHH"))

private theorem part52_checked : gSafe TriplingJoint224225Seven.marks 38 38 part52 1818735 5971968 = true := by
  decide +kernel

private def part53 : NCover := (.three (.three (.word (digits "OOOOHOOHOOOOOIIIIIDIDDIIIDDDGOOOHHOHHOOHHHOOIIDIDROOHOOIIDIIDDDIIDDIIDDIDIDIDIDIIRHHOOHHOOHOHHHHHHHOOOHOHHOH")) (.word (digits "OOOOHOOHOOOOOIIIIIDIDDIIIDDDGOOOHHOHHOOHHHOOIIDIDROOHOOIIDIIDDDIIDDIIDDIDIDIDIDIIRHHOOHHOOHOHHHHHHHOOOHOHHOH")) (.word (digits "OOOOHOOHOOOOOIIIIIDIDDIIIDDDGOOOHHOHHOOHHHOOIIDIDROOHOOIIDIIDDDIIDDIIDDIDIDIDIDIIRHHOOHHOOHOHHHHHHHOOOHOHHOH"))) (.word (digits "OOOOHOOHOOOOOIIIIIDIDDIIIDDDGOOOHHOHHOOHHHOOIIDIDROOHOOIIDIIDDDIIDDIIDDIDIDIDIDIIRHHOOHHOOHOHHHHHHHOOOHOHHOH")) (.word (digits "OOOOHOOHOOOOOIIIIIDIDDIIIDDDGOOOHHOHHOOHHHOOIIDIDROOHOOIIDIIDDDIIDDIIDDIDIDIDIDIIRHHOOHHOOHOHHHHHHHOOOHOHHOH")))

private theorem part53_checked : gSafe TriplingJoint224225Seven.marks 38 38 part53 3809391 17915904 = true := by
  decide +kernel

private def part54 : NCover := (.fork (digits "OOOOHODDIIIDDDGOOOHHOHHOOHHIDROOHODDIRDIDDDIDIDDIRHOOOOOHODDIIIIIIIDIDI") (digits "HHH") (digits "DIRHOHH"))

private theorem part54_checked : gSafe TriplingJoint224225Seven.marks 38 38 part54 9781359 17915904 = true := by
  decide +kernel

private def part55 : NCover := (.three (.word (digits "OOOOHOOHODDIIDDIDIDIDIDIIIIIDIIGHOHOOHOOOHOOHOOHOHOOHHHHHHIII")) (.three (.word (digits "ODDDDIIDDDIDDIIIRHHH")) (.two (.two (.word (digits "OOOOHOOHOOOOOHOIDIIIIIDIDDIIIDDDGOOOHHOHHOOHHHOOHHDDIIDIDROOHOOOHDIIDDIRHOOOHHIDIII")) (.two (.word (digits "ODGOHHIDIIGHOHOOHOHHHOOHOHHH")) (.two (.word (digits "ODGOHHIDIIGHOHGHOHOHHOHOHOHHHHI")) (.word (digits "OOOOHOOHOOOOOHHHHI"))))) (.two (.word (digits "OOOOHOOHOOOOOOOIIIIIIIDIDDIIIDDDGOOOHHOHHOOHHHOOOOIIIIDIDROOHOOHOIDIDDIRHOOOOOIIIIIDDIDDDIDIIDIIGHOHOOOOOHHHHHOHHHHII")) (.two (.word (digits "OOOOHOOHOOOOOOHHIDIIIIDGOHHIDIIDDDIIIDIIDIIIDGRHOOOHODDIIIIDDIIIDIDROOHOOHHOOHOHHHH")) (.word (digits "OOOOHODDIIIDDDGOOOHHOHHOOHHIDROOHODDIRHOOOOHHIDIIII"))))) (.word (digits "ODGOHHIDIIDIDIIIODDIIDIDROOHODDIRH"))) (.fork (digits "") (digits "") (digits "ODDIIIDDDIDIDROOHOHHOHH")))

private theorem part55_checked : gSafe TriplingJoint224225Seven.marks 38 38 part55 15753327 17915904 = true := by
  decide +kernel

private def join36 : NCover := .three part53 part54 part55

private theorem join36_checked : gSafe TriplingJoint224225Seven.marks 38 38 join36 3809391 5971968 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 part53 3809391 17915904 &&
          gSafe TriplingJoint224225Seven.marks 38 38 part54 9781359 17915904 &&
          gSafe TriplingJoint224225Seven.marks 38 38 part55 15753327 17915904) = true
  simp only [part53_checked, part54_checked, part55_checked, Bool.true_and]

private def part56 : NCover := (.three (.word (digits "OOOOHOOHOOOOOIIIIIDIIDIIIDGOHHOOOHOOOOHOIDIIIIDIIIIDIIDDDIIIDGOHHOOHOHOHOOOOOHHHOHOIDIDDDIIIIIDIDIDIIIDIIDDDIRHOOHOOOOOHOHHHOHHOOHHOHHOOIII")) (.three (.word (digits "OOOOHOOHOOOOOIIIIIDIIDIIIDGOHHOOOHOOOOHOIDIIIIDIIIIDIIDDDIIIDGOHHOOHOHOHOOOOOHHHOHOIDIDDDIIIIIDIDIDIIIDIIDDDIRHOOHOOOOOHOHHHOHHOOHHOHHOOIII")) (.word (digits "OOOOHOOHOOOOOIIIIIDIIDIIIDGOHHOOOHOOOOHOIDIIIIDIIIIDIIDDDIIIDGOHHOOHOHOHOOOOOHHHOHOIDIDDDIIIIIDIDIDIIIDIIDDDIRHOOHOOOOOHOHHHOHHOOHHOHHOOIII")) (.word (digits "OOOOHOOHOOOOOIIIIIDIIDIIIDGOHHOOOHOOOOHOIDIIIIDIIIIDIIDDDIIIDGOHHOOHOHOHOOOOOHHHOHOIDIDDDIIIIIDIDIDIIIDIIDDDIRHOOHOOOOOHOHHHOHHOOHHOHHOOIII"))) (.word (digits "OOOOHOOHOOOOOIIIIIDIIDIIIDGOHHOOOHOOOOHOIDIIIIDIIIIDIIDDDIIIDGOHHOOHOHOHOOOOOHHHOHOIDIDDDIIIIIDIDIDIIIDIIDDDIRHOOHOOOOOHOHHHOHHOOHHOHHOOIII")))

private theorem part56_checked : gSafe TriplingJoint224225Seven.marks 38 38 part56 5800047 17915904 = true := by
  decide +kernel

private def part57 : NCover := (.word (digits "OOOOHODDIIIDDDGOOOHHOHHOOHHIDRDDDIIIDIIDIIIDGOHHIDIIDIDIRHOHOOOHOHHHH"))

private theorem part57_checked : gSafe TriplingJoint224225Seven.marks 38 38 part57 11772015 17915904 = true := by
  decide +kernel

private def part58 : NCover := (.three (.three (.word (digits "OOOOHODDIIIIIDIDDIDIIDDIDIDROOHOHHHH")) (.three (.word (digits "OOOOHODDIIIIDDIIDDIIDDDIIIDIDROOHOOHHOHOOOHOHHHH")) (.fork (digits "ODGOHHIDIIDIDIIIDI") (digits "HH") (digits "ODDIDDIIIRHHH")) (.word (digits "OOOOHOOHODDIIDDIDIDIDIDIIIIIDIDIDDIRHOOOOOHHOHOHHOHH"))) (.two (.two (.two (.word (digits "OOOOHODDIIIDDDGOOOHHOHHOOHHIDROOHODDIRHOOOOHHIDIIII")) (.word (digits "OOOOHOOHOOOOOOHHIDIIIIDDIDDDIDIDDIRHOOOOOHODDIIIIIIIDDDIIDIIIIDIIGHOHOOHOHHHHHH"))) (.word (digits "OOOOHOOHOOOOOOOIIIIIIIDIDDIIIDDDGOOOHHOHHOOHHHOOOOIIIIDIDROOHOOHOIDIDDIRHOOOOOIIIIIDDIDDDIDIIDIIGHOHOOOOOHHHHHOHHHHII"))) (.two (.two (.word (digits "ODGOHHIDIIGHOHOOHOHHHOOHOHHH")) (.two (.word (digits "OOOOHOOHOOOOOHHHHI")) (.word (digits "ODGOHHIDIIGHOHGHOHOHHOHOHOHHHHI")))) (.word (digits "OOOOHOOHOOOOOHOIDIIIIIDIDDIIIDDDGOOOHHOHHOOHHHOOHHDDIIDIDROOHOOOHDIIDDIRHOOOHHIDIII"))))) (.fork (digits "OOOOHODDIIIDDDGOOOHHOHHOOHHIDRDDDIIIDIDDIIIIIDII") (digits "OHHOHH") (digits "DIRHOHH")) (.word (digits "OOOOHOOHODDIIDDIDIDIDIDIIIIIDDDIRHOOHOOHOHHOHH")))

private theorem part58_checked : gSafe TriplingJoint224225Seven.marks 38 38 part58 17743983 53747712 = true := by
  decide +kernel

private def part59 : NCover := (.fork (digits "OOOOHODDIIIIIDII") (digits "") (digits "ODDIIDIDROOHODDIRH"))

private theorem part59_checked : gSafe TriplingJoint224225Seven.marks 38 38 part59 35659887 53747712 = true := by
  decide +kernel

private def part60 : NCover := (.fork (digits "OOOOHODDIIIDDDGOOOHHOHHOOHHIDROOHODDIRDIDDDIDIDDIRHOOOOOHODDIIIIIIIDIDI") (digits "HHH") (digits "ODDIIIRHHH"))

private theorem part60_checked : gSafe TriplingJoint224225Seven.marks 38 38 part60 53575791 53747712 = true := by
  decide +kernel

private def join37 : NCover := .three part58 part59 part60

private theorem join37_checked : gSafe TriplingJoint224225Seven.marks 38 38 join37 17743983 17915904 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 part58 17743983 53747712 &&
          gSafe TriplingJoint224225Seven.marks 38 38 part59 35659887 53747712 &&
          gSafe TriplingJoint224225Seven.marks 38 38 part60 53575791 53747712) = true
  simp only [part58_checked, part59_checked, part60_checked, Bool.true_and]

private def join38 : NCover := .three part56 part57 join37

private theorem join38_checked : gSafe TriplingJoint224225Seven.marks 38 38 join38 5800047 5971968 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 part56 5800047 17915904 &&
          gSafe TriplingJoint224225Seven.marks 38 38 part57 11772015 17915904 &&
          gSafe TriplingJoint224225Seven.marks 38 38 join37 17743983 17915904) = true
  simp only [part56_checked, part57_checked, join37_checked, Bool.true_and]

private def join39 : NCover := .three part52 join36 join38

private theorem join39_checked : gSafe TriplingJoint224225Seven.marks 38 38 join39 1818735 1990656 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 part52 1818735 5971968 &&
          gSafe TriplingJoint224225Seven.marks 38 38 join36 3809391 5971968 &&
          gSafe TriplingJoint224225Seven.marks 38 38 join38 5800047 5971968) = true
  simp only [part52_checked, join36_checked, join38_checked, Bool.true_and]

private def join40 : NCover := .three part49 join35 join39

private theorem join40_checked : gSafe TriplingJoint224225Seven.marks 38 38 join40 491631 663552 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 part49 491631 1990656 &&
          gSafe TriplingJoint224225Seven.marks 38 38 join35 1155183 1990656 &&
          gSafe TriplingJoint224225Seven.marks 38 38 join39 1818735 1990656) = true
  simp only [part49_checked, join35_checked, join39_checked, Bool.true_and]

private def join41 : NCover := .two join34 join40

private theorem join41_checked : gSafe TriplingJoint224225Seven.marks 38 38 join41 159855 331776 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 join34 159855 663552 &&
          gSafe TriplingJoint224225Seven.marks 38 38 join40 491631 663552) = true
  simp only [join34_checked, join40_checked, Bool.true_and]

private def part61 : NCover := (.two (.two (.two (.word (digits "OOOOHOOHOOOHHOHH")) (.three (.word (digits "OOOOHOOHOOOHHOHOIDIIDIDDIDDDIDIDDIRHOOOOOHOOOHHOOHHHOIDIDIDDDDIIDIDIIDIIDIIDDIRHOOOHHHHHHHHHOOOHOHHHHOHO")) (.word (digits "OOOODDDDIDDDIDIIIDIRHOHHOOHOHHHH")) (.word (digits "OOOOHOOHOOOHHOHOIDDDDDIDIDDDIIIDDIIIDIDIRHOHOOOOHOHHOOHHOHOHHHHOO")))) (.two (.word (digits "ODGOHHIDIIGHOHOOHOHHHOOOOHHIDIR")) (.two (.word (digits "ODGOHHIDIIGHOHOOHOHHHOOOOHHIDIR")) (.word (digits "ODGOHHIDIIGHOHOOHOHHHOOOOHHHHI"))))) (.two (.two (.two (.two (.word (digits "OOOOHOOHOOOHHHOOHH")) (.word (digits "OOOOHOOHOOOHHHGHODDIIDDIDDIIIRHHH"))) (.fork (digits "OOOOHOOHOOOHHH") (digits "") (digits "ODGOHHIDIIDDDIIDIDIDIRHOHOOHOOHHOHHI"))) (.word (digits "OOOOHOOHOOOHHHOH"))) (.word (digits "OOOOHOOHOOOHHHH"))))

private theorem part61_checked : gSafe TriplingJoint224225Seven.marks 38 38 part61 325743 1990656 = true := by
  decide +kernel

private def part62 : NCover := (.three (.word (digits "OOOOHOOHOOOHHIDIDDIDDDIDIDDIRHOOOOOHOOOHHOOHDIIDDIIIDIIIIIDDIDDDIRHOOHOHHHHHHHOOOHOHHHH")) (.word (digits "OOOOHOOHOOOHHIDIDDIDDDIDIDDIRHOOOOOHOOOHHOOHDIIDDIIIDIIIIIDDIDDDIRHOOHOHHHHHHHOOOHOHHHH")) (.three (.word (digits "OOOOHOOHOOOHHIDIDDIDDDIDIDDIRHOOOOOHOOOHHOOHDIIDDIIIDIIIIIDDIDDDIRHOOHOHHHHHHHOOOHOHHHH")) (.word (digits "OOOOHOOHOOOHHIDIDDIDDDIDIDDIRHOOOOOHOOOHHOOHDIIDDIIIDIIIIIDDIDDDIRHOOHOHHHHHHHOOOHOHHHH")) (.word (digits "OOOOHOOHOOOHHIDIDDIDDDIDIDDIRHOOOOOHOOOHHOOHDIIDDIIIDIIIIIDDIDDDIRHOOHOHHHHHHHOOOHOHHHH"))))

private theorem part62_checked : gSafe TriplingJoint224225Seven.marks 38 38 part62 989295 1990656 = true := by
  decide +kernel

private def part63 : NCover := (.two (.two (.two (.word (digits "ODGOHHIDIIGHOHOOHOHHHOOOOHHIDIR")) (.word (digits "ODGOHHIDIIGHOHOOHOHHHOOOOHHHHI"))) (.word (digits "ODGOHHIDIIGHOHOOHOHHHOOOOHHIDIR"))) (.three (.word (digits "OOOOHOOHOOOHHOHDDDDDIDIDDDIIIDDIIIDIDIRHOHOOOOHOHHOOHHOHOHHHHO")) (.word (digits "OOOOHOOHOOOHHOHDDDDDIDIDDDIIIDDIIIDIDIRHOHOOOOHOHHOOHHOHOHHHHO")) (.three (.word (digits "OOOOHOOHOOOHHOHDDDDDIDIDDDIIIDDIIIDIDIRHOHOOOOHOHHOOHHOHOHHHHO")) (.word (digits "OOOOHOOHOOOHHOHDDDDDIDIDDDIIIDDIIIDIDIRHOHOOOOHOHHOOHHOHOHHHHO")) (.word (digits "OOOOHOOHOOOHHOHDDDDDIDIDDDIIIDDIIIDIDIRHOHOOOOHOHHOOHHOHOHHHHO")))))

private theorem part63_checked : gSafe TriplingJoint224225Seven.marks 38 38 part63 1652847 3981312 = true := by
  decide +kernel

private def part64 : NCover := (.word (digits "OOOOHOOHOOOHHHH"))

private theorem part64_checked : gSafe TriplingJoint224225Seven.marks 38 38 part64 3643503 7962624 = true := by
  decide +kernel

private def part65 : NCover := (.two (.word (digits "OOOOHOOHOOOHHHOOOOHOHHI")) (.three (.word (digits "ODGOHHIDIIDIDIIIDIDGOHOHOOHOOHHOHHOHHHHI")) (.three (.word (digits "OOOODDDDIDDDIDIIDDIIIRHHHOOOOOHHIDIIIIII")) (.fork (digits "") (digits "") (digits "ODDIIDDIDDIRHOOOOHOHHHH")) (.word (digits "ODGOHHIDIIDIDIIDDIRHI"))) (.three (.three (.word (digits "ODGOHHIDIIDIDIIDDIIIIDGOHHOHHHHOHHI")) (.word (digits "OODDDDIDIDDIDDIIDIRHOHHHOOOOHOHHHH")) (.word (digits "ODGOHHIDIIDIDIIIDIIIDGOHHOOOHHHHOR"))) (.word (digits "OOOOHOOHOOOHHHOOOOHODDIIIIDGOHHIDIIDDDIIDIDIDIRHOHOOHOOHHOHHH")) (.word (digits "ODGOHHIDIIDIDIIIDIIDGOHHHOOHHOOOHHIDIR")))))

private theorem part65_checked : gSafe TriplingJoint224225Seven.marks 38 38 part65 7624815 509607936 = true := by
  decide +kernel

private def part66 : NCover := (.three (.three (.three (.word (digits "ODGOHHIDIIDIDIIIDIIIDGOHHOOOHHHHOR")) (.word (digits "OODDDDIDIDDIDDIIDIRHOHHHOOOOHOHHHH")) (.word (digits "ODGOHHIDIIDIDIIDDIIIIDGOHHOHHHHOHHI"))) (.word (digits "ODGOHHIDIIDIDIIIDIIDGOHHHOOHHOOOHHIDIR")) (.word (digits "OOOOHOOHOOOHHHOOOOHODDIIIR"))) (.three (.word (digits "ODGOHHIDIIDIDIIDDIRHI")) (.fork (digits "") (digits "") (digits "ODDIIDDIDDIRHOOOOHOHHHH")) (.word (digits "OOOODDDDIDDDIDIIDDIIIRHHHOOOOOHHIDIIIIII"))) (.word (digits "ODGOHHIDIIDIDIIIDIDGOHOHOOHOOHHOHHOHHHHI")))

private theorem part66_checked : gSafe TriplingJoint224225Seven.marks 38 38 part66 262428783 509607936 = true := by
  decide +kernel

private def join42 : NCover := .two part65 part66

private theorem join42_checked : gSafe TriplingJoint224225Seven.marks 38 38 join42 7624815 254803968 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 part65 7624815 509607936 &&
          gSafe TriplingJoint224225Seven.marks 38 38 part66 262428783 509607936) = true
  simp only [part65_checked, part66_checked, Bool.true_and]

private def part67 : NCover := (.word (digits "OOOOHOOHOOOHHHOOOOHHIDII"))

private theorem part67_checked : gSafe TriplingJoint224225Seven.marks 38 38 part67 135026799 254803968 = true := by
  decide +kernel

private def join43 : NCover := .two join42 part67

private theorem join43_checked : gSafe TriplingJoint224225Seven.marks 38 38 join43 7624815 127401984 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 join42 7624815 254803968 &&
          gSafe TriplingJoint224225Seven.marks 38 38 part67 135026799 254803968) = true
  simp only [join42_checked, part67_checked, Bool.true_and]

private def part68 : NCover := (.two (.word (digits "OOOOHOOHOOOHHHOOOOOOHHIDIIII")) (.three (.three (.fork (digits "") (digits "") (digits "ODDIIDDIDDIRHOOOOHOHHHH")) (.word (digits "ODGOHHIDIIDIDIIDDIRHI")) (.word (digits "OOOODDDDIDDDIDIIDDIIIRHHHOOOOOHHIDIIIIII"))) (.three (.word (digits "OOOOHOOHOOOHHIDIDDIDDDIDIDDIRHOOOOOHODDIIIIIIIDDDIDDIRHOOOOHHHHHH")) (.word (digits "ODGOHHIDIIDIDIIIDIIDGOHHHOOHHOOOHHIDIR")) (.three (.word (digits "ODGOHHIDIIDIDIIDDIIIIDGOHHOHHHHOHHI")) (.word (digits "OODDDDIDIDDIDDIIDIRHOHHHOOOOHOHHHH")) (.word (digits "ODGOHHIDIIDIDIIIDIIIDGOHHOOOHHHHOR")))) (.word (digits "ODGOHHIDIIDIDIIIDIDGOHOHOOHOOHHOHHOHHHHI"))))

private theorem part68_checked : gSafe TriplingJoint224225Seven.marks 38 38 part68 71325807 509607936 = true := by
  decide +kernel

private def part69 : NCover := (.three (.word (digits "ODGOHHIDIIDIDIIIDIDGOHOHOOHOOHHOHHOHHHHI")) (.three (.three (.word (digits "ODGOHHIDIIDIDIIDDIIIIDGOHHOHHHHOHHI")) (.word (digits "ODGOHHIDIIDIDIIIDIIIDGOHHOOOHHHHOR")) (.word (digits "OODDDDIDIDDIDDIIDIRHOHHHOOOOHOHHHH"))) (.word (digits "ODGOHHIDIIDIDIIIDIIDGOHHHOOHHOOOHHIDIR")) (.word (digits "OOOOHOOHOOOHHIDIDDIDDDIDIDDIRHOOOOOHODDIIIIIIIDDDIDDIRHOOOOHHHHHH"))) (.three (.word (digits "ODGOHHIDIIDIDIIDDIRHI")) (.fork (digits "") (digits "") (digits "ODDIIDDIDDIRHOOOOHOHHHH")) (.word (digits "OOOODDDDIDDDIDIIDDIIIRHHHOOOOOHHIDIIIIII"))))

private theorem part69_checked : gSafe TriplingJoint224225Seven.marks 38 38 part69 326129775 509607936 = true := by
  decide +kernel

private def join44 : NCover := .two part68 part69

private theorem join44_checked : gSafe TriplingJoint224225Seven.marks 38 38 join44 71325807 254803968 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 part68 71325807 509607936 &&
          gSafe TriplingJoint224225Seven.marks 38 38 part69 326129775 509607936) = true
  simp only [part68_checked, part69_checked, Bool.true_and]

private def part70 : NCover := (.two (.word (digits "OOOOHOOHOOOHHHOOOOOHHIDIII")) (.three (.three (.word (digits "OOOOHOOHOOOHHHOOOOOHODDIIIIIDGOHHIDIIDDDIIDIDIDIRHOHOOHOOHHOHHH")) (.three (.word (digits "ODGOHHIDIIDIDIIIDIIIDGOHHOOOHHHHOR")) (.word (digits "OODDDDIDIDDIDDIIDIRHOHHHOOOOHOHHHH")) (.word (digits "ODGOHHIDIIDIDIIDDIIIIDGOHHOHHHHOHHI"))) (.word (digits "ODGOHHIDIIDIDIIIDIIDGOHHHOOHHOOOHHIDIR"))) (.three (.word (digits "OOOODDDDIDDDIDIIDDIIIRHHHOOOOOHHIDIIIIII")) (.word (digits "ODGOHHIDIIDIDIIDDIRHI")) (.fork (digits "") (digits "") (digits "ODDIIDDIDDIRHOOOOHOHHHH"))) (.word (digits "ODGOHHIDIIDIDIIIDIDGOHOHOOHOOHHOHHOHHHHI"))))

private theorem part70_checked : gSafe TriplingJoint224225Seven.marks 38 38 part70 198727791 254803968 = true := by
  decide +kernel

private def join45 : NCover := .two join44 part70

private theorem join45_checked : gSafe TriplingJoint224225Seven.marks 38 38 join45 71325807 127401984 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 join44 71325807 254803968 &&
          gSafe TriplingJoint224225Seven.marks 38 38 part70 198727791 254803968) = true
  simp only [join44_checked, part70_checked, Bool.true_and]

private def join46 : NCover := .two join43 join45

private theorem join46_checked : gSafe TriplingJoint224225Seven.marks 38 38 join46 7624815 63700992 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 join43 7624815 127401984 &&
          gSafe TriplingJoint224225Seven.marks 38 38 join45 71325807 127401984) = true
  simp only [join43_checked, join45_checked, Bool.true_and]

private def part71 : NCover := (.two (.word (digits "OOOOHOOHOOOHHHOOOHHI")) (.three (.three (.word (digits "OOOODDDDIDDDIDIIDDIIIRHHHOOOOOHHIDIIIIII")) (.word (digits "ODGOHHIDIIDIDIIDDIRHI")) (.fork (digits "") (digits "") (digits "ODDIIDDIDDIRHOOOOHOHHHH"))) (.word (digits "ODGOHHIDIIDIDIIIDIDGOHOHOOHOOHHOHHOHHHHI")) (.three (.word (digits "ODGOHHIDIIDIDIIIDIIDGOHHHOOHHOOOHHIDIR")) (.word (digits "OOOOHOOHOOOHHHOOOHODDIIIDGOHHIDIIDDDIIDIDIDIRHOHOOHOOHHOHHH")) (.three (.word (digits "ODGOHHIDIIDIDIIIDIIIDGOHHOOOHHHHOR")) (.word (digits "OODDDDIDIDDIDDIIDIRHOHHHOOOOHOHHHH")) (.word (digits "ODGOHHIDIIDIDIIDDIIIIDGOHHOHHHHOHHI"))))))

private theorem part71_checked : gSafe TriplingJoint224225Seven.marks 38 38 part71 39475311 63700992 = true := by
  decide +kernel

private def join47 : NCover := .two join46 part71

private theorem join47_checked : gSafe TriplingJoint224225Seven.marks 38 38 join47 7624815 31850496 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 join46 7624815 63700992 &&
          gSafe TriplingJoint224225Seven.marks 38 38 part71 39475311 63700992) = true
  simp only [join46_checked, part71_checked, Bool.true_and]

private def part72 : NCover := (.two (.word (digits "OOOOHOOHOOOHHHOOHH")) (.word (digits "OOOOHOOHOOOHHHGHODDIIDDIDDIIIRHHH")))

private theorem part72_checked : gSafe TriplingJoint224225Seven.marks 38 38 part72 23550063 31850496 = true := by
  decide +kernel

private def join48 : NCover := .two join47 part72

private theorem join48_checked : gSafe TriplingJoint224225Seven.marks 38 38 join48 7624815 15925248 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 join47 7624815 31850496 &&
          gSafe TriplingJoint224225Seven.marks 38 38 part72 23550063 31850496) = true
  simp only [join47_checked, part72_checked, Bool.true_and]

private def part73 : NCover := (.word (digits "OOOOHOOHOOOHHHOH"))

private theorem part73_checked : gSafe TriplingJoint224225Seven.marks 38 38 part73 15587439 15925248 = true := by
  decide +kernel

private def join49 : NCover := .two join48 part73

private theorem join49_checked : gSafe TriplingJoint224225Seven.marks 38 38 join49 7624815 7962624 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 join48 7624815 15925248 &&
          gSafe TriplingJoint224225Seven.marks 38 38 part73 15587439 15925248) = true
  simp only [join48_checked, part73_checked, Bool.true_and]

private def join50 : NCover := .two part64 join49

private theorem join50_checked : gSafe TriplingJoint224225Seven.marks 38 38 join50 3643503 3981312 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 part64 3643503 7962624 &&
          gSafe TriplingJoint224225Seven.marks 38 38 join49 7624815 7962624) = true
  simp only [part64_checked, join49_checked, Bool.true_and]

private def join51 : NCover := .two part63 join50

private theorem join51_checked : gSafe TriplingJoint224225Seven.marks 38 38 join51 1652847 1990656 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 part63 1652847 3981312 &&
          gSafe TriplingJoint224225Seven.marks 38 38 join50 3643503 3981312) = true
  simp only [part63_checked, join50_checked, Bool.true_and]

private def join52 : NCover := .three part61 part62 join51

private theorem join52_checked : gSafe TriplingJoint224225Seven.marks 38 38 join52 325743 663552 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 part61 325743 1990656 &&
          gSafe TriplingJoint224225Seven.marks 38 38 part62 989295 1990656 &&
          gSafe TriplingJoint224225Seven.marks 38 38 join51 1652847 1990656) = true
  simp only [part61_checked, part62_checked, join51_checked, Bool.true_and]

private def part74 : NCover := (.three (.two (.two (.two (.word (digits "OOOOHODDIIIDDDGOOOHHOHHOOHHHHHHHH")) (.word (digits "OOOOHOOHOOOHOHHH"))) (.word (digits "OOOOHODDIIIDDDGOOOHHOHHOOHHHHHHIDDIDIIDGOHHHOHHHHII"))) (.word (digits "OOOOHOOHOOOHOOIIDIIIDIDDIIIDDDGOOOHHOHHOOHHHHHODDIIDDDDDIIIIIDIDROOHOOHOHHHOHHOHHOI"))) (.two (.word (digits "OOOOHOOHOOOHOOIIDIIIDIDDIIIDDDGOOOHHOHHOOHHHHHODDIIDDDDDIIIIIDIDROOHOOHOHHHOHHOHHOI")) (.two (.two (.word (digits "OOOOHOOHOOOHOHHH")) (.word (digits "OOOOHODDIIIDDDGOOOHHOHHOOHHHHHHHH"))) (.word (digits "OOOOHODDIIIDDDGOOOHHOHHOOHHHHHHIDDIDIIDGOHHHOHHHHII")))) (.three (.word (digits "OOOOHOOHOOOHOIDIIIDIDDIIIDDDDIDIDIDROOHOHOHHOOOOOHOOOHHOOOIIIDDIIIDIIIIIDGOHHOHOHHHOHHOHH")) (.word (digits "OOOOHOOHOOOHOIDIIIDIDDIIIDDDDIDIDIDROOHOHOHHOOOOOHOOOHHOOOIIIDDIIIDIIIIIDGOHHOHOHHHOHHOHH")) (.word (digits "OOOOHOOHOOOHOIDIIIDIIDIIIDGOHHOOOHOOOOOHDIIIIIDIIIIDIIDIDIIDDIDGOHOOOHOHHOOHHHOOHHHOOHHIDDDIDDDIIIIDIIIIDGOHHOHHOHHOHHHHHOHO"))))

private theorem part74_checked : gSafe TriplingJoint224225Seven.marks 38 38 part74 657519 663552 = true := by
  decide +kernel

private def join53 : NCover := .two join52 part74

private theorem join53_checked : gSafe TriplingJoint224225Seven.marks 38 38 join53 325743 331776 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 join52 325743 663552 &&
          gSafe TriplingJoint224225Seven.marks 38 38 part74 657519 663552) = true
  simp only [join52_checked, part74_checked, Bool.true_and]

private def join54 : NCover := .two join41 join53

private theorem join54_checked : gSafe TriplingJoint224225Seven.marks 38 38 join54 159855 165888 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 join41 159855 331776 &&
          gSafe TriplingJoint224225Seven.marks 38 38 join53 325743 331776) = true
  simp only [join41_checked, join53_checked, Bool.true_and]

private def join55 : NCover := .two part45 join54

private theorem join55_checked : gSafe TriplingJoint224225Seven.marks 38 38 join55 76911 82944 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 part45 76911 165888 &&
          gSafe TriplingJoint224225Seven.marks 38 38 join54 159855 165888) = true
  simp only [part45_checked, join54_checked, Bool.true_and]

private def join56 : NCover := .two part44 join55

private theorem join56_checked : gSafe TriplingJoint224225Seven.marks 38 38 join56 35439 41472 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 part44 35439 82944 &&
          gSafe TriplingJoint224225Seven.marks 38 38 join55 76911 82944) = true
  simp only [part44_checked, join55_checked, Bool.true_and]

private def join57 : NCover := .two part43 join56

private theorem join57_checked : gSafe TriplingJoint224225Seven.marks 38 38 join57 14703 20736 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 part43 14703 41472 &&
          gSafe TriplingJoint224225Seven.marks 38 38 join56 35439 41472) = true
  simp only [part43_checked, join56_checked, Bool.true_and]

private def join58 : NCover := .two join33 join57

private theorem join58_checked : gSafe TriplingJoint224225Seven.marks 38 38 join58 4335 10368 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 join33 4335 20736 &&
          gSafe TriplingJoint224225Seven.marks 38 38 join57 14703 20736) = true
  simp only [join33_checked, join57_checked, Bool.true_and]

private def part75 : NCover := (.two (.word (digits "OOOOHOHOHODDIDGOHODDIIIDDIIDIRHOHHHOOHHH")) (.word (digits "OOOOHOHOHH")))

private theorem part75_checked : gSafe TriplingJoint224225Seven.marks 38 38 part75 9519 41472 = true := by
  decide +kernel

private def part76 : NCover := (.two (.word (digits "OOOOHODDIIIDDDGOOOHHOHHHOHHODDDDIDIIIIIDIDROOHODDIRHOOOOOHOHHHHII")) (.two (.word (digits "OOOOHOHOOOHHIDII")) (.three (.three (.word (digits "ODGOHHIDIIGHOHOOHODDIRHOOOOHHIDIIIDDIIDIR")) (.word (digits "ODGOHHIDIIGHOHOOHODDIRHOOOOHHIDIIIDDIIDIR")) (.three (.word (digits "ODGOHHIDIIGHOHOOHODDIRHOOOOHHIDIIIDDIIDIR")) (.word (digits "ODGOHHIDIIGHOHOOHODDIRHOOOOHHIDIIIDDIIDIR")) (.three (.word (digits "ODGOHHIDIIGHOHOOHODDIRHOOOOHHIDIIIDDIIDIR")) (.two (.two (.word (digits "ODGOHHIDIIGHOHOOHODDIRHOOOOHHIDIIIDDIIDIR")) (.word (digits "OOOOHOHOOOHOHHI"))) (.word (digits "ODGOHHIDIIGHOHOOHODDIRHOOOOHHIDIIIDDIIDIR"))) (.word (digits "ODGOHHIDIIGHOHOOHODDIRHOOOOHHIDIIIDDIIDIR"))))) (.word (digits "ODGOHHIDIIGHOHOOHODDIRHOOOOHHIDIIIDDIIDIR")) (.word (digits "ODGOHHIDIIGHOHOOHODDIRHOOOOHHIDIIIDDIIDIR")))))

private theorem part76_checked : gSafe TriplingJoint224225Seven.marks 38 38 part76 30255 82944 = true := by
  decide +kernel

private def part77 : NCover := (.two (.two (.two (.word (digits "OOOOHOHOOHODDIR")) (.word (digits "OOOOHOHOOHOHH"))) (.word (digits "OOOOHOHOOHODDIR"))) (.word (digits "OOOOHOHOOHHI")))

private theorem part77_checked : gSafe TriplingJoint224225Seven.marks 38 38 part77 71727 82944 = true := by
  decide +kernel

private def join59 : NCover := .two part76 part77

private theorem join59_checked : gSafe TriplingJoint224225Seven.marks 38 38 join59 30255 41472 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 part76 30255 82944 &&
          gSafe TriplingJoint224225Seven.marks 38 38 part77 71727 82944) = true
  simp only [part76_checked, part77_checked, Bool.true_and]

private def join60 : NCover := .two part75 join59

private theorem join60_checked : gSafe TriplingJoint224225Seven.marks 38 38 join60 9519 20736 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 part75 9519 41472 &&
          gSafe TriplingJoint224225Seven.marks 38 38 join59 30255 41472) = true
  simp only [part75_checked, join59_checked, Bool.true_and]

private def part78 : NCover := (.word (digits "OOOOHOHH"))

private theorem part78_checked : gSafe TriplingJoint224225Seven.marks 38 38 part78 19887 20736 = true := by
  decide +kernel

private def join61 : NCover := .two join60 part78

private theorem join61_checked : gSafe TriplingJoint224225Seven.marks 38 38 join61 9519 10368 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 join60 9519 20736 &&
          gSafe TriplingJoint224225Seven.marks 38 38 part78 19887 20736) = true
  simp only [join60_checked, part78_checked, Bool.true_and]

private def join62 : NCover := .two join58 join61

private theorem join62_checked : gSafe TriplingJoint224225Seven.marks 38 38 join62 4335 5184 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 join58 4335 10368 &&
          gSafe TriplingJoint224225Seven.marks 38 38 join61 9519 10368) = true
  simp only [join58_checked, join61_checked, Bool.true_and]

def cover : NCover := .two part01 join62

theorem checked : gSafe TriplingJoint224225Seven.marks 38 38 cover 1743 2592 = true := by
  change (gSafe TriplingJoint224225Seven.marks 38 38 part01 1743 5184 &&
          gSafe TriplingJoint224225Seven.marks 38 38 join62 4335 5184) = true
  simp only [part01_checked, join62_checked, Bool.true_and]

theorem descent {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (below : TriplingAgreementBelowWith TriplingJoint224225Seven.rank P B) (k : ℕ)
    (budget : 38*(1743+2592*k) ≤ TriplingJoint224225Seven.rank B) :
    ∃ y, 0<y ∧ y<1743+2592*k ∧ (P (1743+2592*k) ↔ P y) := by
  obtain ⟨y,pos,lt,lab⟩ := gSafe_sound hp (prices TriplingJoint224225Seven.marks)
    below cover 1743 2592 k checked budget
  exact ⟨y,pos,by omega,lab⟩

#print axioms internal_formula
#print axioms height_bands
#print axioms band_exhaustion
#print axioms checkedH6
#print axioms checkedH7
#print axioms checkedH8
#print axioms checkedHigh
#print axioms checkedCore
#print axioms descentCore
#print axioms checked
#print axioms descent
end CollatzConjecture.TriplingJoint224225Group57InternalReturn
