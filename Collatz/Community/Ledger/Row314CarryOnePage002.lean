import Collatz.Community.Ledger.Row314CarryOneCore
import Collatz.Community.Ledger.Row314IndependentOwnOneData002

namespace CollatzConjecture.Row314CarryOne
open Row314IndependentOwnOne
open Row314JointOwnOne
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314OwnOneFullGradeTable (grade)
open private meet from Collatz.Community.Ledger.Row314CompSixCore
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000
theorem ray729_61 (z : ℕ) : CoveredAt (61+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(61+729*z)=35218+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=22) (j:=41) (by decide +kernel)
  have start : 35218+419904*z=455122+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨455122,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_61) (.atreplace729_61) (.breplace729_61) safe729_61 check729_61 (z-1) live canPay below

theorem ray729_304 (z : ℕ) : CoveredAt (304+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(304+729*z)=175186+419904*z := by omega
  rw [begin] at live canPay below ⊢
  have start : 175186+419904*z=175186+419904*(z-0) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨175186,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_304) (.atreplace729_304) (.breplace729_304) safe729_304 check729_304 (z-0) live canPay below

theorem ray729_547 (z : ℕ) : CoveredAt (547+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(547+729*z)=315154+419904*z := by omega
  rw [begin] at live canPay below ⊢
  have start : 315154+419904*z=315154+419904*(z-0) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨315154,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_547) (.atreplace729_547) (.breplace729_547) safe729_547 check729_547 (z-0) live canPay below

theorem ray243_61 (z : ℕ) : CoveredAt (61+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 61+243*z=61+729*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray729_61 (z/3) included inv positive live canPay below
  · have here : 61+243*z=304+729*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray729_304 (z/3) included inv positive live canPay below
  · have here : 61+243*z=547+729*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray729_547 (z/3) included inv positive live canPay below

theorem ray243_142 (z : ℕ) : CoveredAt (142+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(142+243*z)=81874+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=60) (j:=33) (by decide +kernel)
  have start : 81874+139968*z=221842+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨221842,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_142) (.atreplace243_142) (.breplace243_142) safe243_142 check243_142 (z-1) live canPay below

theorem ray243_124 (z : ℕ) : CoveredAt (124+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(124+243*z)=71506+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=64) (j:=48) (by decide +kernel)
  have start : 71506+139968*z=211474+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨211474,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_124) (.atreplace243_124) (.breplace243_124) safe243_124 check243_124 (z-1) live canPay below

theorem ray243_151 (z : ℕ) : CoveredAt (151+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(151+243*z)=87058+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=40) (j:=78) (by decide +kernel)
  have start : 87058+139968*z=227026+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨227026,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_151) (.atreplace243_151) (.breplace243_151) safe243_151 check243_151 (z-1) live canPay below

theorem ray243_25 (z : ℕ) : CoveredAt (25+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(25+243*z)=14482+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=59) (j:=24) (by decide +kernel)
  have start : 14482+139968*z=154450+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨154450,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_25) (.atreplace243_25) (.breplace243_25) safe243_25 check243_25 (z-1) live canPay below

theorem ray243_160 (z : ℕ) : CoveredAt (160+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(160+243*z)=92242+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=82) (j:=63) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=47) (j:=115) (by decide +kernel)
  have start : 92242+139968*z=372178+139968*(z-2) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨372178,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_160) (.atreplace243_160) (.breplace243_160) safe243_160 check243_160 (z-2) live canPay below

theorem ray243_164 (z : ℕ) : CoveredAt (164+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(164+243*z)=94546+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=52) (j:=136) (by decide +kernel)
  have start : 94546+139968*z=234514+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨234514,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_164) (.atreplace243_164) (.breplace243_164) safe243_164 check243_164 (z-1) live canPay below

theorem ray243_110 (z : ℕ) : CoveredAt (110+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(110+243*z)=63442+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=80) (j:=102) (by decide +kernel)
  have start : 63442+139968*z=203410+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨203410,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_110) (.atreplace243_110) (.breplace243_110) safe243_110 check243_110 (z-1) live canPay below

theorem ray243_218 (z : ℕ) : CoveredAt (218+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(218+243*z)=125650+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=54) (j:=84) (by decide +kernel)
  have start : 125650+139968*z=265618+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨265618,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_218) (.atreplace243_218) (.breplace243_218) safe243_218 check243_218 (z-1) live canPay below

theorem ray243_119 (z : ℕ) : CoveredAt (119+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(119+243*z)=68626+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=103) (j:=68) (by decide +kernel)
  have start : 68626+139968*z=208594+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨208594,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_119) (.atreplace243_119) (.breplace243_119) safe243_119 check243_119 (z-1) live canPay below

theorem ray243_47 (z : ℕ) : CoveredAt (47+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(47+243*z)=27154+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=55) (j:=150) (by decide +kernel)
  have start : 27154+139968*z=167122+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨167122,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_47) (.atreplace243_47) (.breplace243_47) safe243_47 check243_47 (z-1) live canPay below

theorem ray243_236 (z : ℕ) : CoveredAt (236+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(236+243*z)=136018+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=127) (j:=127) (by decide +kernel)
  have start : 136018+139968*z=275986+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨275986,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_236) (.atreplace243_236) (.breplace243_236) safe243_236 check243_236 (z-1) live canPay below

theorem ray243_41 (z : ℕ) : CoveredAt (41+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(41+243*z)=23698+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=64) (j:=48) (by decide +kernel)
  have start : 23698+139968*z=163666+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨163666,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_41) (.atreplace243_41) (.breplace243_41) safe243_41 check243_41 (z-1) live canPay below

theorem ray243_122 (z : ℕ) : CoveredAt (122+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(122+243*z)=70354+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=80) (j:=96) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=36) (j:=44) (by decide +kernel)
  have start : 70354+139968*z=350290+139968*(z-2) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨350290,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_122) (.atreplace243_122) (.breplace243_122) safe243_122 check243_122 (z-2) live canPay below

theorem ray243_68 (z : ℕ) : CoveredAt (68+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(68+243*z)=39250+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=56) (j:=56) (by decide +kernel)
  have start : 39250+139968*z=179218+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨179218,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=tickets243_68) (.attickets243_68) (.btickets243_68) (unchanged (.book243_68)) (by decide +kernel) (z-1) live canPay below

theorem ray243_158 (z : ℕ) : CoveredAt (158+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(158+243*z)=91090+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=121) (j:=48) (by decide +kernel)
  have start : 91090+139968*z=231058+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨231058,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_158) (.atreplace243_158) (.breplace243_158) safe243_158 check243_158 (z-1) live canPay below

theorem ray243_8 (z : ℕ) : CoveredAt (8+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(8+243*z)=4690+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=38) (j:=84) (by decide +kernel)
  have start : 4690+139968*z=144658+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨144658,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_8) (.atreplace243_8) (.breplace243_8) safe243_8 check243_8 (z-1) live canPay below

theorem ray243_170 (z : ℕ) : CoveredAt (170+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(170+243*z)=98002+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=41) (j:=90) (by decide +kernel)
  have start : 98002+139968*z=237970+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨237970,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_170) (.atreplace243_170) (.breplace243_170) safe243_170 check243_170 (z-1) live canPay below

theorem ray729_98 (z : ℕ) : CoveredAt (98+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(98+729*z)=56530+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=98) (j:=71) (by decide +kernel)
  have start : 56530+419904*z=476434+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨476434,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_98) (.atreplace729_98) (.breplace729_98) safe729_98 check729_98 (z-1) live canPay below

theorem ray729_341 (z : ℕ) : CoveredAt (341+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(341+729*z)=196498+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=76) (j:=103) (by decide +kernel)
  have start : 196498+419904*z=616402+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨616402,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_341) (.atreplace729_341) (.breplace729_341) safe729_341 check729_341 (z-1) live canPay below

theorem ray729_584 (z : ℕ) : CoveredAt (584+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(584+729*z)=336466+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=95) (j:=122) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=22) (j:=22) (by decide +kernel)
  have start : 336466+419904*z=1176274+419904*(z-2) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1176274,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_584) (.atreplace729_584) (.breplace729_584) safe729_584 check729_584 (z-2) live canPay below

theorem ray243_98 (z : ℕ) : CoveredAt (98+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 98+243*z=98+729*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray729_98 (z/3) included inv positive live canPay below
  · have here : 98+243*z=341+729*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray729_341 (z/3) included inv positive live canPay below
  · have here : 98+243*z=584+729*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray729_584 (z/3) included inv positive live canPay below

theorem ray729_44 (z : ℕ) : CoveredAt (44+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(44+729*z)=25426+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=66) (j:=123) (by decide +kernel)
  have start : 25426+419904*z=445330+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨445330,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_44) (.atreplace729_44) (.breplace729_44) safe729_44 check729_44 (z-1) live canPay below

theorem ray729_287 (z : ℕ) : CoveredAt (287+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(287+729*z)=165394+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=51) (j:=51) (by decide +kernel)
  have start : 165394+419904*z=585298+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨585298,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_287) (.atreplace729_287) (.breplace729_287) safe729_287 check729_287 (z-1) live canPay below

theorem ray729_530 (z : ℕ) : CoveredAt (530+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(530+729*z)=305362+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=56) (j:=64) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=115) (j:=77) (by decide +kernel)
  have start : 305362+419904*z=1145170+419904*(z-2) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1145170,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_530) (.atreplace729_530) (.breplace729_530) safe729_530 check729_530 (z-2) live canPay below

theorem ray243_44 (z : ℕ) : CoveredAt (44+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 44+243*z=44+729*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray729_44 (z/3) included inv positive live canPay below
  · have here : 44+243*z=287+729*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray729_287 (z/3) included inv positive live canPay below
  · have here : 44+243*z=530+729*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray729_530 (z/3) included inv positive live canPay below

theorem ray243_125 (z : ℕ) : CoveredAt (125+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(125+243*z)=72082+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=29) (j:=61) (by decide +kernel)
  have start : 72082+139968*z=212050+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨212050,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_125) (.atreplace243_125) (.breplace243_125) safe243_125 check243_125 (z-1) live canPay below

theorem ray243_71 (z : ℕ) : CoveredAt (71+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(71+243*z)=40978+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=111) (j:=157) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=64) (j:=140) (by decide +kernel)
  have start : 40978+139968*z=320914+139968*(z-2) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨320914,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_71) (.atreplace243_71) (.breplace243_71) safe243_71 check243_71 (z-2) live canPay below

theorem ray243_152 (z : ℕ) : CoveredAt (152+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(152+243*z)=87634+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=62) (j:=62) (by decide +kernel)
  have start : 87634+139968*z=227602+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨227602,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_152) (.atreplace243_152) (.breplace243_152) safe243_152 check243_152 (z-1) live canPay below

theorem ray729_188 (z : ℕ) : CoveredAt (188+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(188+729*z)=108370+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=47) (j:=47) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=44) (j:=98) (by decide +kernel)
  have start : 108370+419904*z=948178+419904*(z-2) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨948178,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_188) (.atreplace729_188) (.breplace729_188) safe729_188 check729_188 (z-2) live canPay below

theorem ray729_431 (z : ℕ) : CoveredAt (431+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(431+729*z)=248338+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=74) (j:=77) (by decide +kernel)
  have start : 248338+419904*z=668242+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨668242,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_431) (.atreplace729_431) (.breplace729_431) safe729_431 check729_431 (z-1) live canPay below

theorem ray729_674 (z : ℕ) : CoveredAt (674+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(674+729*z)=388306+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=165) (j:=111) (by decide +kernel)
  have start : 388306+419904*z=808210+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨808210,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_674) (.atreplace729_674) (.breplace729_674) safe729_674 check729_674 (z-1) live canPay below

theorem ray243_188 (z : ℕ) : CoveredAt (188+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 188+243*z=188+729*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray729_188 (z/3) included inv positive live canPay below
  · have here : 188+243*z=431+729*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray729_431 (z/3) included inv positive live canPay below
  · have here : 188+243*z=674+729*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray729_674 (z/3) included inv positive live canPay below

end CollatzConjecture.Row314CarryOne
