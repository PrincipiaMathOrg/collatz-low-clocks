import Collatz.Community.Ledger.Row314CarryOneCore
import Collatz.Community.Ledger.Row314IndependentOwnOneData000

namespace CollatzConjecture.Row314CarryOne
open Row314IndependentOwnOne
open Row314JointOwnOne
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314OwnOneFullGradeTable (grade)
open private meet from Collatz.Community.Ledger.Row314CompSixCore
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000
theorem ray81_24 (z : ℕ) : CoveredAt (24+81*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(24+81*z)=13906+46656*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=50) (j:=115) (by decide +kernel)
  have start : 13906+46656*z=60562+46656*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨60562,46656⟩) (clock:=6) (level:=1) (period:=9)
    (rs:=tickets81_24) (.attickets81_24) (.btickets81_24) (unchanged (.book81_24)) (by decide +kernel) (z-1) live canPay below

theorem ray81_37 (z : ℕ) : CoveredAt (37+81*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(37+81*z)=21394+46656*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=58) (j:=58) (by decide +kernel)
  have start : 21394+46656*z=68050+46656*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨68050,46656⟩) (clock:=6) (level:=1) (period:=9)
    (rs:=tickets81_37) (.attickets81_37) (.btickets81_37) (unchanged (.book81_37)) (by decide +kernel) (z-1) live canPay below

theorem ray81_20 (z : ℕ) : CoveredAt (20+81*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(20+81*z)=11602+46656*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=49) (j:=106) (by decide +kernel)
  have start : 11602+46656*z=58258+46656*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨58258,46656⟩) (clock:=6) (level:=1) (period:=9)
    (rs:=replace81_20) (.atreplace81_20) (.breplace81_20) safe81_20 check81_20 (z-1) live canPay below

theorem ray81_35 (z : ℕ) : CoveredAt (35+81*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(35+81*z)=20242+46656*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  have start : 20242+46656*z=66898+46656*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨66898,46656⟩) (clock:=6) (level:=1) (period:=9)
    (rs:=replace81_35) (.atreplace81_35) (.breplace81_35) safe81_35 check81_35 (z-1) live canPay below

theorem ray6561_53 (z : ℕ) : CoveredAt (53+6561*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(53+6561*z)=30610+3779136*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=109) (j:=136) (by decide +kernel)
  have start : 30610+3779136*z=3809746+3779136*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨3809746,3779136⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace6561_53) (.atreplace6561_53) (.breplace6561_53) safe6561_53 check6561_53 (z-1) live canPay below

theorem ray6561_2240 (z : ℕ) : CoveredAt (2240+6561*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(2240+6561*z)=1290322+3779136*z := by omega
  rw [begin] at live canPay below ⊢
  have start : 1290322+3779136*z=1290322+3779136*(z-0) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1290322,3779136⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace6561_2240) (.atreplace6561_2240) (.breplace6561_2240) safe6561_2240 check6561_2240 (z-0) live canPay below

theorem ray6561_4427 (z : ℕ) : CoveredAt (4427+6561*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(4427+6561*z)=2550034+3779136*z := by omega
  rw [begin] at live canPay below ⊢
  have start : 2550034+3779136*z=2550034+3779136*(z-0) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2550034,3779136⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace6561_4427) (.atreplace6561_4427) (.breplace6561_4427) safe6561_4427 check6561_4427 (z-0) live canPay below

theorem ray2187_53 (z : ℕ) : CoveredAt (53+2187*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 53+2187*z=53+6561*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray6561_53 (z/3) included inv positive live canPay below
  · have here : 53+2187*z=2240+6561*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray6561_2240 (z/3) included inv positive live canPay below
  · have here : 53+2187*z=4427+6561*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray6561_4427 (z/3) included inv positive live canPay below

theorem ray2187_782 (z : ℕ) : CoveredAt (782+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(782+2187*z)=450514+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  have start : 450514+1259712*z=450514+1259712*(z-0) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨450514,1259712⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace2187_782) (.atreplace2187_782) (.breplace2187_782) safe2187_782 check2187_782 (z-0) live canPay below

theorem ray2187_1511 (z : ℕ) : CoveredAt (1511+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(1511+2187*z)=870418+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  have start : 870418+1259712*z=870418+1259712*(z-0) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨870418,1259712⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace2187_1511) (.atreplace2187_1511) (.breplace2187_1511) safe2187_1511 check2187_1511 (z-0) live canPay below

theorem ray729_53 (z : ℕ) : CoveredAt (53+729*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 53+729*z=53+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_53 (z/3) included inv positive live canPay below
  · have here : 53+729*z=782+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_782 (z/3) included inv positive live canPay below
  · have here : 53+729*z=1511+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_1511 (z/3) included inv positive live canPay below

theorem ray729_296 (z : ℕ) : CoveredAt (296+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(296+729*z)=170578+419904*z := by omega
  rw [begin] at live canPay below ⊢
  have start : 170578+419904*z=170578+419904*(z-0) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨170578,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_296) (.atreplace729_296) (.breplace729_296) safe729_296 check729_296 (z-0) live canPay below

theorem ray729_539 (z : ℕ) : CoveredAt (539+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(539+729*z)=310546+419904*z := by omega
  rw [begin] at live canPay below ⊢
  have start : 310546+419904*z=310546+419904*(z-0) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨310546,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_539) (.atreplace729_539) (.breplace729_539) safe729_539 check729_539 (z-0) live canPay below

theorem ray243_53 (z : ℕ) : CoveredAt (53+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 53+243*z=53+729*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray729_53 (z/3) included inv positive live canPay below
  · have here : 53+243*z=296+729*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray729_296 (z/3) included inv positive live canPay below
  · have here : 53+243*z=539+729*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray729_539 (z/3) included inv positive live canPay below

theorem ray243_134 (z : ℕ) : CoveredAt (134+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(134+243*z)=77266+139968*z := by omega
  rw [begin] at live canPay below ⊢
  have start : 77266+139968*z=77266+139968*(z-0) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨77266,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_134) (.atreplace243_134) (.breplace243_134) safe243_134 check243_134 (z-0) live canPay below

theorem ray729_215 (z : ℕ) : CoveredAt (215+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(215+729*z)=123922+419904*z := by omega
  rw [begin] at live canPay below ⊢
  have start : 123922+419904*z=123922+419904*(z-0) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨123922,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_215) (.atreplace729_215) (.breplace729_215) safe729_215 check729_215 (z-0) live canPay below

theorem ray729_458 (z : ℕ) : CoveredAt (458+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(458+729*z)=263890+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=77) (j:=77) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=49) (j:=49) (by decide +kernel)
  have start : 263890+419904*z=1103698+419904*(z-2) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1103698,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_458) (.atreplace729_458) (.breplace729_458) safe729_458 check729_458 (z-2) live canPay below

theorem ray2187_701 (z : ℕ) : CoveredAt (701+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(701+2187*z)=403858+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  have start : 403858+1259712*z=403858+1259712*(z-0) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨403858,1259712⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace2187_701) (.atreplace2187_701) (.breplace2187_701) safe2187_701 check2187_701 (z-0) live canPay below

theorem ray2187_1430 (z : ℕ) : CoveredAt (1430+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(1430+2187*z)=823762+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  have start : 823762+1259712*z=823762+1259712*(z-0) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨823762,1259712⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace2187_1430) (.atreplace2187_1430) (.breplace2187_1430) safe2187_1430 check2187_1430 (z-0) live canPay below

theorem ray2187_2159 (z : ℕ) : CoveredAt (2159+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(2159+2187*z)=1243666+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  have start : 1243666+1259712*z=1243666+1259712*(z-0) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1243666,1259712⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace2187_2159) (.atreplace2187_2159) (.breplace2187_2159) safe2187_2159 check2187_2159 (z-0) live canPay below

theorem ray729_701 (z : ℕ) : CoveredAt (701+729*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 701+729*z=701+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_701 (z/3) included inv positive live canPay below
  · have here : 701+729*z=1430+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_1430 (z/3) included inv positive live canPay below
  · have here : 701+729*z=2159+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_2159 (z/3) included inv positive live canPay below

theorem ray243_215 (z : ℕ) : CoveredAt (215+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 215+243*z=215+729*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray729_215 (z/3) included inv positive live canPay below
  · have here : 215+243*z=458+729*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray729_458 (z/3) included inv positive live canPay below
  · have here : 215+243*z=701+729*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray729_701 (z/3) included inv positive live canPay below

theorem ray81_53 (z : ℕ) : CoveredAt (53+81*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 53+81*z=53+243*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray243_53 (z/3) included inv positive live canPay below
  · have here : 53+81*z=134+243*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray243_134 (z/3) included inv positive live canPay below
  · have here : 53+81*z=215+243*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray243_215 (z/3) included inv positive live canPay below

theorem ray243_0 (z : ℕ) : CoveredAt (0+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(0+243*z)=82+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=4) (j:=23) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=127) (j:=70) (by decide +kernel)
  have start : 82+139968*z=280018+139968*(z-2) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨280018,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_0) (.atreplace243_0) (.breplace243_0) safe243_0 check243_0 (z-2) live canPay below

theorem ray243_81 (z : ℕ) : CoveredAt (81+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(81+243*z)=46738+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=28) (j:=66) (by decide +kernel)
  have start : 46738+139968*z=186706+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨186706,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_81) (.atreplace243_81) (.breplace243_81) safe243_81 check243_81 (z-1) live canPay below

theorem ray243_54 (z : ℕ) : CoveredAt (54+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(54+243*z)=31186+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=40) (j:=59) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=48) (j:=121) (by decide +kernel)
  by_cases first2 : z=2
  · subst z
    exact meet inv (i:=85) (j:=147) (by decide +kernel)
  by_cases first3 : z=3
  · subst z
    exact meet inv (i:=43) (j:=105) (by decide +kernel)
  have start : 31186+139968*z=591058+139968*(z-4) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨591058,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_54) (.atreplace243_54) (.breplace243_54) safe243_54 check243_54 (z-4) live canPay below

theorem ray243_117 (z : ℕ) : CoveredAt (117+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(117+243*z)=67474+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=42) (j:=145) (by decide +kernel)
  have start : 67474+139968*z=207442+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨207442,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_117) (.atreplace243_117) (.breplace243_117) safe243_117 check243_117 (z-1) live canPay below

theorem ray729_225 (z : ℕ) : CoveredAt (225+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(225+729*z)=129682+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=81) (j:=119) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=106) (j:=71) (by decide +kernel)
  have start : 129682+419904*z=969490+419904*(z-2) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨969490,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_225) (.atreplace729_225) (.breplace729_225) safe729_225 check729_225 (z-2) live canPay below

theorem ray729_468 (z : ℕ) : CoveredAt (468+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(468+729*z)=269650+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=74) (j:=112) (by decide +kernel)
  have start : 269650+419904*z=689554+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨689554,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_468) (.atreplace729_468) (.breplace729_468) safe729_468 check729_468 (z-1) live canPay below

theorem ray729_711 (z : ℕ) : CoveredAt (711+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(711+729*z)=409618+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=54) (j:=106) (by decide +kernel)
  have start : 409618+419904*z=829522+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨829522,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_711) (.atreplace729_711) (.breplace729_711) safe729_711 check729_711 (z-1) live canPay below

theorem ray243_225 (z : ℕ) : CoveredAt (225+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 225+243*z=225+729*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray729_225 (z/3) included inv positive live canPay below
  · have here : 225+243*z=468+729*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray729_468 (z/3) included inv positive live canPay below
  · have here : 225+243*z=711+729*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray729_711 (z/3) included inv positive live canPay below

theorem ray243_18 (z : ℕ) : CoveredAt (18+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(18+243*z)=10450+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=52) (j:=82) (by decide +kernel)
  have start : 10450+139968*z=150418+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨150418,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_18) (.atreplace243_18) (.breplace243_18) safe243_18 check243_18 (z-1) live canPay below

theorem ray243_99 (z : ℕ) : CoveredAt (99+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(99+243*z)=57106+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=56) (j:=159) (by decide +kernel)
  have start : 57106+139968*z=197074+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨197074,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_99) (.atreplace243_99) (.breplace243_99) safe243_99 check243_99 (z-1) live canPay below

theorem ray243_126 (z : ℕ) : CoveredAt (126+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(126+243*z)=72658+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=134) (j:=96) (by decide +kernel)
  have start : 72658+139968*z=212626+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨212626,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_126) (.atreplace243_126) (.breplace243_126) safe243_126 check243_126 (z-1) live canPay below

theorem ray243_234 (z : ℕ) : CoveredAt (234+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(234+243*z)=134866+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=39) (j:=66) (by decide +kernel)
  have start : 134866+139968*z=274834+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨274834,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_234) (.atreplace243_234) (.breplace243_234) safe243_234 check243_234 (z-1) live canPay below

theorem ray243_57 (z : ℕ) : CoveredAt (57+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(57+243*z)=32914+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=112) (j:=20) (by decide +kernel)
  have start : 32914+139968*z=172882+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨172882,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_57) (.atreplace243_57) (.breplace243_57) safe243_57 check243_57 (z-1) live canPay below

theorem ray243_39 (z : ℕ) : CoveredAt (39+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(39+243*z)=22546+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=119) (j:=65) (by decide +kernel)
  have start : 22546+139968*z=162514+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨162514,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_39) (.atreplace243_39) (.breplace243_39) safe243_39 check243_39 (z-1) live canPay below

theorem ray243_120 (z : ℕ) : CoveredAt (120+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(120+243*z)=69202+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=107) (j:=61) (by decide +kernel)
  have start : 69202+139968*z=209170+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨209170,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_120) (.atreplace243_120) (.breplace243_120) safe243_120 check243_120 (z-1) live canPay below

theorem ray243_201 (z : ℕ) : CoveredAt (201+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(201+243*z)=115858+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=30) (j:=141) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=85) (j:=39) (by decide +kernel)
  have start : 115858+139968*z=395794+139968*(z-2) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨395794,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_201) (.atreplace243_201) (.breplace243_201) safe243_201 check243_201 (z-2) live canPay below

theorem ray729_66 (z : ℕ) : CoveredAt (66+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(66+729*z)=38098+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=122) (j:=84) (by decide +kernel)
  have start : 38098+419904*z=458002+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨458002,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_66) (.atreplace729_66) (.breplace729_66) safe729_66 check729_66 (z-1) live canPay below

theorem ray729_309 (z : ℕ) : CoveredAt (309+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(309+729*z)=178066+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=48) (j:=62) (by decide +kernel)
  have start : 178066+419904*z=597970+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨597970,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_309) (.atreplace729_309) (.breplace729_309) safe729_309 check729_309 (z-1) live canPay below

theorem ray729_552 (z : ℕ) : CoveredAt (552+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(552+729*z)=318034+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=78) (j:=78) (by decide +kernel)
  have start : 318034+419904*z=737938+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨737938,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_552) (.atreplace729_552) (.breplace729_552) safe729_552 check729_552 (z-1) live canPay below

theorem ray243_66 (z : ℕ) : CoveredAt (66+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 66+243*z=66+729*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray729_66 (z/3) included inv positive live canPay below
  · have here : 66+243*z=309+729*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray729_309 (z/3) included inv positive live canPay below
  · have here : 66+243*z=552+729*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray729_552 (z/3) included inv positive live canPay below

theorem ray243_147 (z : ℕ) : CoveredAt (147+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(147+243*z)=84754+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=21) (j:=21) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=72) (j:=56) (by decide +kernel)
  have start : 84754+139968*z=364690+139968*(z-2) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨364690,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_147) (.atreplace243_147) (.breplace243_147) safe243_147 check243_147 (z-2) live canPay below

theorem ray243_129 (z : ℕ) : CoveredAt (129+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(129+243*z)=74386+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=39) (j:=96) (by decide +kernel)
  have start : 74386+139968*z=214354+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨214354,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_129) (.atreplace243_129) (.breplace243_129) safe243_129 check243_129 (z-1) live canPay below

theorem ray243_210 (z : ℕ) : CoveredAt (210+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(210+243*z)=121042+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=28) (j:=139) (by decide +kernel)
  have start : 121042+139968*z=261010+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨261010,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_210) (.atreplace243_210) (.breplace243_210) safe243_210 check243_210 (z-1) live canPay below

theorem ray243_168 (z : ℕ) : CoveredAt (168+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(168+243*z)=96850+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=45) (j:=45) (by decide +kernel)
  have start : 96850+139968*z=236818+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨236818,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_168) (.atreplace243_168) (.breplace243_168) safe243_168 check243_168 (z-1) live canPay below

theorem ray243_114 (z : ℕ) : CoveredAt (114+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(114+243*z)=65746+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=28) (j:=28) (by decide +kernel)
  have start : 65746+139968*z=205714+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨205714,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_114) (.atreplace243_114) (.breplace243_114) safe243_114 check243_114 (z-1) live canPay below

end CollatzConjecture.Row314CarryOne
