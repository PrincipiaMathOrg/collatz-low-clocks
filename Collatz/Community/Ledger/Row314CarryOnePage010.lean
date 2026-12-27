import Collatz.Community.Ledger.Row314CarryOneCore
import Collatz.Community.Ledger.Row314IndependentOwnOneData010

namespace CollatzConjecture.Row314CarryOne
open Row314IndependentOwnOne
open Row314JointOwnOne
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314OwnOneFullGradeTable (grade)
open private meet from Collatz.Community.Ledger.Row314CompSixCore
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000
theorem ray729_457 (z : ℕ) : CoveredAt (457+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(457+729*z)=263314+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=41) (j:=41) (by decide +kernel)
  have start : 263314+419904*z=683218+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨683218,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_457) (.atreplace729_457) (.breplace729_457) safe729_457 check729_457 (z-1) live canPay below

theorem ray2187_700 (z : ℕ) : CoveredAt (700+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(700+2187*z)=403282+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=71) (j:=44) (by decide +kernel)
  have start : 403282+1259712*z=1662994+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1662994,1259712⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace2187_700) (.atreplace2187_700) (.breplace2187_700) safe2187_700 check2187_700 (z-1) live canPay below

theorem ray2187_1429 (z : ℕ) : CoveredAt (1429+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(1429+2187*z)=823186+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=102) (j:=48) (by decide +kernel)
  have start : 823186+1259712*z=2082898+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2082898,1259712⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace2187_1429) (.atreplace2187_1429) (.breplace2187_1429) safe2187_1429 check2187_1429 (z-1) live canPay below

theorem ray2187_2158 (z : ℕ) : CoveredAt (2158+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(2158+2187*z)=1243090+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=127) (j:=70) (by decide +kernel)
  have start : 1243090+1259712*z=2502802+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2502802,1259712⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace2187_2158) (.atreplace2187_2158) (.breplace2187_2158) safe2187_2158 check2187_2158 (z-1) live canPay below

theorem ray729_700 (z : ℕ) : CoveredAt (700+729*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 700+729*z=700+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_700 (z/3) included inv positive live canPay below
  · have here : 700+729*z=1429+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_1429 (z/3) included inv positive live canPay below
  · have here : 700+729*z=2158+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_2158 (z/3) included inv positive live canPay below

theorem ray729_79 (z : ℕ) : CoveredAt (79+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(79+729*z)=45586+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=23) (j:=50) (by decide +kernel)
  have start : 45586+419904*z=465490+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨465490,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_79) (.atreplace729_79) (.breplace729_79) safe729_79 check729_79 (z-1) live canPay below

theorem ray729_322 (z : ℕ) : CoveredAt (322+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(322+729*z)=185554+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=51) (j:=51) (by decide +kernel)
  have start : 185554+419904*z=605458+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨605458,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_322) (.atreplace729_322) (.breplace729_322) safe729_322 check729_322 (z-1) live canPay below

theorem ray729_565 (z : ℕ) : CoveredAt (565+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(565+729*z)=325522+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=66) (j:=131) (by decide +kernel)
  have start : 325522+419904*z=745426+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨745426,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_565) (.atreplace729_565) (.breplace729_565) safe729_565 check729_565 (z-1) live canPay below

theorem ray729_484 (z : ℕ) : CoveredAt (484+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(484+729*z)=278866+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=71) (j:=128) (by decide +kernel)
  have start : 278866+419904*z=698770+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨698770,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_484) (.atreplace729_484) (.breplace729_484) safe729_484 check729_484 (z-1) live canPay below

theorem ray2187_2 (z : ℕ) : CoveredAt (2+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(2+2187*z)=1234+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=25) (j:=63) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=113) (j:=94) (by decide +kernel)
  have start : 1234+1259712*z=2520658+1259712*(z-2) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2520658,1259712⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace2187_2) (.atreplace2187_2) (.breplace2187_2) safe2187_2 check2187_2 (z-2) live canPay below

theorem ray2187_731 (z : ℕ) : CoveredAt (731+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(731+2187*z)=421138+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=39) (j:=93) (by decide +kernel)
  have start : 421138+1259712*z=1680850+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1680850,1259712⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace2187_731) (.atreplace2187_731) (.breplace2187_731) safe2187_731 check2187_731 (z-1) live canPay below

theorem ray2187_1460 (z : ℕ) : CoveredAt (1460+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(1460+2187*z)=841042+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=139) (j:=74) (by decide +kernel)
  have start : 841042+1259712*z=2100754+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2100754,1259712⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace2187_1460) (.atreplace2187_1460) (.breplace2187_1460) safe2187_1460 check2187_1460 (z-1) live canPay below

theorem ray729_2 (z : ℕ) : CoveredAt (2+729*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 2+729*z=2+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_2 (z/3) included inv positive live canPay below
  · have here : 2+729*z=731+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_731 (z/3) included inv positive live canPay below
  · have here : 2+729*z=1460+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_1460 (z/3) included inv positive live canPay below

theorem ray729_245 (z : ℕ) : CoveredAt (245+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(245+729*z)=141202+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=108) (j:=97) (by decide +kernel)
  have start : 141202+419904*z=561106+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨561106,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_245) (.atreplace729_245) (.breplace729_245) safe729_245 check729_245 (z-1) live canPay below

theorem ray729_488 (z : ℕ) : CoveredAt (488+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(488+729*z)=281170+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=155) (j:=98) (by decide +kernel)
  have start : 281170+419904*z=701074+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨701074,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_488) (.atreplace729_488) (.breplace729_488) safe729_488 check729_488 (z-1) live canPay below

theorem ray729_569 (z : ℕ) : CoveredAt (569+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(569+729*z)=327826+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=68) (j:=114) (by decide +kernel)
  have start : 327826+419904*z=747730+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨747730,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_569) (.atreplace729_569) (.breplace729_569) safe729_569 check729_569 (z-1) live canPay below

theorem ray729_272 (z : ℕ) : CoveredAt (272+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(272+729*z)=156754+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=124) (j:=105) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=110) (j:=61) (by decide +kernel)
  have start : 156754+419904*z=996562+419904*(z-2) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨996562,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_272) (.atreplace729_272) (.breplace729_272) safe729_272 check729_272 (z-2) live canPay below

theorem ray729_515 (z : ℕ) : CoveredAt (515+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(515+729*z)=296722+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=77) (j:=93) (by decide +kernel)
  have start : 296722+419904*z=716626+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨716626,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_515) (.atreplace729_515) (.breplace729_515) safe729_515 check729_515 (z-1) live canPay below

theorem ray729_137 (z : ℕ) : CoveredAt (137+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(137+729*z)=78994+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=104) (j:=39) (by decide +kernel)
  have start : 78994+419904*z=498898+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨498898,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_137) (.atreplace729_137) (.breplace729_137) safe729_137 check729_137 (z-1) live canPay below

theorem ray729_380 (z : ℕ) : CoveredAt (380+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(380+729*z)=218962+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=58) (j:=58) (by decide +kernel)
  have start : 218962+419904*z=638866+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨638866,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_380) (.atreplace729_380) (.breplace729_380) safe729_380 check729_380 (z-1) live canPay below

theorem ray729_254 (z : ℕ) : CoveredAt (254+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(254+729*z)=146386+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=33) (j:=33) (by decide +kernel)
  have start : 146386+419904*z=566290+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨566290,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_254) (.atreplace729_254) (.breplace729_254) safe729_254 check729_254 (z-1) live canPay below

theorem ray729_497 (z : ℕ) : CoveredAt (497+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(497+729*z)=286354+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=65) (j:=65) (by decide +kernel)
  have start : 286354+419904*z=706258+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨706258,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_497) (.atreplace729_497) (.breplace729_497) safe729_497 check729_497 (z-1) live canPay below

theorem ray729_578 (z : ℕ) : CoveredAt (578+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(578+729*z)=333010+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=54) (j:=81) (by decide +kernel)
  have start : 333010+419904*z=752914+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨752914,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_578) (.atreplace729_578) (.breplace729_578) safe729_578 check729_578 (z-1) live canPay below

theorem ray729_173 (z : ℕ) : CoveredAt (173+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(173+729*z)=99730+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=31) (j:=58) (by decide +kernel)
  have start : 99730+419904*z=519634+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨519634,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_173) (.atreplace729_173) (.breplace729_173) safe729_173 check729_173 (z-1) live canPay below

theorem ray729_416 (z : ℕ) : CoveredAt (416+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(416+729*z)=239698+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=120) (j:=66) (by decide +kernel)
  have start : 239698+419904*z=659602+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨659602,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_416) (.atreplace729_416) (.breplace729_416) safe729_416 check729_416 (z-1) live canPay below

theorem ray729_281 (z : ℕ) : CoveredAt (281+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(281+729*z)=161938+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=125) (j:=52) (by decide +kernel)
  have start : 161938+419904*z=581842+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨581842,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_281) (.atreplace729_281) (.breplace729_281) safe729_281 check729_281 (z-1) live canPay below

theorem ray729_524 (z : ℕ) : CoveredAt (524+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(524+729*z)=301906+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=71) (j:=144) (by decide +kernel)
  have start : 301906+419904*z=721810+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨721810,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=tickets729_524) (.attickets729_524) (.btickets729_524) (unchanged (.book729_524)) (by decide +kernel) (z-1) live canPay below

theorem ray729_200 (z : ℕ) : CoveredAt (200+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(200+729*z)=115282+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=103) (j:=84) (by decide +kernel)
  have start : 115282+419904*z=535186+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨535186,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_200) (.atreplace729_200) (.breplace729_200) safe729_200 check729_200 (z-1) live canPay below

theorem ray729_686 (z : ℕ) : CoveredAt (686+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(686+729*z)=395218+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=29) (j:=29) (by decide +kernel)
  have start : 395218+419904*z=815122+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨815122,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_686) (.atreplace729_686) (.breplace729_686) safe729_686 check729_686 (z-1) live canPay below

theorem ray729_146 (z : ℕ) : CoveredAt (146+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(146+729*z)=84178+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=112) (j:=82) (by decide +kernel)
  have start : 84178+419904*z=504082+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨504082,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_146) (.atreplace729_146) (.breplace729_146) safe729_146 check729_146 (z-1) live canPay below

end CollatzConjecture.Row314CarryOne
