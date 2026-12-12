import Collatz.Community.Ledger.Row314CarryOneCore
import Collatz.Community.Ledger.Row314IndependentOwnOneData018

namespace CollatzConjecture.Row314CarryOne
open Row314IndependentOwnOne
open Row314JointOwnOne
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314OwnOneFullGradeTable (grade)
open private meet from Collatz.Community.Ledger.Row314CompSixCore
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000
theorem ray729_354 (z : ℕ) : CoveredAt (354+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(354+729*z)=203986+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=103) (j:=65) (by decide +kernel)
  have start : 203986+419904*z=623890+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨623890,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_354) (.atreplace729_354) (.breplace729_354) safe729_354 check729_354 (z-1) live canPay below

theorem ray729_381 (z : ℕ) : CoveredAt (381+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(381+729*z)=219538+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=73) (j:=54) (by decide +kernel)
  have start : 219538+419904*z=639442+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨639442,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_381) (.atreplace729_381) (.breplace729_381) safe729_381 check729_381 (z-1) live canPay below

theorem ray2187_393 (z : ℕ) : CoveredAt (393+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(393+2187*z)=226450+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=66) (j:=96) (by decide +kernel)
  have start : 226450+1259712*z=1486162+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1486162,1259712⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace2187_393) (.atreplace2187_393) (.breplace2187_393) safe2187_393 check2187_393 (z-1) live canPay below

theorem ray2187_1122 (z : ℕ) : CoveredAt (1122+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(1122+2187*z)=646354+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=75) (j:=75) (by decide +kernel)
  have start : 646354+1259712*z=1906066+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1906066,1259712⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace2187_1122) (.atreplace2187_1122) (.breplace2187_1122) safe2187_1122 check2187_1122 (z-1) live canPay below

theorem ray2187_1851 (z : ℕ) : CoveredAt (1851+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(1851+2187*z)=1066258+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=63) (j:=114) (by decide +kernel)
  have start : 1066258+1259712*z=2325970+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2325970,1259712⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace2187_1851) (.atreplace2187_1851) (.breplace2187_1851) safe2187_1851 check2187_1851 (z-1) live canPay below

theorem ray729_393 (z : ℕ) : CoveredAt (393+729*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 393+729*z=393+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_393 (z/3) included inv positive live canPay below
  · have here : 393+729*z=1122+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_1122 (z/3) included inv positive live canPay below
  · have here : 393+729*z=1851+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_1851 (z/3) included inv positive live canPay below

theorem ray729_419 (z : ℕ) : CoveredAt (419+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(419+729*z)=241426+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=18) (j:=18) (by decide +kernel)
  have start : 241426+419904*z=661330+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨661330,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_419) (.atreplace729_419) (.breplace729_419) safe729_419 check729_419 (z-1) live canPay below

theorem ray729_434 (z : ℕ) : CoveredAt (434+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(434+729*z)=250066+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=58) (j:=72) (by decide +kernel)
  have start : 250066+419904*z=669970+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨669970,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_434) (.atreplace729_434) (.breplace729_434) safe729_434 check729_434 (z-1) live canPay below

theorem ray729_443 (z : ℕ) : CoveredAt (443+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(443+729*z)=255250+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=60) (j:=87) (by decide +kernel)
  have start : 255250+419904*z=675154+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨675154,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_443) (.atreplace729_443) (.breplace729_443) safe729_443 check729_443 (z-1) live canPay below

theorem ray729_446 (z : ℕ) : CoveredAt (446+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(446+729*z)=256978+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=74) (j:=74) (by decide +kernel)
  have start : 256978+419904*z=676882+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨676882,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_446) (.atreplace729_446) (.breplace729_446) safe729_446 check729_446 (z-1) live canPay below

theorem ray729_452 (z : ℕ) : CoveredAt (452+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(452+729*z)=260434+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=70) (j:=89) (by decide +kernel)
  have start : 260434+419904*z=680338+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨680338,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_452) (.atreplace729_452) (.breplace729_452) safe729_452 check729_452 (z-1) live canPay below

theorem ray2187_456 (z : ℕ) : CoveredAt (456+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(456+2187*z)=262738+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=85) (j:=112) (by decide +kernel)
  have start : 262738+1259712*z=1522450+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1522450,1259712⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace2187_456) (.atreplace2187_456) (.breplace2187_456) safe2187_456 check2187_456 (z-1) live canPay below

theorem ray2187_1185 (z : ℕ) : CoveredAt (1185+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(1185+2187*z)=682642+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=61) (j:=80) (by decide +kernel)
  have start : 682642+1259712*z=1942354+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1942354,1259712⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace2187_1185) (.atreplace2187_1185) (.breplace2187_1185) safe2187_1185 check2187_1185 (z-1) live canPay below

theorem ray2187_1914 (z : ℕ) : CoveredAt (1914+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(1914+2187*z)=1102546+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=111) (j:=92) (by decide +kernel)
  have start : 1102546+1259712*z=2362258+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2362258,1259712⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace2187_1914) (.atreplace2187_1914) (.breplace2187_1914) safe2187_1914 check2187_1914 (z-1) live canPay below

theorem ray729_456 (z : ℕ) : CoveredAt (456+729*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 456+729*z=456+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_456 (z/3) included inv positive live canPay below
  · have here : 456+729*z=1185+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_1185 (z/3) included inv positive live canPay below
  · have here : 456+729*z=1914+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_1914 (z/3) included inv positive live canPay below

theorem ray729_462 (z : ℕ) : CoveredAt (462+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(462+729*z)=266194+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=75) (j:=56) (by decide +kernel)
  have start : 266194+419904*z=686098+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨686098,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_462) (.atreplace729_462) (.breplace729_462) safe729_462 check729_462 (z-1) live canPay below

theorem ray729_470 (z : ℕ) : CoveredAt (470+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(470+729*z)=270802+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=38) (j:=38) (by decide +kernel)
  have start : 270802+419904*z=690706+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨690706,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=tickets729_470) (.attickets729_470) (.btickets729_470) (unchanged (.book729_470)) (by decide +kernel) (z-1) live canPay below

theorem ray729_489 (z : ℕ) : CoveredAt (489+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(489+729*z)=281746+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=82) (j:=52) (by decide +kernel)
  have start : 281746+419904*z=701650+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨701650,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_489) (.atreplace729_489) (.breplace729_489) safe729_489 check729_489 (z-1) live canPay below

theorem ray729_492 (z : ℕ) : CoveredAt (492+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(492+729*z)=283474+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=60) (j:=198) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=104) (j:=66) (by decide +kernel)
  have start : 283474+419904*z=1123282+419904*(z-2) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1123282,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_492) (.atreplace729_492) (.breplace729_492) safe729_492 check729_492 (z-2) live canPay below

theorem ray729_495 (z : ℕ) : CoveredAt (495+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(495+729*z)=285202+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=71) (j:=101) (by decide +kernel)
  have start : 285202+419904*z=705106+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨705106,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_495) (.atreplace729_495) (.breplace729_495) safe729_495 check729_495 (z-1) live canPay below

theorem ray729_498 (z : ℕ) : CoveredAt (498+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(498+729*z)=286930+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=136) (j:=174) (by decide +kernel)
  have start : 286930+419904*z=706834+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨706834,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_498) (.atreplace729_498) (.breplace729_498) safe729_498 check729_498 (z-1) live canPay below

theorem ray2187_513 (z : ℕ) : CoveredAt (513+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(513+2187*z)=295570+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=52) (j:=163) (by decide +kernel)
  have start : 295570+1259712*z=1555282+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1555282,1259712⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace2187_513) (.atreplace2187_513) (.breplace2187_513) safe2187_513 check2187_513 (z-1) live canPay below

theorem ray2187_1242 (z : ℕ) : CoveredAt (1242+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(1242+2187*z)=715474+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=87) (j:=60) (by decide +kernel)
  have start : 715474+1259712*z=1975186+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1975186,1259712⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace2187_1242) (.atreplace2187_1242) (.breplace2187_1242) safe2187_1242 check2187_1242 (z-1) live canPay below

theorem ray2187_1971 (z : ℕ) : CoveredAt (1971+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(1971+2187*z)=1135378+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=111) (j:=81) (by decide +kernel)
  have start : 1135378+1259712*z=2395090+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2395090,1259712⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace2187_1971) (.atreplace2187_1971) (.breplace2187_1971) safe2187_1971 check2187_1971 (z-1) live canPay below

theorem ray729_513 (z : ℕ) : CoveredAt (513+729*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 513+729*z=513+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_513 (z/3) included inv positive live canPay below
  · have here : 513+729*z=1242+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_1242 (z/3) included inv positive live canPay below
  · have here : 513+729*z=1971+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_1971 (z/3) included inv positive live canPay below

theorem ray729_532 (z : ℕ) : CoveredAt (532+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(532+729*z)=306514+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=66) (j:=66) (by decide +kernel)
  have start : 306514+419904*z=726418+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨726418,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=tickets729_532) (.attickets729_532) (.btickets729_532) (unchanged (.book729_532)) (by decide +kernel) (z-1) live canPay below

theorem ray729_535 (z : ℕ) : CoveredAt (535+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(535+729*z)=308242+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=125) (j:=68) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=34) (j:=34) (by decide +kernel)
  have start : 308242+419904*z=1148050+419904*(z-2) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1148050,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_535) (.atreplace729_535) (.breplace729_535) safe729_535 check729_535 (z-2) live canPay below

theorem ray729_549 (z : ℕ) : CoveredAt (549+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(549+729*z)=316306+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=155) (j:=66) (by decide +kernel)
  have start : 316306+419904*z=736210+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨736210,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_549) (.atreplace729_549) (.breplace729_549) safe729_549 check729_549 (z-1) live canPay below

theorem ray729_556 (z : ℕ) : CoveredAt (556+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(556+729*z)=320338+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=79) (j:=47) (by decide +kernel)
  have start : 320338+419904*z=740242+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨740242,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_556) (.atreplace729_556) (.breplace729_556) safe729_556 check729_556 (z-1) live canPay below

theorem ray2187_601 (z : ℕ) : CoveredAt (601+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(601+2187*z)=346258+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=42) (j:=96) (by decide +kernel)
  have start : 346258+1259712*z=1605970+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1605970,1259712⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace2187_601) (.atreplace2187_601) (.breplace2187_601) safe2187_601 check2187_601 (z-1) live canPay below

theorem ray2187_1330 (z : ℕ) : CoveredAt (1330+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(1330+2187*z)=766162+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=139) (j:=185) (by decide +kernel)
  have start : 766162+1259712*z=2025874+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2025874,1259712⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace2187_1330) (.atreplace2187_1330) (.breplace2187_1330) safe2187_1330 check2187_1330 (z-1) live canPay below

theorem ray2187_2059 (z : ℕ) : CoveredAt (2059+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(2059+2187*z)=1186066+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=108) (j:=165) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=90) (j:=128) (by decide +kernel)
  have start : 1186066+1259712*z=3705490+1259712*(z-2) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨3705490,1259712⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace2187_2059) (.atreplace2187_2059) (.breplace2187_2059) safe2187_2059 check2187_2059 (z-2) live canPay below

theorem ray729_601 (z : ℕ) : CoveredAt (601+729*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 601+729*z=601+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_601 (z/3) included inv positive live canPay below
  · have here : 601+729*z=1330+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_1330 (z/3) included inv positive live canPay below
  · have here : 601+729*z=2059+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_2059 (z/3) included inv positive live canPay below

theorem ray2187_607 (z : ℕ) : CoveredAt (607+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(607+2187*z)=349714+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=168) (j:=65) (by decide +kernel)
  have start : 349714+1259712*z=1609426+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1609426,1259712⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace2187_607) (.atreplace2187_607) (.breplace2187_607) safe2187_607 check2187_607 (z-1) live canPay below

theorem ray2187_1336 (z : ℕ) : CoveredAt (1336+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(1336+2187*z)=769618+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=34) (j:=123) (by decide +kernel)
  have start : 769618+1259712*z=2029330+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2029330,1259712⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace2187_1336) (.atreplace2187_1336) (.breplace2187_1336) safe2187_1336 check2187_1336 (z-1) live canPay below

theorem ray2187_2065 (z : ℕ) : CoveredAt (2065+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(2065+2187*z)=1189522+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=33) (j:=98) (by decide +kernel)
  have start : 1189522+1259712*z=2449234+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2449234,1259712⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace2187_2065) (.atreplace2187_2065) (.breplace2187_2065) safe2187_2065 check2187_2065 (z-1) live canPay below

theorem ray729_607 (z : ℕ) : CoveredAt (607+729*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 607+729*z=607+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_607 (z/3) included inv positive live canPay below
  · have here : 607+729*z=1336+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_1336 (z/3) included inv positive live canPay below
  · have here : 607+729*z=2065+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_2065 (z/3) included inv positive live canPay below

theorem ray729_614 (z : ℕ) : CoveredAt (614+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(614+729*z)=353746+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=118) (j:=53) (by decide +kernel)
  have start : 353746+419904*z=773650+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨773650,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_614) (.atreplace729_614) (.breplace729_614) safe729_614 check729_614 (z-1) live canPay below

theorem ray729_621 (z : ℕ) : CoveredAt (621+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(621+729*z)=357778+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=30) (j:=95) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=36) (j:=36) (by decide +kernel)
  have start : 357778+419904*z=1197586+419904*(z-2) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1197586,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_621) (.atreplace729_621) (.breplace729_621) safe729_621 check729_621 (z-2) live canPay below

end CollatzConjecture.Row314CarryOne
