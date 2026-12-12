import Collatz.Community.Ledger.Row314CarryOneCore
import Collatz.Community.Ledger.Row314IndependentOwnOneData022

namespace CollatzConjecture.Row314CarryOne
open Row314IndependentOwnOne
open Row314JointOwnOne
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314OwnOneFullGradeTable (grade)
open private meet from Collatz.Community.Ledger.Row314CompSixCore
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000
theorem ray729_570 (z : ℕ) : CoveredAt (570+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(570+729*z)=328402+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=50) (j:=50) (by decide +kernel)
  have start : 328402+419904*z=748306+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨748306,419904⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace729_570) (.atreplace729_570) (.breplace729_570) safe729_570 check729_570 (z-1) live canPay below

theorem ray729_576 (z : ℕ) : CoveredAt (576+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(576+729*z)=331858+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=76) (j:=179) (by decide +kernel)
  have start : 331858+419904*z=751762+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨751762,419904⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace729_576) (.atreplace729_576) (.breplace729_576) safe729_576 check729_576 (z-1) live canPay below

theorem ray729_582 (z : ℕ) : CoveredAt (582+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(582+729*z)=335314+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=80) (j:=156) (by decide +kernel)
  have start : 335314+419904*z=755218+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨755218,419904⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace729_582) (.atreplace729_582) (.breplace729_582) safe729_582 check729_582 (z-1) live canPay below

theorem ray2187_594 (z : ℕ) : CoveredAt (594+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(594+2187*z)=342226+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=75) (j:=75) (by decide +kernel)
  have start : 342226+1259712*z=1601938+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1601938,1259712⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace2187_594) (.atreplace2187_594) (.breplace2187_594) safe2187_594 check2187_594 (z-1) live canPay below

theorem ray2187_1323 (z : ℕ) : CoveredAt (1323+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(1323+2187*z)=762130+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=112) (j:=82) (by decide +kernel)
  have start : 762130+1259712*z=2021842+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2021842,1259712⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace2187_1323) (.atreplace2187_1323) (.breplace2187_1323) safe2187_1323 check2187_1323 (z-1) live canPay below

theorem ray2187_2052 (z : ℕ) : CoveredAt (2052+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(2052+2187*z)=1182034+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=57) (j:=79) (by decide +kernel)
  have start : 1182034+1259712*z=2441746+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2441746,1259712⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace2187_2052) (.atreplace2187_2052) (.breplace2187_2052) safe2187_2052 check2187_2052 (z-1) live canPay below

theorem ray729_594 (z : ℕ) : CoveredAt (594+729*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 594+729*z=594+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_594 (z/3) included inv positive live canPay below
  · have here : 594+729*z=1323+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_1323 (z/3) included inv positive live canPay below
  · have here : 594+729*z=2052+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_2052 (z/3) included inv positive live canPay below

theorem ray2187_595 (z : ℕ) : CoveredAt (595+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(595+2187*z)=342802+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=36) (j:=125) (by decide +kernel)
  have start : 342802+1259712*z=1602514+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1602514,1259712⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace2187_595) (.atreplace2187_595) (.breplace2187_595) safe2187_595 check2187_595 (z-1) live canPay below

theorem ray2187_1324 (z : ℕ) : CoveredAt (1324+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(1324+2187*z)=762706+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=160) (j:=133) (by decide +kernel)
  have start : 762706+1259712*z=2022418+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2022418,1259712⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace2187_1324) (.atreplace2187_1324) (.breplace2187_1324) safe2187_1324 check2187_1324 (z-1) live canPay below

theorem ray2187_2053 (z : ℕ) : CoveredAt (2053+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(2053+2187*z)=1182610+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=40) (j:=189) (by decide +kernel)
  have start : 1182610+1259712*z=2442322+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2442322,1259712⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace2187_2053) (.atreplace2187_2053) (.breplace2187_2053) safe2187_2053 check2187_2053 (z-1) live canPay below

theorem ray729_595 (z : ℕ) : CoveredAt (595+729*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 595+729*z=595+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_595 (z/3) included inv positive live canPay below
  · have here : 595+729*z=1324+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_1324 (z/3) included inv positive live canPay below
  · have here : 595+729*z=2053+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_2053 (z/3) included inv positive live canPay below

theorem ray729_599 (z : ℕ) : CoveredAt (599+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(599+729*z)=345106+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=84) (j:=114) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=113) (j:=132) (by decide +kernel)
  have start : 345106+419904*z=1184914+419904*(z-2) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1184914,419904⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace729_599) (.atreplace729_599) (.breplace729_599) safe729_599 check729_599 (z-2) live canPay below

theorem ray2187_622 (z : ℕ) : CoveredAt (622+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(622+2187*z)=358354+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=149) (j:=49) (by decide +kernel)
  have start : 358354+1259712*z=1618066+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1618066,1259712⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace2187_622) (.atreplace2187_622) (.breplace2187_622) safe2187_622 check2187_622 (z-1) live canPay below

theorem ray2187_1351 (z : ℕ) : CoveredAt (1351+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(1351+2187*z)=778258+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=120) (j:=82) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=142) (j:=123) (by decide +kernel)
  have start : 778258+1259712*z=3297682+1259712*(z-2) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨3297682,1259712⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace2187_1351) (.atreplace2187_1351) (.breplace2187_1351) safe2187_1351 check2187_1351 (z-2) live canPay below

theorem ray2187_2080 (z : ℕ) : CoveredAt (2080+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(2080+2187*z)=1198162+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=53) (j:=53) (by decide +kernel)
  have start : 1198162+1259712*z=2457874+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2457874,1259712⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace2187_2080) (.atreplace2187_2080) (.breplace2187_2080) safe2187_2080 check2187_2080 (z-1) live canPay below

theorem ray729_622 (z : ℕ) : CoveredAt (622+729*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 622+729*z=622+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_622 (z/3) included inv positive live canPay below
  · have here : 622+729*z=1351+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_1351 (z/3) included inv positive live canPay below
  · have here : 622+729*z=2080+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_2080 (z/3) included inv positive live canPay below

theorem ray729_623 (z : ℕ) : CoveredAt (623+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(623+729*z)=358930+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=46) (j:=130) (by decide +kernel)
  have start : 358930+419904*z=778834+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨778834,419904⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace729_623) (.atreplace729_623) (.breplace729_623) safe729_623 check729_623 (z-1) live canPay below

theorem ray729_632 (z : ℕ) : CoveredAt (632+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(632+729*z)=364114+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=57) (j:=109) (by decide +kernel)
  have start : 364114+419904*z=784018+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨784018,419904⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace729_632) (.atreplace729_632) (.breplace729_632) safe729_632 check729_632 (z-1) live canPay below

theorem ray729_636 (z : ℕ) : CoveredAt (636+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(636+729*z)=366418+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=47) (j:=66) (by decide +kernel)
  have start : 366418+419904*z=786322+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨786322,419904⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=tickets729_636) (.attickets729_636) (.btickets729_636) (unchanged (.book729_636)) (by decide +kernel) (z-1) live canPay below

theorem ray2187_640 (z : ℕ) : CoveredAt (640+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(640+2187*z)=368722+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=32) (j:=97) (by decide +kernel)
  have start : 368722+1259712*z=1628434+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1628434,1259712⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace2187_640) (.atreplace2187_640) (.breplace2187_640) safe2187_640 check2187_640 (z-1) live canPay below

theorem ray2187_1369 (z : ℕ) : CoveredAt (1369+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(1369+2187*z)=788626+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=53) (j:=61) (by decide +kernel)
  have start : 788626+1259712*z=2048338+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2048338,1259712⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace2187_1369) (.atreplace2187_1369) (.breplace2187_1369) safe2187_1369 check2187_1369 (z-1) live canPay below

theorem ray2187_2098 (z : ℕ) : CoveredAt (2098+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(2098+2187*z)=1208530+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=43) (j:=73) (by decide +kernel)
  have start : 1208530+1259712*z=2468242+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2468242,1259712⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace2187_2098) (.atreplace2187_2098) (.breplace2187_2098) safe2187_2098 check2187_2098 (z-1) live canPay below

theorem ray729_640 (z : ℕ) : CoveredAt (640+729*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 640+729*z=640+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_640 (z/3) included inv positive live canPay below
  · have here : 640+729*z=1369+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_1369 (z/3) included inv positive live canPay below
  · have here : 640+729*z=2098+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_2098 (z/3) included inv positive live canPay below

theorem ray2187_641 (z : ℕ) : CoveredAt (641+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(641+2187*z)=369298+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=38) (j:=73) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=64) (j:=148) (by decide +kernel)
  have start : 369298+1259712*z=2888722+1259712*(z-2) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2888722,1259712⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace2187_641) (.atreplace2187_641) (.breplace2187_641) safe2187_641 check2187_641 (z-2) live canPay below

theorem ray2187_1370 (z : ℕ) : CoveredAt (1370+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(1370+2187*z)=789202+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=58) (j:=80) (by decide +kernel)
  have start : 789202+1259712*z=2048914+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2048914,1259712⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace2187_1370) (.atreplace2187_1370) (.breplace2187_1370) safe2187_1370 check2187_1370 (z-1) live canPay below

theorem ray2187_2099 (z : ℕ) : CoveredAt (2099+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(2099+2187*z)=1209106+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=70) (j:=211) (by decide +kernel)
  have start : 1209106+1259712*z=2468818+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2468818,1259712⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace2187_2099) (.atreplace2187_2099) (.breplace2187_2099) safe2187_2099 check2187_2099 (z-1) live canPay below

theorem ray729_641 (z : ℕ) : CoveredAt (641+729*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 641+729*z=641+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_641 (z/3) included inv positive live canPay below
  · have here : 641+729*z=1370+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_1370 (z/3) included inv positive live canPay below
  · have here : 641+729*z=2099+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_2099 (z/3) included inv positive live canPay below

theorem ray729_649 (z : ℕ) : CoveredAt (649+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(649+729*z)=373906+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=40) (j:=67) (by decide +kernel)
  have start : 373906+419904*z=793810+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨793810,419904⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace729_649) (.atreplace729_649) (.breplace729_649) safe729_649 check729_649 (z-1) live canPay below

theorem ray2187_664 (z : ℕ) : CoveredAt (664+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(664+2187*z)=382546+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=48) (j:=140) (by decide +kernel)
  have start : 382546+1259712*z=1642258+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1642258,1259712⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace2187_664) (.atreplace2187_664) (.breplace2187_664) safe2187_664 check2187_664 (z-1) live canPay below

theorem ray2187_1393 (z : ℕ) : CoveredAt (1393+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(1393+2187*z)=802450+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=63) (j:=120) (by decide +kernel)
  have start : 802450+1259712*z=2062162+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2062162,1259712⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace2187_1393) (.atreplace2187_1393) (.breplace2187_1393) safe2187_1393 check2187_1393 (z-1) live canPay below

theorem ray2187_2122 (z : ℕ) : CoveredAt (2122+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(2122+2187*z)=1222354+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=70) (j:=119) (by decide +kernel)
  have start : 1222354+1259712*z=2482066+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2482066,1259712⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace2187_2122) (.atreplace2187_2122) (.breplace2187_2122) safe2187_2122 check2187_2122 (z-1) live canPay below

theorem ray729_664 (z : ℕ) : CoveredAt (664+729*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 664+729*z=664+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_664 (z/3) included inv positive live canPay below
  · have here : 664+729*z=1393+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_1393 (z/3) included inv positive live canPay below
  · have here : 664+729*z=2122+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_2122 (z/3) included inv positive live canPay below

theorem ray2187_691 (z : ℕ) : CoveredAt (691+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(691+2187*z)=398098+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=62) (j:=165) (by decide +kernel)
  have start : 398098+1259712*z=1657810+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1657810,1259712⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace2187_691) (.atreplace2187_691) (.breplace2187_691) safe2187_691 check2187_691 (z-1) live canPay below

theorem ray2187_1420 (z : ℕ) : CoveredAt (1420+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(1420+2187*z)=818002+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=101) (j:=90) (by decide +kernel)
  have start : 818002+1259712*z=2077714+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2077714,1259712⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace2187_1420) (.atreplace2187_1420) (.breplace2187_1420) safe2187_1420 check2187_1420 (z-1) live canPay below

theorem ray2187_2149 (z : ℕ) : CoveredAt (2149+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(2149+2187*z)=1237906+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=108) (j:=89) (by decide +kernel)
  have start : 1237906+1259712*z=2497618+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2497618,1259712⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace2187_2149) (.atreplace2187_2149) (.breplace2187_2149) safe2187_2149 check2187_2149 (z-1) live canPay below

theorem ray729_691 (z : ℕ) : CoveredAt (691+729*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 691+729*z=691+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_691 (z/3) included inv positive live canPay below
  · have here : 691+729*z=1420+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_1420 (z/3) included inv positive live canPay below
  · have here : 691+729*z=2149+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_2149 (z/3) included inv positive live canPay below

theorem ray2187_708 (z : ℕ) : CoveredAt (708+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(708+2187*z)=407890+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=127) (j:=108) (by decide +kernel)
  have start : 407890+1259712*z=1667602+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1667602,1259712⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace2187_708) (.atreplace2187_708) (.breplace2187_708) safe2187_708 check2187_708 (z-1) live canPay below

theorem ray2187_1437 (z : ℕ) : CoveredAt (1437+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(1437+2187*z)=827794+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=88) (j:=53) (by decide +kernel)
  have start : 827794+1259712*z=2087506+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2087506,1259712⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace2187_1437) (.atreplace2187_1437) (.breplace2187_1437) safe2187_1437 check2187_1437 (z-1) live canPay below

theorem ray2187_2166 (z : ℕ) : CoveredAt (2166+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(2166+2187*z)=1247698+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=70) (j:=100) (by decide +kernel)
  have start : 1247698+1259712*z=2507410+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2507410,1259712⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace2187_2166) (.atreplace2187_2166) (.breplace2187_2166) safe2187_2166 check2187_2166 (z-1) live canPay below

theorem ray729_708 (z : ℕ) : CoveredAt (708+729*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 708+729*z=708+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_708 (z/3) included inv positive live canPay below
  · have here : 708+729*z=1437+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_1437 (z/3) included inv positive live canPay below
  · have here : 708+729*z=2166+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_2166 (z/3) included inv positive live canPay below

theorem ray729_713 (z : ℕ) : CoveredAt (713+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(713+729*z)=410770+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=35) (j:=127) (by decide +kernel)
  have start : 410770+419904*z=830674+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨830674,419904⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace729_713) (.atreplace729_713) (.breplace729_713) safe729_713 check729_713 (z-1) live canPay below

theorem ray2187_717 (z : ℕ) : CoveredAt (717+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(717+2187*z)=413074+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=51) (j:=127) (by decide +kernel)
  have start : 413074+1259712*z=1672786+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1672786,1259712⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace2187_717) (.atreplace2187_717) (.breplace2187_717) safe2187_717 check2187_717 (z-1) live canPay below

theorem ray2187_1446 (z : ℕ) : CoveredAt (1446+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(1446+2187*z)=832978+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=78) (j:=151) (by decide +kernel)
  have start : 832978+1259712*z=2092690+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2092690,1259712⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace2187_1446) (.atreplace2187_1446) (.breplace2187_1446) safe2187_1446 check2187_1446 (z-1) live canPay below

theorem ray2187_2175 (z : ℕ) : CoveredAt (2175+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(2175+2187*z)=1252882+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=66) (j:=112) (by decide +kernel)
  have start : 1252882+1259712*z=2512594+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2512594,1259712⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace2187_2175) (.atreplace2187_2175) (.breplace2187_2175) safe2187_2175 check2187_2175 (z-1) live canPay below

theorem ray729_717 (z : ℕ) : CoveredAt (717+729*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 717+729*z=717+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_717 (z/3) included inv positive live canPay below
  · have here : 717+729*z=1446+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_1446 (z/3) included inv positive live canPay below
  · have here : 717+729*z=2175+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_2175 (z/3) included inv positive live canPay below

theorem ray729_719 (z : ℕ) : CoveredAt (719+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(719+729*z)=414226+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=57) (j:=57) (by decide +kernel)
  have start : 414226+419904*z=834130+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨834130,419904⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace729_719) (.atreplace729_719) (.breplace729_719) safe729_719 check729_719 (z-1) live canPay below

theorem ray729_721 (z : ℕ) : CoveredAt (721+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(721+729*z)=415378+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=54) (j:=92) (by decide +kernel)
  have start : 415378+419904*z=835282+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨835282,419904⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace729_721) (.atreplace729_721) (.breplace729_721) safe729_721 check729_721 (z-1) live canPay below

theorem ray729_727 (z : ℕ) : CoveredAt (727+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(727+729*z)=418834+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=89) (j:=154) (by decide +kernel)
  have start : 418834+419904*z=838738+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨838738,419904⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace729_727) (.atreplace729_727) (.breplace729_727) safe729_727 check729_727 (z-1) live canPay below

theorem ray729_277 (z : ℕ) : CoveredAt (277+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(277+729*z)=159634+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=67) (j:=105) (by decide +kernel)
  have start : 159634+419904*z=579538+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨579538,419904⟩) (clock:=6) (level:=7) (period:=1)
    (rs:=replace729_277) (.atreplace729_277) (.breplace729_277) safe729_277 check729_277 (z-1) live canPay below

theorem ray729_542 (z : ℕ) : CoveredAt (542+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(542+729*z)=312274+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=82) (j:=85) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=146) (j:=73) (by decide +kernel)
  have start : 312274+419904*z=1152082+419904*(z-2) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1152082,419904⟩) (clock:=6) (level:=7) (period:=1)
    (rs:=replace729_542) (.atreplace729_542) (.breplace729_542) safe729_542 check729_542 (z-2) live canPay below

theorem ray2187_583 (z : ℕ) : CoveredAt (583+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(583+2187*z)=335890+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=57) (j:=225) (by decide +kernel)
  have start : 335890+1259712*z=1595602+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1595602,1259712⟩) (clock:=6) (level:=7) (period:=1)
    (rs:=replace2187_583) (.atreplace2187_583) (.breplace2187_583) safe2187_583 check2187_583 (z-1) live canPay below

theorem ray2187_1312 (z : ℕ) : CoveredAt (1312+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(1312+2187*z)=755794+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=99) (j:=99) (by decide +kernel)
  have start : 755794+1259712*z=2015506+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2015506,1259712⟩) (clock:=6) (level:=7) (period:=1)
    (rs:=replace2187_1312) (.atreplace2187_1312) (.breplace2187_1312) safe2187_1312 check2187_1312 (z-1) live canPay below

theorem ray2187_2041 (z : ℕ) : CoveredAt (2041+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(2041+2187*z)=1175698+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=37) (j:=140) (by decide +kernel)
  have start : 1175698+1259712*z=2435410+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2435410,1259712⟩) (clock:=6) (level:=7) (period:=1)
    (rs:=replace2187_2041) (.atreplace2187_2041) (.breplace2187_2041) safe2187_2041 check2187_2041 (z-1) live canPay below

theorem ray729_583 (z : ℕ) : CoveredAt (583+729*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 583+729*z=583+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_583 (z/3) included inv positive live canPay below
  · have here : 583+729*z=1312+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_1312 (z/3) included inv positive live canPay below
  · have here : 583+729*z=2041+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_2041 (z/3) included inv positive live canPay below

end CollatzConjecture.Row314CarryOne
