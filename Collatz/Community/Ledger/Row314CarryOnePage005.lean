import Collatz.Community.Ledger.Row314CarryOneCore
import Collatz.Community.Ledger.Row314IndependentOwnOneData005

namespace CollatzConjecture.Row314CarryOne
open Row314IndependentOwnOne
open Row314JointOwnOne
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314OwnOneFullGradeTable (grade)
open private meet from Collatz.Community.Ledger.Row314CompSixCore
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000
theorem ray2187_579 (z : ℕ) : CoveredAt (579+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(579+2187*z)=333586+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=20) (j:=20) (by decide +kernel)
  have start : 333586+1259712*z=1593298+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1593298,1259712⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace2187_579) (.atreplace2187_579) (.breplace2187_579) safe2187_579 check2187_579 (z-1) live canPay below

theorem ray2187_1308 (z : ℕ) : CoveredAt (1308+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(1308+2187*z)=753490+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=58) (j:=58) (by decide +kernel)
  have start : 753490+1259712*z=2013202+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2013202,1259712⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace2187_1308) (.atreplace2187_1308) (.breplace2187_1308) safe2187_1308 check2187_1308 (z-1) live canPay below

theorem ray2187_2037 (z : ℕ) : CoveredAt (2037+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(2037+2187*z)=1173394+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=93) (j:=131) (by decide +kernel)
  have start : 1173394+1259712*z=2433106+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2433106,1259712⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace2187_2037) (.atreplace2187_2037) (.breplace2187_2037) safe2187_2037 check2187_2037 (z-1) live canPay below

theorem ray729_579 (z : ℕ) : CoveredAt (579+729*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 579+729*z=579+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_579 (z/3) included inv positive live canPay below
  · have here : 579+729*z=1308+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_1308 (z/3) included inv positive live canPay below
  · have here : 579+729*z=2037+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_2037 (z/3) included inv positive live canPay below

theorem ray729_417 (z : ℕ) : CoveredAt (417+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(417+729*z)=240274+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=21) (j:=21) (by decide +kernel)
  have start : 240274+419904*z=660178+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨660178,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_417) (.atreplace729_417) (.breplace729_417) safe729_417 check729_417 (z-1) live canPay below

theorem ray729_660 (z : ℕ) : CoveredAt (660+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(660+729*z)=380242+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=28) (j:=28) (by decide +kernel)
  have start : 380242+419904*z=800146+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨800146,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_660) (.atreplace729_660) (.breplace729_660) safe729_660 check729_660 (z-1) live canPay below

theorem ray729_228 (z : ℕ) : CoveredAt (228+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(228+729*z)=131410+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=50) (j:=69) (by decide +kernel)
  have start : 131410+419904*z=551314+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨551314,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_228) (.atreplace729_228) (.breplace729_228) safe729_228 check729_228 (z-1) live canPay below

theorem ray729_471 (z : ℕ) : CoveredAt (471+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(471+729*z)=271378+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=55) (j:=109) (by decide +kernel)
  have start : 271378+419904*z=691282+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨691282,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_471) (.atreplace729_471) (.breplace729_471) safe729_471 check729_471 (z-1) live canPay below

theorem ray729_714 (z : ℕ) : CoveredAt (714+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(714+729*z)=411346+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=89) (j:=54) (by decide +kernel)
  have start : 411346+419904*z=831250+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨831250,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_714) (.atreplace729_714) (.breplace729_714) safe729_714 check729_714 (z-1) live canPay below

theorem ray729_264 (z : ℕ) : CoveredAt (264+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(264+729*z)=152146+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=102) (j:=48) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=31) (j:=31) (by decide +kernel)
  have start : 152146+419904*z=991954+419904*(z-2) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨991954,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_264) (.atreplace729_264) (.breplace729_264) safe729_264 check729_264 (z-2) live canPay below

theorem ray729_507 (z : ℕ) : CoveredAt (507+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(507+729*z)=292114+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=24) (j:=24) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=143) (j:=89) (by decide +kernel)
  have start : 292114+419904*z=1131922+419904*(z-2) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1131922,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_507) (.atreplace729_507) (.breplace729_507) safe729_507 check729_507 (z-2) live canPay below

theorem ray729_345 (z : ℕ) : CoveredAt (345+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(345+729*z)=198802+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=17) (j:=17) (by decide +kernel)
  have start : 198802+419904*z=618706+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨618706,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_345) (.atreplace729_345) (.breplace729_345) safe729_345 check729_345 (z-1) live canPay below

theorem ray729_588 (z : ℕ) : CoveredAt (588+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(588+729*z)=338770+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=51) (j:=51) (by decide +kernel)
  have start : 338770+419904*z=758674+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨758674,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_588) (.atreplace729_588) (.breplace729_588) safe729_588 check729_588 (z-1) live canPay below

theorem ray729_183 (z : ℕ) : CoveredAt (183+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(183+729*z)=105490+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=56) (j:=56) (by decide +kernel)
  have start : 105490+419904*z=525394+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨525394,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_183) (.atreplace729_183) (.breplace729_183) safe729_183 check729_183 (z-1) live canPay below

theorem ray729_669 (z : ℕ) : CoveredAt (669+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(669+729*z)=385426+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=35) (j:=92) (by decide +kernel)
  have start : 385426+419904*z=805330+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨805330,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_669) (.atreplace729_669) (.breplace729_669) safe729_669 check729_669 (z-1) live canPay below

theorem ray729_48 (z : ℕ) : CoveredAt (48+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(48+729*z)=27730+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=35) (j:=119) (by decide +kernel)
  have start : 27730+419904*z=447634+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨447634,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_48) (.atreplace729_48) (.breplace729_48) safe729_48 check729_48 (z-1) live canPay below

theorem ray729_534 (z : ℕ) : CoveredAt (534+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(534+729*z)=307666+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=109) (j:=104) (by decide +kernel)
  have start : 307666+419904*z=727570+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨727570,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_534) (.atreplace729_534) (.breplace729_534) safe729_534 check729_534 (z-1) live canPay below

theorem ray729_561 (z : ℕ) : CoveredAt (561+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(561+729*z)=323218+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=133) (j:=179) (by decide +kernel)
  have start : 323218+419904*z=743122+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨743122,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_561) (.atreplace729_561) (.breplace729_561) safe729_561 check729_561 (z-1) live canPay below

theorem ray729_399 (z : ℕ) : CoveredAt (399+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(399+729*z)=229906+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=58) (j:=180) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=134) (j:=77) (by decide +kernel)
  have start : 229906+419904*z=1069714+419904*(z-2) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1069714,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_399) (.atreplace729_399) (.breplace729_399) safe729_399 check729_399 (z-2) live canPay below

theorem ray729_642 (z : ℕ) : CoveredAt (642+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(642+729*z)=369874+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=51) (j:=70) (by decide +kernel)
  have start : 369874+419904*z=789778+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨789778,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_642) (.atreplace729_642) (.breplace729_642) safe729_642 check729_642 (z-1) live canPay below

theorem ray2187_723 (z : ℕ) : CoveredAt (723+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(723+2187*z)=416530+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=43) (j:=73) (by decide +kernel)
  have start : 416530+1259712*z=1676242+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1676242,1259712⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace2187_723) (.atreplace2187_723) (.breplace2187_723) safe2187_723 check2187_723 (z-1) live canPay below

theorem ray2187_1452 (z : ℕ) : CoveredAt (1452+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(1452+2187*z)=836434+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=71) (j:=144) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=36) (j:=36) (by decide +kernel)
  have start : 836434+1259712*z=3355858+1259712*(z-2) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨3355858,1259712⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace2187_1452) (.atreplace2187_1452) (.breplace2187_1452) safe2187_1452 check2187_1452 (z-2) live canPay below

theorem ray2187_2181 (z : ℕ) : CoveredAt (2181+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(2181+2187*z)=1256338+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=108) (j:=70) (by decide +kernel)
  have start : 1256338+1259712*z=2516050+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2516050,1259712⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace2187_2181) (.atreplace2187_2181) (.breplace2187_2181) safe2187_2181 check2187_2181 (z-1) live canPay below

theorem ray729_723 (z : ℕ) : CoveredAt (723+729*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 723+729*z=723+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_723 (z/3) included inv positive live canPay below
  · have here : 723+729*z=1452+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_1452 (z/3) included inv positive live canPay below
  · have here : 723+729*z=2181+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_2181 (z/3) included inv positive live canPay below

theorem ray729_6 (z : ℕ) : CoveredAt (6+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(6+729*z)=3538+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=33) (j:=63) (by decide +kernel)
  have start : 3538+419904*z=423442+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨423442,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_6) (.atreplace729_6) (.breplace729_6) safe729_6 check729_6 (z-1) live canPay below

theorem ray729_87 (z : ℕ) : CoveredAt (87+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(87+729*z)=50194+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=31) (j:=115) (by decide +kernel)
  have start : 50194+419904*z=470098+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨470098,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_87) (.atreplace729_87) (.breplace729_87) safe729_87 check729_87 (z-1) live canPay below

theorem ray729_330 (z : ℕ) : CoveredAt (330+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(330+729*z)=190162+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=205) (j:=51) (by decide +kernel)
  have start : 190162+419904*z=610066+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨610066,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_330) (.atreplace729_330) (.breplace729_330) safe729_330 check729_330 (z-1) live canPay below

theorem ray6561_573 (z : ℕ) : CoveredAt (573+6561*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(573+6561*z)=330130+3779136*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=34) (j:=118) (by decide +kernel)
  have start : 330130+3779136*z=4109266+3779136*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨4109266,3779136⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace6561_573) (.atreplace6561_573) (.breplace6561_573) safe6561_573 check6561_573 (z-1) live canPay below

theorem ray6561_2760 (z : ℕ) : CoveredAt (2760+6561*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(2760+6561*z)=1589842+3779136*z := by omega
  rw [begin] at live canPay below ⊢
  have start : 1589842+3779136*z=1589842+3779136*(z-0) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1589842,3779136⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace6561_2760) (.atreplace6561_2760) (.breplace6561_2760) safe6561_2760 check6561_2760 (z-0) live canPay below

theorem ray19683_4947 (z : ℕ) : CoveredAt (4947+19683*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(4947+19683*z)=2849554+11337408*z := by omega
  rw [begin] at live canPay below ⊢
  have start : 2849554+11337408*z=2849554+11337408*(z-0) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2849554,11337408⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace19683_4947) (.atreplace19683_4947) (.breplace19683_4947) safe19683_4947 check19683_4947 (z-0) live canPay below

theorem ray19683_11508 (z : ℕ) : CoveredAt (11508+19683*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(11508+19683*z)=6628690+11337408*z := by omega
  rw [begin] at live canPay below ⊢
  have start : 6628690+11337408*z=6628690+11337408*(z-0) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨6628690,11337408⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace19683_11508) (.atreplace19683_11508) (.breplace19683_11508) safe19683_11508 check19683_11508 (z-0) live canPay below

theorem ray19683_18069 (z : ℕ) : CoveredAt (18069+19683*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(18069+19683*z)=10407826+11337408*z := by omega
  rw [begin] at live canPay below ⊢
  have start : 10407826+11337408*z=10407826+11337408*(z-0) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨10407826,11337408⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace19683_18069) (.atreplace19683_18069) (.breplace19683_18069) safe19683_18069 check19683_18069 (z-0) live canPay below

theorem ray6561_4947 (z : ℕ) : CoveredAt (4947+6561*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 4947+6561*z=4947+19683*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray19683_4947 (z/3) included inv positive live canPay below
  · have here : 4947+6561*z=11508+19683*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray19683_11508 (z/3) included inv positive live canPay below
  · have here : 4947+6561*z=18069+19683*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray19683_18069 (z/3) included inv positive live canPay below

theorem ray2187_573 (z : ℕ) : CoveredAt (573+2187*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 573+2187*z=573+6561*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray6561_573 (z/3) included inv positive live canPay below
  · have here : 573+2187*z=2760+6561*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray6561_2760 (z/3) included inv positive live canPay below
  · have here : 573+2187*z=4947+6561*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray6561_4947 (z/3) included inv positive live canPay below

theorem ray2187_1302 (z : ℕ) : CoveredAt (1302+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(1302+2187*z)=750034+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  have start : 750034+1259712*z=750034+1259712*(z-0) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨750034,1259712⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace2187_1302) (.atreplace2187_1302) (.breplace2187_1302) safe2187_1302 check2187_1302 (z-0) live canPay below

theorem ray6561_2031 (z : ℕ) : CoveredAt (2031+6561*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(2031+6561*z)=1169938+3779136*z := by omega
  rw [begin] at live canPay below ⊢
  have start : 1169938+3779136*z=1169938+3779136*(z-0) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1169938,3779136⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace6561_2031) (.atreplace6561_2031) (.breplace6561_2031) safe6561_2031 check6561_2031 (z-0) live canPay below

theorem ray6561_4218 (z : ℕ) : CoveredAt (4218+6561*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(4218+6561*z)=2429650+3779136*z := by omega
  rw [begin] at live canPay below ⊢
  have start : 2429650+3779136*z=2429650+3779136*(z-0) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2429650,3779136⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace6561_4218) (.atreplace6561_4218) (.breplace6561_4218) safe6561_4218 check6561_4218 (z-0) live canPay below

theorem ray6561_6405 (z : ℕ) : CoveredAt (6405+6561*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(6405+6561*z)=3689362+3779136*z := by omega
  rw [begin] at live canPay below ⊢
  have start : 3689362+3779136*z=3689362+3779136*(z-0) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨3689362,3779136⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace6561_6405) (.atreplace6561_6405) (.breplace6561_6405) safe6561_6405 check6561_6405 (z-0) live canPay below

theorem ray2187_2031 (z : ℕ) : CoveredAt (2031+2187*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 2031+2187*z=2031+6561*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray6561_2031 (z/3) included inv positive live canPay below
  · have here : 2031+2187*z=4218+6561*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray6561_4218 (z/3) included inv positive live canPay below
  · have here : 2031+2187*z=6405+6561*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray6561_6405 (z/3) included inv positive live canPay below

theorem ray729_573 (z : ℕ) : CoveredAt (573+729*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 573+729*z=573+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_573 (z/3) included inv positive live canPay below
  · have here : 573+729*z=1302+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_1302 (z/3) included inv positive live canPay below
  · have here : 573+729*z=2031+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_2031 (z/3) included inv positive live canPay below

theorem ray729_519 (z : ℕ) : CoveredAt (519+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(519+729*z)=299026+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=53) (j:=72) (by decide +kernel)
  have start : 299026+419904*z=718930+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨718930,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_519) (.atreplace729_519) (.breplace729_519) safe729_519 check729_519 (z-1) live canPay below

theorem ray729_438 (z : ℕ) : CoveredAt (438+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(438+729*z)=252370+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=33) (j:=79) (by decide +kernel)
  have start : 252370+419904*z=672274+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨672274,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_438) (.atreplace729_438) (.breplace729_438) safe729_438 check729_438 (z-1) live canPay below

end CollatzConjecture.Row314CarryOne
