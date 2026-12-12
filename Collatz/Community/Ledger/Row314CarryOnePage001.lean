import Collatz.Community.Ledger.Row314CarryOneCore
import Collatz.Community.Ledger.Row314IndependentOwnOneData001

namespace CollatzConjecture.Row314CarryOne
open Row314IndependentOwnOne
open Row314JointOwnOne
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314OwnOneFullGradeTable (grade)
open private meet from Collatz.Community.Ledger.Row314CompSixCore
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000
theorem ray243_15 (z : ℕ) : CoveredAt (15+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(15+243*z)=8722+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=40) (j:=32) (by decide +kernel)
  have start : 8722+139968*z=148690+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨148690,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_15) (.atreplace243_15) (.breplace243_15) safe243_15 check243_15 (z-1) live canPay below

theorem ray243_204 (z : ℕ) : CoveredAt (204+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(204+243*z)=117586+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=122) (j:=65) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=123) (j:=34) (by decide +kernel)
  by_cases first2 : z=2
  · subst z
    exact meet inv (i:=39) (j:=39) (by decide +kernel)
  by_cases first3 : z=3
  · subst z
    exact meet inv (i:=121) (j:=148) (by decide +kernel)
  have start : 117586+139968*z=677458+139968*(z-4) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨677458,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_204) (.atreplace243_204) (.breplace243_204) safe243_204 check243_204 (z-4) live canPay below

theorem ray243_78 (z : ℕ) : CoveredAt (78+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(78+243*z)=45010+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=27) (j:=27) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=59) (j:=32) (by decide +kernel)
  have start : 45010+139968*z=324946+139968*(z-2) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨324946,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_78) (.atreplace243_78) (.breplace243_78) safe243_78 check243_78 (z-2) live canPay below

theorem ray2187_82 (z : ℕ) : CoveredAt (82+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(82+2187*z)=47314+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=51) (j:=81) (by decide +kernel)
  have start : 47314+1259712*z=1307026+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1307026,1259712⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace2187_82) (.atreplace2187_82) (.breplace2187_82) safe2187_82 check2187_82 (z-1) live canPay below

theorem ray2187_811 (z : ℕ) : CoveredAt (811+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(811+2187*z)=467218+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  have start : 467218+1259712*z=467218+1259712*(z-0) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨467218,1259712⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace2187_811) (.atreplace2187_811) (.breplace2187_811) safe2187_811 check2187_811 (z-0) live canPay below

theorem ray2187_1540 (z : ℕ) : CoveredAt (1540+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(1540+2187*z)=887122+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  have start : 887122+1259712*z=887122+1259712*(z-0) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨887122,1259712⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace2187_1540) (.atreplace2187_1540) (.breplace2187_1540) safe2187_1540 check2187_1540 (z-0) live canPay below

theorem ray729_82 (z : ℕ) : CoveredAt (82+729*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 82+729*z=82+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_82 (z/3) included inv positive live canPay below
  · have here : 82+729*z=811+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_811 (z/3) included inv positive live canPay below
  · have here : 82+729*z=1540+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_1540 (z/3) included inv positive live canPay below

theorem ray2187_325 (z : ℕ) : CoveredAt (325+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(325+2187*z)=187282+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  have start : 187282+1259712*z=187282+1259712*(z-0) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨187282,1259712⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace2187_325) (.atreplace2187_325) (.breplace2187_325) safe2187_325 check2187_325 (z-0) live canPay below

theorem ray2187_1054 (z : ℕ) : CoveredAt (1054+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(1054+2187*z)=607186+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  have start : 607186+1259712*z=607186+1259712*(z-0) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨607186,1259712⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace2187_1054) (.atreplace2187_1054) (.breplace2187_1054) safe2187_1054 check2187_1054 (z-0) live canPay below

theorem ray2187_1783 (z : ℕ) : CoveredAt (1783+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(1783+2187*z)=1027090+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  have start : 1027090+1259712*z=1027090+1259712*(z-0) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1027090,1259712⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace2187_1783) (.atreplace2187_1783) (.breplace2187_1783) safe2187_1783 check2187_1783 (z-0) live canPay below

theorem ray729_325 (z : ℕ) : CoveredAt (325+729*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 325+729*z=325+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_325 (z/3) included inv positive live canPay below
  · have here : 325+729*z=1054+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_1054 (z/3) included inv positive live canPay below
  · have here : 325+729*z=1783+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_1783 (z/3) included inv positive live canPay below

theorem ray2187_568 (z : ℕ) : CoveredAt (568+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(568+2187*z)=327250+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  have start : 327250+1259712*z=327250+1259712*(z-0) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨327250,1259712⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace2187_568) (.atreplace2187_568) (.breplace2187_568) safe2187_568 check2187_568 (z-0) live canPay below

theorem ray2187_1297 (z : ℕ) : CoveredAt (1297+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(1297+2187*z)=747154+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  have start : 747154+1259712*z=747154+1259712*(z-0) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨747154,1259712⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace2187_1297) (.atreplace2187_1297) (.breplace2187_1297) safe2187_1297 check2187_1297 (z-0) live canPay below

theorem ray2187_2026 (z : ℕ) : CoveredAt (2026+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(2026+2187*z)=1167058+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  have start : 1167058+1259712*z=1167058+1259712*(z-0) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1167058,1259712⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace2187_2026) (.atreplace2187_2026) (.breplace2187_2026) safe2187_2026 check2187_2026 (z-0) live canPay below

theorem ray729_568 (z : ℕ) : CoveredAt (568+729*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 568+729*z=568+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_568 (z/3) included inv positive live canPay below
  · have here : 568+729*z=1297+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_1297 (z/3) included inv positive live canPay below
  · have here : 568+729*z=2026+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_2026 (z/3) included inv positive live canPay below

theorem ray243_82 (z : ℕ) : CoveredAt (82+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 82+243*z=82+729*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray729_82 (z/3) included inv positive live canPay below
  · have here : 82+243*z=325+729*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray729_325 (z/3) included inv positive live canPay below
  · have here : 82+243*z=568+729*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray729_568 (z/3) included inv positive live canPay below

theorem ray243_217 (z : ℕ) : CoveredAt (217+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(217+243*z)=125074+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=84) (j:=54) (by decide +kernel)
  have start : 125074+139968*z=265042+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨265042,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_217) (.atreplace243_217) (.breplace243_217) safe243_217 check243_217 (z-1) live canPay below

theorem ray729_91 (z : ℕ) : CoveredAt (91+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(91+729*z)=52498+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=63) (j:=44) (by decide +kernel)
  have start : 52498+419904*z=472402+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨472402,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_91) (.atreplace729_91) (.breplace729_91) safe729_91 check729_91 (z-1) live canPay below

theorem ray729_334 (z : ℕ) : CoveredAt (334+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(334+729*z)=192466+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=20) (j:=20) (by decide +kernel)
  have start : 192466+419904*z=612370+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨612370,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_334) (.atreplace729_334) (.breplace729_334) safe729_334 check729_334 (z-1) live canPay below

theorem ray729_577 (z : ℕ) : CoveredAt (577+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(577+729*z)=332434+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=28) (j:=28) (by decide +kernel)
  have start : 332434+419904*z=752338+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨752338,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_577) (.atreplace729_577) (.breplace729_577) safe729_577 check729_577 (z-1) live canPay below

theorem ray243_91 (z : ℕ) : CoveredAt (91+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 91+243*z=91+729*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray729_91 (z/3) included inv positive live canPay below
  · have here : 91+243*z=334+729*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray729_334 (z/3) included inv positive live canPay below
  · have here : 91+243*z=577+729*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray729_577 (z/3) included inv positive live canPay below

theorem ray243_145 (z : ℕ) : CoveredAt (145+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(145+243*z)=83602+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=66) (j:=93) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=72) (j:=91) (by decide +kernel)
  have start : 83602+139968*z=363538+139968*(z-2) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨363538,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_145) (.atreplace243_145) (.breplace243_145) safe243_145 check243_145 (z-2) live canPay below

theorem ray243_100 (z : ℕ) : CoveredAt (100+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(100+243*z)=57682+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=100) (j:=116) (by decide +kernel)
  have start : 57682+139968*z=197650+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨197650,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_100) (.atreplace243_100) (.breplace243_100) safe243_100 check243_100 (z-1) live canPay below

theorem ray243_127 (z : ℕ) : CoveredAt (127+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(127+243*z)=73234+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=96) (j:=77) (by decide +kernel)
  have start : 73234+139968*z=213202+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨213202,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_127) (.atreplace243_127) (.breplace243_127) safe243_127 check243_127 (z-1) live canPay below

theorem ray243_73 (z : ℕ) : CoveredAt (73+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(73+243*z)=42130+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=68) (j:=52) (by decide +kernel)
  have start : 42130+139968*z=182098+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨182098,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_73) (.atreplace243_73) (.breplace243_73) safe243_73 check243_73 (z-1) live canPay below

theorem ray243_4 (z : ℕ) : CoveredAt (4+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(4+243*z)=2386+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=64) (j:=32) (by decide +kernel)
  have start : 2386+139968*z=142354+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨142354,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_4) (.atreplace243_4) (.breplace243_4) safe243_4 check243_4 (z-1) live canPay below

theorem ray729_85 (z : ℕ) : CoveredAt (85+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(85+729*z)=49042+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=97) (j:=59) (by decide +kernel)
  have start : 49042+419904*z=468946+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨468946,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_85) (.atreplace729_85) (.breplace729_85) safe729_85 check729_85 (z-1) live canPay below

theorem ray729_328 (z : ℕ) : CoveredAt (328+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(328+729*z)=189010+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=80) (j:=156) (by decide +kernel)
  have start : 189010+419904*z=608914+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨608914,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_328) (.atreplace729_328) (.breplace729_328) safe729_328 check729_328 (z-1) live canPay below

theorem ray729_571 (z : ℕ) : CoveredAt (571+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(571+729*z)=328978+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=87) (j:=76) (by decide +kernel)
  have start : 328978+419904*z=748882+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨748882,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_571) (.atreplace729_571) (.breplace729_571) safe729_571 check729_571 (z-1) live canPay below

theorem ray243_85 (z : ℕ) : CoveredAt (85+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 85+243*z=85+729*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray729_85 (z/3) included inv positive live canPay below
  · have here : 85+243*z=328+729*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray729_328 (z/3) included inv positive live canPay below
  · have here : 85+243*z=571+729*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray729_571 (z/3) included inv positive live canPay below

theorem ray243_166 (z : ℕ) : CoveredAt (166+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(166+243*z)=95698+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=36) (j:=60) (by decide +kernel)
  have start : 95698+139968*z=235666+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨235666,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_166) (.atreplace243_166) (.breplace243_166) safe243_166 check243_166 (z-1) live canPay below

theorem ray243_31 (z : ℕ) : CoveredAt (31+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(31+243*z)=17938+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=30) (j:=103) (by decide +kernel)
  have start : 17938+139968*z=157906+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨157906,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_31) (.atreplace243_31) (.breplace243_31) safe243_31 check243_31 (z-1) live canPay below

theorem ray729_202 (z : ℕ) : CoveredAt (202+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(202+729*z)=116434+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=49) (j:=168) (by decide +kernel)
  have start : 116434+419904*z=536338+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨536338,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_202) (.atreplace729_202) (.breplace729_202) safe729_202 check729_202 (z-1) live canPay below

theorem ray729_445 (z : ℕ) : CoveredAt (445+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(445+729*z)=256402+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=63) (j:=120) (by decide +kernel)
  have start : 256402+419904*z=676306+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨676306,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_445) (.atreplace729_445) (.breplace729_445) safe729_445 check729_445 (z-1) live canPay below

theorem ray729_688 (z : ℕ) : CoveredAt (688+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(688+729*z)=396370+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=62) (j:=46) (by decide +kernel)
  have start : 396370+419904*z=816274+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨816274,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_688) (.atreplace729_688) (.breplace729_688) safe729_688 check729_688 (z-1) live canPay below

theorem ray243_202 (z : ℕ) : CoveredAt (202+243*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 202+243*z=202+729*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray729_202 (z/3) included inv positive live canPay below
  · have here : 202+243*z=445+729*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray729_445 (z/3) included inv positive live canPay below
  · have here : 202+243*z=688+729*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray729_688 (z/3) included inv positive live canPay below

theorem ray243_67 (z : ℕ) : CoveredAt (67+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(67+243*z)=38674+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=96) (j:=42) (by decide +kernel)
  have start : 38674+139968*z=178642+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨178642,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_67) (.atreplace243_67) (.breplace243_67) safe243_67 check243_67 (z-1) live canPay below

theorem ray243_148 (z : ℕ) : CoveredAt (148+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(148+243*z)=85330+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=63) (j:=66) (by decide +kernel)
  have start : 85330+139968*z=225298+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨225298,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_148) (.atreplace243_148) (.breplace243_148) safe243_148 check243_148 (z-1) live canPay below

theorem ray243_229 (z : ℕ) : CoveredAt (229+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(229+243*z)=131986+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=73) (j:=43) (by decide +kernel)
  have start : 131986+139968*z=271954+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨271954,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=tickets243_229) (.attickets243_229) (.btickets243_229) (unchanged (.book243_229)) (by decide +kernel) (z-1) live canPay below

theorem ray243_103 (z : ℕ) : CoveredAt (103+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(103+243*z)=59410+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=62) (j:=116) (by decide +kernel)
  have start : 59410+139968*z=199378+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨199378,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_103) (.atreplace243_103) (.breplace243_103) safe243_103 check243_103 (z-1) live canPay below

theorem ray243_130 (z : ℕ) : CoveredAt (130+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(130+243*z)=74962+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=54) (j:=100) (by decide +kernel)
  have start : 74962+139968*z=214930+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨214930,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_130) (.atreplace243_130) (.breplace243_130) safe243_130 check243_130 (z-1) live canPay below

theorem ray243_211 (z : ℕ) : CoveredAt (211+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(211+243*z)=121618+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=54) (j:=103) (by decide +kernel)
  have start : 121618+139968*z=261586+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨261586,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_211) (.atreplace243_211) (.breplace243_211) safe243_211 check243_211 (z-1) live canPay below

theorem ray243_157 (z : ℕ) : CoveredAt (157+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(157+243*z)=90514+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=71) (j:=128) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=85) (j:=123) (by decide +kernel)
  have start : 90514+139968*z=370450+139968*(z-2) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨370450,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_157) (.atreplace243_157) (.breplace243_157) safe243_157 check243_157 (z-2) live canPay below

theorem ray243_238 (z : ℕ) : CoveredAt (238+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(238+243*z)=137170+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=89) (j:=108) (by decide +kernel)
  have start : 137170+139968*z=277138+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨277138,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_238) (.atreplace243_238) (.breplace243_238) safe243_238 check243_238 (z-1) live canPay below

theorem ray243_196 (z : ℕ) : CoveredAt (196+243*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(196+243*z)=112978+139968*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=55) (j:=79) (by decide +kernel)
  have start : 112978+139968*z=252946+139968*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨252946,139968⟩) (clock:=6) (level:=1) (period:=3)
    (rs:=replace243_196) (.atreplace243_196) (.breplace243_196) safe243_196 check243_196 (z-1) live canPay below

end CollatzConjecture.Row314CarryOne
