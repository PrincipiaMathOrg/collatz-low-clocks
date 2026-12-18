import Collatz.Community.Ledger.Row314CarryOneCore
import Collatz.Community.Ledger.Row314IndependentOwnOneData017

namespace CollatzConjecture.Row314CarryOne
open Row314IndependentOwnOne
open Row314JointOwnOne
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314OwnOneFullGradeTable (grade)
open private meet from Collatz.Community.Ledger.Row314CompSixCore
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000
theorem ray2187_76 (z : ℕ) : CoveredAt (76+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(76+2187*z)=43858+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=65) (j:=46) (by decide +kernel)
  have start : 43858+1259712*z=1303570+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1303570,1259712⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace2187_76) (.atreplace2187_76) (.breplace2187_76) safe2187_76 check2187_76 (z-1) live canPay below

theorem ray2187_805 (z : ℕ) : CoveredAt (805+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(805+2187*z)=463762+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=70) (j:=89) (by decide +kernel)
  have start : 463762+1259712*z=1723474+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1723474,1259712⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace2187_805) (.atreplace2187_805) (.breplace2187_805) safe2187_805 check2187_805 (z-1) live canPay below

theorem ray2187_1534 (z : ℕ) : CoveredAt (1534+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(1534+2187*z)=883666+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=102) (j:=75) (by decide +kernel)
  have start : 883666+1259712*z=2143378+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2143378,1259712⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace2187_1534) (.atreplace2187_1534) (.breplace2187_1534) safe2187_1534 check2187_1534 (z-1) live canPay below

theorem ray729_76 (z : ℕ) : CoveredAt (76+729*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 76+729*z=76+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_76 (z/3) included inv positive live canPay below
  · have here : 76+729*z=805+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_805 (z/3) included inv positive live canPay below
  · have here : 76+729*z=1534+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_1534 (z/3) included inv positive live canPay below

theorem ray729_92 (z : ℕ) : CoveredAt (92+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(92+729*z)=53074+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=90) (j:=44) (by decide +kernel)
  have start : 53074+419904*z=472978+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨472978,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_92) (.atreplace729_92) (.breplace729_92) safe729_92 check729_92 (z-1) live canPay below

theorem ray729_94 (z : ℕ) : CoveredAt (94+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(94+729*z)=54226+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=39) (j:=39) (by decide +kernel)
  have start : 54226+419904*z=474130+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨474130,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_94) (.atreplace729_94) (.breplace729_94) safe729_94 check729_94 (z-1) live canPay below

theorem ray729_96 (z : ℕ) : CoveredAt (96+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(96+729*z)=55378+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=42) (j:=134) (by decide +kernel)
  have start : 55378+419904*z=475282+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨475282,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_96) (.atreplace729_96) (.breplace729_96) safe729_96 check729_96 (z-1) live canPay below

theorem ray729_102 (z : ℕ) : CoveredAt (102+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(102+729*z)=58834+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=32) (j:=32) (by decide +kernel)
  have start : 58834+419904*z=478738+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨478738,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_102) (.atreplace729_102) (.breplace729_102) safe729_102 check729_102 (z-1) live canPay below

theorem ray729_111 (z : ℕ) : CoveredAt (111+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(111+729*z)=64018+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=49) (j:=57) (by decide +kernel)
  have start : 64018+419904*z=483922+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨483922,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_111) (.atreplace729_111) (.breplace729_111) safe729_111 check729_111 (z-1) live canPay below

theorem ray729_133 (z : ℕ) : CoveredAt (133+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(133+729*z)=76690+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=21) (j:=113) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=106) (j:=68) (by decide +kernel)
  have start : 76690+419904*z=916498+419904*(z-2) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨916498,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_133) (.atreplace729_133) (.breplace729_133) safe729_133 check729_133 (z-2) live canPay below

theorem ray729_154 (z : ℕ) : CoveredAt (154+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(154+729*z)=88786+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=128) (j:=231) (by decide +kernel)
  have start : 88786+419904*z=508690+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨508690,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_154) (.atreplace729_154) (.breplace729_154) safe729_154 check729_154 (z-1) live canPay below

theorem ray729_171 (z : ℕ) : CoveredAt (171+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(171+729*z)=98578+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=58) (j:=50) (by decide +kernel)
  have start : 98578+419904*z=518482+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨518482,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_171) (.atreplace729_171) (.breplace729_171) safe729_171 check729_171 (z-1) live canPay below

theorem ray729_198 (z : ℕ) : CoveredAt (198+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(198+729*z)=114130+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=122) (j:=65) (by decide +kernel)
  have start : 114130+419904*z=534034+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨534034,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_198) (.atreplace729_198) (.breplace729_198) safe729_198 check729_198 (z-1) live canPay below

theorem ray2187_216 (z : ℕ) : CoveredAt (216+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(216+2187*z)=124498+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=36) (j:=71) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=52) (j:=52) (by decide +kernel)
  have start : 124498+1259712*z=2643922+1259712*(z-2) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2643922,1259712⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace2187_216) (.atreplace2187_216) (.breplace2187_216) safe2187_216 check2187_216 (z-2) live canPay below

theorem ray2187_945 (z : ℕ) : CoveredAt (945+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(945+2187*z)=544402+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=55) (j:=55) (by decide +kernel)
  have start : 544402+1259712*z=1804114+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1804114,1259712⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace2187_945) (.atreplace2187_945) (.breplace2187_945) safe2187_945 check2187_945 (z-1) live canPay below

theorem ray2187_1674 (z : ℕ) : CoveredAt (1674+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(1674+2187*z)=964306+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=47) (j:=136) (by decide +kernel)
  have start : 964306+1259712*z=2224018+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2224018,1259712⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace2187_1674) (.atreplace2187_1674) (.breplace2187_1674) safe2187_1674 check2187_1674 (z-1) live canPay below

theorem ray729_216 (z : ℕ) : CoveredAt (216+729*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 216+729*z=216+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_216 (z/3) included inv positive live canPay below
  · have here : 216+729*z=945+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_945 (z/3) included inv positive live canPay below
  · have here : 216+729*z=1674+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_1674 (z/3) included inv positive live canPay below

theorem ray729_221 (z : ℕ) : CoveredAt (221+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(221+729*z)=127378+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=62) (j:=138) (by decide +kernel)
  have start : 127378+419904*z=547282+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨547282,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_221) (.atreplace729_221) (.breplace729_221) safe729_221 check729_221 (z-1) live canPay below

theorem ray729_237 (z : ℕ) : CoveredAt (237+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(237+729*z)=136594+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=68) (j:=41) (by decide +kernel)
  have start : 136594+419904*z=556498+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨556498,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_237) (.atreplace729_237) (.breplace729_237) safe729_237 check729_237 (z-1) live canPay below

theorem ray729_249 (z : ℕ) : CoveredAt (249+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(249+729*z)=143506+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=70) (j:=89) (by decide +kernel)
  have start : 143506+419904*z=563410+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨563410,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_249) (.atreplace729_249) (.breplace729_249) safe729_249 check729_249 (z-1) live canPay below

theorem ray729_255 (z : ℕ) : CoveredAt (255+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(255+729*z)=146962+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=78) (j:=97) (by decide +kernel)
  have start : 146962+419904*z=566866+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨566866,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_255) (.atreplace729_255) (.breplace729_255) safe729_255 check729_255 (z-1) live canPay below

theorem ray729_262 (z : ℕ) : CoveredAt (262+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(262+729*z)=150994+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=52) (j:=52) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=62) (j:=146) (by decide +kernel)
  have start : 150994+419904*z=990802+419904*(z-2) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨990802,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_262) (.atreplace729_262) (.breplace729_262) safe729_262 check729_262 (z-2) live canPay below

theorem ray729_269 (z : ℕ) : CoveredAt (269+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(269+729*z)=155026+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=97) (j:=67) (by decide +kernel)
  have start : 155026+419904*z=574930+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨574930,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_269) (.atreplace729_269) (.breplace729_269) safe729_269 check729_269 (z-1) live canPay below

theorem ray729_270 (z : ℕ) : CoveredAt (270+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(270+729*z)=155602+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=53) (j:=145) (by decide +kernel)
  have start : 155602+419904*z=575506+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨575506,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_270) (.atreplace729_270) (.breplace729_270) safe729_270 check729_270 (z-1) live canPay below

theorem ray729_303 (z : ℕ) : CoveredAt (303+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(303+729*z)=174610+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=48) (j:=186) (by decide +kernel)
  have start : 174610+419904*z=594514+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨594514,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_303) (.atreplace729_303) (.breplace729_303) safe729_303 check729_303 (z-1) live canPay below

theorem ray729_313 (z : ℕ) : CoveredAt (313+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(313+729*z)=180370+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=132) (j:=43) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=121) (j:=59) (by decide +kernel)
  have start : 180370+419904*z=1020178+419904*(z-2) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1020178,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_313) (.atreplace729_313) (.breplace729_313) safe729_313 check729_313 (z-2) live canPay below

theorem ray729_335 (z : ℕ) : CoveredAt (335+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(335+729*z)=193042+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=97) (j:=86) (by decide +kernel)
  have start : 193042+419904*z=612946+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨612946,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_335) (.atreplace729_335) (.breplace729_335) safe729_335 check729_335 (z-1) live canPay below

theorem ray729_340 (z : ℕ) : CoveredAt (340+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(340+729*z)=195922+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=83) (j:=83) (by decide +kernel)
  have start : 195922+419904*z=615826+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨615826,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_340) (.atreplace729_340) (.breplace729_340) safe729_340 check729_340 (z-1) live canPay below

theorem ray729_347 (z : ℕ) : CoveredAt (347+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(347+729*z)=199954+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=126) (j:=118) (by decide +kernel)
  have start : 199954+419904*z=619858+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨619858,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_347) (.atreplace729_347) (.breplace729_347) safe729_347 check729_347 (z-1) live canPay below

theorem ray729_351 (z : ℕ) : CoveredAt (351+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(351+729*z)=202258+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=29) (j:=29) (by decide +kernel)
  have start : 202258+419904*z=622162+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨622162,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_351) (.atreplace729_351) (.breplace729_351) safe729_351 check729_351 (z-1) live canPay below

end CollatzConjecture.Row314CarryOne
