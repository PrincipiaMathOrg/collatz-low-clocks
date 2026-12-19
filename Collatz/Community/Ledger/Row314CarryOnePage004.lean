import Collatz.Community.Ledger.Row314CarryOneCore
import Collatz.Community.Ledger.Row314IndependentOwnOneData004

namespace CollatzConjecture.Row314CarryOne
open Row314IndependentOwnOne
open Row314JointOwnOne
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314OwnOneFullGradeTable (grade)
open private meet from Collatz.Community.Ledger.Row314CompSixCore
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000
theorem ray729_45 (z : ℕ) : CoveredAt (45+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(45+729*z)=26002+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=28) (j:=55) (by decide +kernel)
  have start : 26002+419904*z=445906+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨445906,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=tickets729_45) (.attickets729_45) (.btickets729_45) (unchanged (.book729_45)) (by decide +kernel) (z-1) live canPay below

theorem ray729_288 (z : ℕ) : CoveredAt (288+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(288+729*z)=165970+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=56) (j:=132) (by decide +kernel)
  have start : 165970+419904*z=585874+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨585874,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_288) (.atreplace729_288) (.breplace729_288) safe729_288 check729_288 (z-1) live canPay below

theorem ray2187_531 (z : ℕ) : CoveredAt (531+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(531+2187*z)=305938+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=64) (j:=56) (by decide +kernel)
  have start : 305938+1259712*z=1565650+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1565650,1259712⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace2187_531) (.atreplace2187_531) (.breplace2187_531) safe2187_531 check2187_531 (z-1) live canPay below

theorem ray2187_1260 (z : ℕ) : CoveredAt (1260+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(1260+2187*z)=725842+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=70) (j:=108) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=70) (j:=173) (by decide +kernel)
  have start : 725842+1259712*z=3245266+1259712*(z-2) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨3245266,1259712⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace2187_1260) (.atreplace2187_1260) (.breplace2187_1260) safe2187_1260 check2187_1260 (z-2) live canPay below

theorem ray2187_1989 (z : ℕ) : CoveredAt (1989+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(1989+2187*z)=1145746+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=23) (j:=23) (by decide +kernel)
  have start : 1145746+1259712*z=2405458+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2405458,1259712⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace2187_1989) (.atreplace2187_1989) (.breplace2187_1989) safe2187_1989 check2187_1989 (z-1) live canPay below

theorem ray729_531 (z : ℕ) : CoveredAt (531+729*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 531+729*z=531+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_531 (z/3) included inv positive live canPay below
  · have here : 531+729*z=1260+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_1260 (z/3) included inv positive live canPay below
  · have here : 531+729*z=1989+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_1989 (z/3) included inv positive live canPay below

theorem ray729_207 (z : ℕ) : CoveredAt (207+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(207+729*z)=119314+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=44) (j:=93) (by decide +kernel)
  have start : 119314+419904*z=539218+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨539218,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_207) (.atreplace729_207) (.breplace729_207) safe729_207 check729_207 (z-1) live canPay below

theorem ray729_450 (z : ℕ) : CoveredAt (450+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(450+729*z)=259282+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=40) (j:=151) (by decide +kernel)
  have start : 259282+419904*z=679186+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨679186,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=tickets729_450) (.attickets729_450) (.btickets729_450) (unchanged (.book729_450)) (by decide +kernel) (z-1) live canPay below

theorem ray729_693 (z : ℕ) : CoveredAt (693+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(693+729*z)=399250+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=73) (j:=81) (by decide +kernel)
  have start : 399250+419904*z=819154+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨819154,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_693) (.atreplace729_693) (.breplace729_693) safe729_693 check729_693 (z-1) live canPay below

theorem ray729_72 (z : ℕ) : CoveredAt (72+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(72+729*z)=41554+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=49) (j:=71) (by decide +kernel)
  have start : 41554+419904*z=461458+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨461458,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_72) (.atreplace729_72) (.breplace729_72) safe729_72 check729_72 (z-1) live canPay below

theorem ray729_315 (z : ℕ) : CoveredAt (315+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(315+729*z)=181522+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=110) (j:=56) (by decide +kernel)
  have start : 181522+419904*z=601426+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨601426,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_315) (.atreplace729_315) (.breplace729_315) safe729_315 check729_315 (z-1) live canPay below

theorem ray729_558 (z : ℕ) : CoveredAt (558+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(558+729*z)=321490+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=47) (j:=109) (by decide +kernel)
  have start : 321490+419904*z=741394+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨741394,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_558) (.atreplace729_558) (.breplace729_558) safe729_558 check729_558 (z-1) live canPay below

theorem ray729_153 (z : ℕ) : CoveredAt (153+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(153+729*z)=88210+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=90) (j:=120) (by decide +kernel)
  have start : 88210+419904*z=508114+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨508114,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_153) (.atreplace729_153) (.breplace729_153) safe729_153 check729_153 (z-1) live canPay below

theorem ray729_396 (z : ℕ) : CoveredAt (396+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(396+729*z)=228178+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=96) (j:=104) (by decide +kernel)
  have start : 228178+419904*z=648082+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨648082,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_396) (.atreplace729_396) (.breplace729_396) safe729_396 check729_396 (z-1) live canPay below

theorem ray729_639 (z : ℕ) : CoveredAt (639+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(639+729*z)=368146+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=41) (j:=106) (by decide +kernel)
  have start : 368146+419904*z=788050+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨788050,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_639) (.atreplace729_639) (.breplace729_639) safe729_639 check729_639 (z-1) live canPay below

theorem ray729_3 (z : ℕ) : CoveredAt (3+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(3+729*z)=1810+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=37) (j:=21) (by decide +kernel)
  have start : 1810+419904*z=421714+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨421714,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_3) (.atreplace729_3) (.breplace729_3) safe729_3 check729_3 (z-1) live canPay below

theorem ray729_246 (z : ℕ) : CoveredAt (246+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(246+729*z)=141778+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=45) (j:=102) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=94) (j:=70) (by decide +kernel)
  have start : 141778+419904*z=981586+419904*(z-2) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨981586,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_246) (.atreplace729_246) (.breplace729_246) safe729_246 check729_246 (z-2) live canPay below

theorem ray729_327 (z : ℕ) : CoveredAt (327+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(327+729*z)=188434+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=33) (j:=106) (by decide +kernel)
  have start : 188434+419904*z=608338+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨608338,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_327) (.atreplace729_327) (.breplace729_327) safe729_327 check729_327 (z-1) live canPay below

theorem ray729_651 (z : ℕ) : CoveredAt (651+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(651+729*z)=375058+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=87) (j:=71) (by decide +kernel)
  have start : 375058+419904*z=794962+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨794962,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_651) (.atreplace729_651) (.breplace729_651) safe729_651 check729_651 (z-1) live canPay below

theorem ray729_273 (z : ℕ) : CoveredAt (273+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(273+729*z)=157330+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=30) (j:=92) (by decide +kernel)
  have start : 157330+419904*z=577234+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨577234,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_273) (.atreplace729_273) (.breplace729_273) safe729_273 check729_273 (z-1) live canPay below

theorem ray729_192 (z : ℕ) : CoveredAt (192+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(192+729*z)=110674+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=42) (j:=61) (by decide +kernel)
  have start : 110674+419904*z=530578+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨530578,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_192) (.atreplace729_192) (.breplace729_192) safe729_192 check729_192 (z-1) live canPay below

theorem ray729_435 (z : ℕ) : CoveredAt (435+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(435+729*z)=250642+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=55) (j:=131) (by decide +kernel)
  have start : 250642+419904*z=670546+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨670546,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_435) (.atreplace729_435) (.breplace729_435) safe729_435 check729_435 (z-1) live canPay below

theorem ray729_138 (z : ℕ) : CoveredAt (138+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(138+729*z)=79570+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=70) (j:=43) (by decide +kernel)
  have start : 79570+419904*z=499474+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨499474,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_138) (.atreplace729_138) (.breplace729_138) safe729_138 check729_138 (z-1) live canPay below

theorem ray729_219 (z : ℕ) : CoveredAt (219+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(219+729*z)=126226+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=38) (j:=57) (by decide +kernel)
  have start : 126226+419904*z=546130+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨546130,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_219) (.atreplace729_219) (.breplace729_219) safe729_219 check729_219 (z-1) live canPay below

theorem ray729_705 (z : ℕ) : CoveredAt (705+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(705+729*z)=406162+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=26) (j:=26) (by decide +kernel)
  have start : 406162+419904*z=826066+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨826066,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace729_705) (.atreplace729_705) (.breplace729_705) safe729_705 check729_705 (z-1) live canPay below

theorem ray729_12 (z : ℕ) : CoveredAt (12+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(12+729*z)=6994+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=64) (j:=53) (by decide +kernel)
  have start : 6994+419904*z=426898+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨426898,419904⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=tickets729_12) (.attickets729_12) (.btickets729_12) (unchanged (.book729_12)) (by decide +kernel) (z-1) live canPay below

theorem ray2187_93 (z : ℕ) : CoveredAt (93+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(93+2187*z)=53650+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=53) (j:=26) (by decide +kernel)
  have start : 53650+1259712*z=1313362+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1313362,1259712⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace2187_93) (.atreplace2187_93) (.breplace2187_93) safe2187_93 check2187_93 (z-1) live canPay below

theorem ray2187_822 (z : ℕ) : CoveredAt (822+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(822+2187*z)=473554+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=135) (j:=65) (by decide +kernel)
  have start : 473554+1259712*z=1733266+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1733266,1259712⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace2187_822) (.atreplace2187_822) (.breplace2187_822) safe2187_822 check2187_822 (z-1) live canPay below

theorem ray2187_1551 (z : ℕ) : CoveredAt (1551+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(1551+2187*z)=893458+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=104) (j:=58) (by decide +kernel)
  have start : 893458+1259712*z=2153170+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2153170,1259712⟩) (clock:=6) (level:=1) (period:=1)
    (rs:=replace2187_1551) (.atreplace2187_1551) (.breplace2187_1551) safe2187_1551 check2187_1551 (z-1) live canPay below

theorem ray729_93 (z : ℕ) : CoveredAt (93+729*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 93+729*z=93+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_93 (z/3) included inv positive live canPay below
  · have here : 93+729*z=822+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_822 (z/3) included inv positive live canPay below
  · have here : 93+729*z=1551+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_1551 (z/3) included inv positive live canPay below

end CollatzConjecture.Row314CarryOne
