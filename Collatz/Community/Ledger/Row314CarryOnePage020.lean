import Collatz.Community.Ledger.Row314CarryOneCore
import Collatz.Community.Ledger.Row314IndependentOwnOneData020

namespace CollatzConjecture.Row314CarryOne
open Row314IndependentOwnOne
open Row314JointOwnOne
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314OwnOneFullGradeTable (grade)
open private meet from Collatz.Community.Ledger.Row314CompSixCore
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000
theorem ray729_65 (z : ℕ) : CoveredAt (65+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(65+729*z)=37522+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=29) (j:=29) (by decide +kernel)
  have start : 37522+419904*z=457426+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨457426,419904⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace729_65) (.atreplace729_65) (.breplace729_65) safe729_65 check729_65 (z-1) live canPay below

theorem ray729_77 (z : ℕ) : CoveredAt (77+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(77+729*z)=44434+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=100) (j:=35) (by decide +kernel)
  have start : 44434+419904*z=464338+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨464338,419904⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace729_77) (.atreplace729_77) (.breplace729_77) safe729_77 check729_77 (z-1) live canPay below

theorem ray729_83 (z : ℕ) : CoveredAt (83+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(83+729*z)=47890+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=59) (j:=200) (by decide +kernel)
  have start : 47890+419904*z=467794+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨467794,419904⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace729_83) (.atreplace729_83) (.breplace729_83) safe729_83 check729_83 (z-1) live canPay below

theorem ray2187_84 (z : ℕ) : CoveredAt (84+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(84+2187*z)=48466+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=60) (j:=95) (by decide +kernel)
  have start : 48466+1259712*z=1308178+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1308178,1259712⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace2187_84) (.atreplace2187_84) (.breplace2187_84) safe2187_84 check2187_84 (z-1) live canPay below

theorem ray2187_813 (z : ℕ) : CoveredAt (813+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(813+2187*z)=468370+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=97) (j:=67) (by decide +kernel)
  have start : 468370+1259712*z=1728082+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1728082,1259712⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace2187_813) (.atreplace2187_813) (.breplace2187_813) safe2187_813 check2187_813 (z-1) live canPay below

theorem ray2187_1542 (z : ℕ) : CoveredAt (1542+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(1542+2187*z)=888274+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=77) (j:=147) (by decide +kernel)
  have start : 888274+1259712*z=2147986+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2147986,1259712⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace2187_1542) (.atreplace2187_1542) (.breplace2187_1542) safe2187_1542 check2187_1542 (z-1) live canPay below

theorem ray729_84 (z : ℕ) : CoveredAt (84+729*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 84+729*z=84+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_84 (z/3) included inv positive live canPay below
  · have here : 84+729*z=813+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_813 (z/3) included inv positive live canPay below
  · have here : 84+729*z=1542+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_1542 (z/3) included inv positive live canPay below

theorem ray729_88 (z : ℕ) : CoveredAt (88+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(88+729*z)=50770+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=49) (j:=133) (by decide +kernel)
  have start : 50770+419904*z=470674+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨470674,419904⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace729_88) (.atreplace729_88) (.breplace729_88) safe729_88 check729_88 (z-1) live canPay below

theorem ray729_95 (z : ℕ) : CoveredAt (95+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(95+729*z)=54802+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=48) (j:=40) (by decide +kernel)
  have start : 54802+419904*z=474706+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨474706,419904⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace729_95) (.atreplace729_95) (.breplace729_95) safe729_95 check729_95 (z-1) live canPay below

theorem ray729_104 (z : ℕ) : CoveredAt (104+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(104+729*z)=59986+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=43) (j:=75) (by decide +kernel)
  have start : 59986+419904*z=479890+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨479890,419904⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace729_104) (.atreplace729_104) (.breplace729_104) safe729_104 check729_104 (z-1) live canPay below

theorem ray2187_155 (z : ℕ) : CoveredAt (155+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(155+2187*z)=89362+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=23) (j:=23) (by decide +kernel)
  have start : 89362+1259712*z=1349074+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1349074,1259712⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace2187_155) (.atreplace2187_155) (.breplace2187_155) safe2187_155 check2187_155 (z-1) live canPay below

theorem ray2187_884 (z : ℕ) : CoveredAt (884+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(884+2187*z)=509266+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=29) (j:=29) (by decide +kernel)
  have start : 509266+1259712*z=1768978+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1768978,1259712⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace2187_884) (.atreplace2187_884) (.breplace2187_884) safe2187_884 check2187_884 (z-1) live canPay below

theorem ray2187_1613 (z : ℕ) : CoveredAt (1613+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(1613+2187*z)=929170+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=87) (j:=98) (by decide +kernel)
  have start : 929170+1259712*z=2188882+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2188882,1259712⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace2187_1613) (.atreplace2187_1613) (.breplace2187_1613) safe2187_1613 check2187_1613 (z-1) live canPay below

theorem ray729_155 (z : ℕ) : CoveredAt (155+729*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 155+729*z=155+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_155 (z/3) included inv positive live canPay below
  · have here : 155+729*z=884+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_884 (z/3) included inv positive live canPay below
  · have here : 155+729*z=1613+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_1613 (z/3) included inv positive live canPay below

theorem ray729_156 (z : ℕ) : CoveredAt (156+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(156+729*z)=89938+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=74) (j:=112) (by decide +kernel)
  have start : 89938+419904*z=509842+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨509842,419904⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace729_156) (.atreplace729_156) (.breplace729_156) safe729_156 check729_156 (z-1) live canPay below

theorem ray729_159 (z : ℕ) : CoveredAt (159+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(159+729*z)=91666+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=26) (j:=72) (by decide +kernel)
  have start : 91666+419904*z=511570+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨511570,419904⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace729_159) (.atreplace729_159) (.breplace729_159) safe729_159 check729_159 (z-1) live canPay below

theorem ray729_174 (z : ℕ) : CoveredAt (174+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(174+729*z)=100306+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=58) (j:=74) (by decide +kernel)
  have start : 100306+419904*z=520210+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨520210,419904⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=tickets729_174) (.attickets729_174) (.btickets729_174) (unchanged (.book729_174)) (by decide +kernel) (z-1) live canPay below

theorem ray729_178 (z : ℕ) : CoveredAt (178+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(178+729*z)=102610+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=57) (j:=49) (by decide +kernel)
  have start : 102610+419904*z=522514+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨522514,419904⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace729_178) (.atreplace729_178) (.breplace729_178) safe729_178 check729_178 (z-1) live canPay below

theorem ray2187_184 (z : ℕ) : CoveredAt (184+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(184+2187*z)=106066+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=79) (j:=66) (by decide +kernel)
  have start : 106066+1259712*z=1365778+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1365778,1259712⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace2187_184) (.atreplace2187_184) (.breplace2187_184) safe2187_184 check2187_184 (z-1) live canPay below

theorem ray2187_913 (z : ℕ) : CoveredAt (913+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(913+2187*z)=525970+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=102) (j:=110) (by decide +kernel)
  have start : 525970+1259712*z=1785682+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1785682,1259712⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace2187_913) (.atreplace2187_913) (.breplace2187_913) safe2187_913 check2187_913 (z-1) live canPay below

theorem ray2187_1642 (z : ℕ) : CoveredAt (1642+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(1642+2187*z)=945874+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=39) (j:=112) (by decide +kernel)
  have start : 945874+1259712*z=2205586+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2205586,1259712⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace2187_1642) (.atreplace2187_1642) (.breplace2187_1642) safe2187_1642 check2187_1642 (z-1) live canPay below

theorem ray729_184 (z : ℕ) : CoveredAt (184+729*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 184+729*z=184+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_184 (z/3) included inv positive live canPay below
  · have here : 184+729*z=913+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_913 (z/3) included inv positive live canPay below
  · have here : 184+729*z=1642+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_1642 (z/3) included inv positive live canPay below

theorem ray729_189 (z : ℕ) : CoveredAt (189+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(189+729*z)=108946+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=16) (j:=81) (by decide +kernel)
  have start : 108946+419904*z=528850+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨528850,419904⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace729_189) (.atreplace729_189) (.breplace729_189) safe729_189 check729_189 (z-1) live canPay below

theorem ray729_191 (z : ℕ) : CoveredAt (191+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(191+729*z)=110098+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=40) (j:=40) (by decide +kernel)
  have start : 110098+419904*z=530002+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨530002,419904⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace729_191) (.atreplace729_191) (.breplace729_191) safe729_191 check729_191 (z-1) live canPay below

theorem ray729_195 (z : ℕ) : CoveredAt (195+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(195+729*z)=112402+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=119) (j:=65) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=86) (j:=62) (by decide +kernel)
  have start : 112402+419904*z=952210+419904*(z-2) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨952210,419904⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace729_195) (.atreplace729_195) (.breplace729_195) safe729_195 check729_195 (z-2) live canPay below

theorem ray729_213 (z : ℕ) : CoveredAt (213+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(213+729*z)=122770+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=46) (j:=130) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=75) (j:=43) (by decide +kernel)
  have start : 122770+419904*z=962578+419904*(z-2) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨962578,419904⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace729_213) (.atreplace729_213) (.breplace729_213) safe729_213 check729_213 (z-2) live canPay below

theorem ray729_227 (z : ℕ) : CoveredAt (227+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(227+729*z)=130834+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=39) (j:=77) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=37) (j:=37) (by decide +kernel)
  have start : 130834+419904*z=970642+419904*(z-2) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨970642,419904⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace729_227) (.atreplace729_227) (.breplace729_227) safe729_227 check729_227 (z-2) live canPay below

theorem ray729_231 (z : ℕ) : CoveredAt (231+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(231+729*z)=133138+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=120) (j:=74) (by decide +kernel)
  have start : 133138+419904*z=553042+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨553042,419904⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace729_231) (.atreplace729_231) (.breplace729_231) safe729_231 check729_231 (z-1) live canPay below

theorem ray729_235 (z : ℕ) : CoveredAt (235+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(235+729*z)=135442+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=127) (j:=108) (by decide +kernel)
  have start : 135442+419904*z=555346+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨555346,419904⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace729_235) (.atreplace729_235) (.breplace729_235) safe729_235 check729_235 (z-1) live canPay below

theorem ray729_241 (z : ℕ) : CoveredAt (241+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(241+729*z)=138898+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=70) (j:=173) (by decide +kernel)
  have start : 138898+419904*z=558802+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨558802,419904⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace729_241) (.atreplace729_241) (.breplace729_241) safe729_241 check729_241 (z-1) live canPay below

theorem ray729_250 (z : ℕ) : CoveredAt (250+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(250+729*z)=144082+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=51) (j:=108) (by decide +kernel)
  have start : 144082+419904*z=563986+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨563986,419904⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=tickets729_250) (.attickets729_250) (.btickets729_250) (unchanged (.book729_250)) (by decide +kernel) (z-1) live canPay below

theorem ray2187_275 (z : ℕ) : CoveredAt (275+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(275+2187*z)=158482+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=42) (j:=69) (by decide +kernel)
  have start : 158482+1259712*z=1418194+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1418194,1259712⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace2187_275) (.atreplace2187_275) (.breplace2187_275) safe2187_275 check2187_275 (z-1) live canPay below

theorem ray2187_1004 (z : ℕ) : CoveredAt (1004+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(1004+2187*z)=578386+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=121) (j:=116) (by decide +kernel)
  have start : 578386+1259712*z=1838098+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1838098,1259712⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace2187_1004) (.atreplace2187_1004) (.breplace2187_1004) safe2187_1004 check2187_1004 (z-1) live canPay below

theorem ray2187_1733 (z : ℕ) : CoveredAt (1733+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(1733+2187*z)=998290+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=37) (j:=121) (by decide +kernel)
  have start : 998290+1259712*z=2258002+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2258002,1259712⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace2187_1733) (.atreplace2187_1733) (.breplace2187_1733) safe2187_1733 check2187_1733 (z-1) live canPay below

theorem ray729_275 (z : ℕ) : CoveredAt (275+729*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 275+729*z=275+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_275 (z/3) included inv positive live canPay below
  · have here : 275+729*z=1004+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_1004 (z/3) included inv positive live canPay below
  · have here : 275+729*z=1733+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_1733 (z/3) included inv positive live canPay below

theorem ray729_299 (z : ℕ) : CoveredAt (299+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(299+729*z)=172306+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=98) (j:=60) (by decide +kernel)
  have start : 172306+419904*z=592210+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨592210,419904⟩) (clock:=6) (level:=6) (period:=1)
    (rs:=replace729_299) (.atreplace729_299) (.breplace729_299) safe729_299 check729_299 (z-1) live canPay below

end CollatzConjecture.Row314CarryOne
