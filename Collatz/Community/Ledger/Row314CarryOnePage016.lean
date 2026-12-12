import Collatz.Community.Ledger.Row314CarryOneCore
import Collatz.Community.Ledger.Row314IndependentOwnOneData016

namespace CollatzConjecture.Row314CarryOne
open Row314IndependentOwnOne
open Row314JointOwnOne
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314OwnOneFullGradeTable (grade)
open private meet from Collatz.Community.Ledger.Row314CompSixCore
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000
theorem ray2187_560 (z : ℕ) : CoveredAt (560+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(560+2187*z)=322642+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=112) (j:=77) (by decide +kernel)
  have start : 322642+1259712*z=1582354+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1582354,1259712⟩) (clock:=6) (level:=2) (period:=1)
    (rs:=replace2187_560) (.atreplace2187_560) (.breplace2187_560) safe2187_560 check2187_560 (z-1) live canPay below

theorem ray2187_1289 (z : ℕ) : CoveredAt (1289+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(1289+2187*z)=742546+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=112) (j:=55) (by decide +kernel)
  have start : 742546+1259712*z=2002258+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2002258,1259712⟩) (clock:=6) (level:=2) (period:=1)
    (rs:=replace2187_1289) (.atreplace2187_1289) (.breplace2187_1289) safe2187_1289 check2187_1289 (z-1) live canPay below

theorem ray2187_2018 (z : ℕ) : CoveredAt (2018+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(2018+2187*z)=1162450+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=96) (j:=58) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=71) (j:=166) (by decide +kernel)
  have start : 1162450+1259712*z=3681874+1259712*(z-2) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨3681874,1259712⟩) (clock:=6) (level:=2) (period:=1)
    (rs:=replace2187_2018) (.atreplace2187_2018) (.breplace2187_2018) safe2187_2018 check2187_2018 (z-2) live canPay below

theorem ray729_560 (z : ℕ) : CoveredAt (560+729*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 560+729*z=560+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_560 (z/3) included inv positive live canPay below
  · have here : 560+729*z=1289+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_1289 (z/3) included inv positive live canPay below
  · have here : 560+729*z=2018+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_2018 (z/3) included inv positive live canPay below

theorem ray729_562 (z : ℕ) : CoveredAt (562+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(562+729*z)=323794+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=57) (j:=171) (by decide +kernel)
  have start : 323794+419904*z=743698+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨743698,419904⟩) (clock:=6) (level:=2) (period:=1)
    (rs:=replace729_562) (.atreplace729_562) (.breplace729_562) safe729_562 check729_562 (z-1) live canPay below

theorem ray729_572 (z : ℕ) : CoveredAt (572+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(572+729*z)=329554+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=114) (j:=76) (by decide +kernel)
  have start : 329554+419904*z=749458+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨749458,419904⟩) (clock:=6) (level:=2) (period:=1)
    (rs:=replace729_572) (.atreplace729_572) (.breplace729_572) safe729_572 check729_572 (z-1) live canPay below

theorem ray729_597 (z : ℕ) : CoveredAt (597+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(597+729*z)=343954+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=36) (j:=106) (by decide +kernel)
  have start : 343954+419904*z=763858+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨763858,419904⟩) (clock:=6) (level:=2) (period:=1)
    (rs:=replace729_597) (.atreplace729_597) (.breplace729_597) safe729_597 check729_597 (z-1) live canPay below

theorem ray729_598 (z : ℕ) : CoveredAt (598+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(598+729*z)=344530+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=120) (j:=66) (by decide +kernel)
  have start : 344530+419904*z=764434+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨764434,419904⟩) (clock:=6) (level:=2) (period:=1)
    (rs:=replace729_598) (.atreplace729_598) (.breplace729_598) safe729_598 check729_598 (z-1) live canPay below

theorem ray729_609 (z : ℕ) : CoveredAt (609+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(609+729*z)=350866+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=125) (j:=82) (by decide +kernel)
  have start : 350866+419904*z=770770+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨770770,419904⟩) (clock:=6) (level:=2) (period:=1)
    (rs:=replace729_609) (.atreplace729_609) (.breplace729_609) safe729_609 check729_609 (z-1) live canPay below

theorem ray729_619 (z : ℕ) : CoveredAt (619+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(619+729*z)=356626+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=32) (j:=32) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=93) (j:=82) (by decide +kernel)
  have start : 356626+419904*z=1196434+419904*(z-2) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1196434,419904⟩) (clock:=6) (level:=2) (period:=1)
    (rs:=replace729_619) (.atreplace729_619) (.breplace729_619) safe729_619 check729_619 (z-2) live canPay below

theorem ray729_655 (z : ℕ) : CoveredAt (655+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(655+729*z)=377362+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=150) (j:=47) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=82) (j:=147) (by decide +kernel)
  have start : 377362+419904*z=1217170+419904*(z-2) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1217170,419904⟩) (clock:=6) (level:=2) (period:=1)
    (rs:=replace729_655) (.atreplace729_655) (.breplace729_655) safe729_655 check729_655 (z-2) live canPay below

theorem ray729_662 (z : ℕ) : CoveredAt (662+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(662+729*z)=381394+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=42) (j:=134) (by decide +kernel)
  have start : 381394+419904*z=801298+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨801298,419904⟩) (clock:=6) (level:=2) (period:=1)
    (rs:=replace729_662) (.atreplace729_662) (.breplace729_662) safe729_662 check729_662 (z-1) live canPay below

theorem ray729_677 (z : ℕ) : CoveredAt (677+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(677+729*z)=390034+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=46) (j:=127) (by decide +kernel)
  have start : 390034+419904*z=809938+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨809938,419904⟩) (clock:=6) (level:=2) (period:=1)
    (rs:=replace729_677) (.atreplace729_677) (.breplace729_677) safe729_677 check729_677 (z-1) live canPay below

theorem ray729_679 (z : ℕ) : CoveredAt (679+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(679+729*z)=391186+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=65) (j:=62) (by decide +kernel)
  have start : 391186+419904*z=811090+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨811090,419904⟩) (clock:=6) (level:=2) (period:=1)
    (rs:=replace729_679) (.atreplace729_679) (.breplace729_679) safe729_679 check729_679 (z-1) live canPay below

theorem ray729_684 (z : ℕ) : CoveredAt (684+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(684+729*z)=394066+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=92) (j:=108) (by decide +kernel)
  have start : 394066+419904*z=813970+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨813970,419904⟩) (clock:=6) (level:=2) (period:=1)
    (rs:=replace729_684) (.atreplace729_684) (.breplace729_684) safe729_684 check729_684 (z-1) live canPay below

theorem ray729_709 (z : ℕ) : CoveredAt (709+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(709+729*z)=408466+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=71) (j:=125) (by decide +kernel)
  have start : 408466+419904*z=828370+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨828370,419904⟩) (clock:=6) (level:=2) (period:=1)
    (rs:=replace729_709) (.atreplace729_709) (.breplace729_709) safe729_709 check729_709 (z-1) live canPay below

theorem ray729_716 (z : ℕ) : CoveredAt (716+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(716+729*z)=412498+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=64) (j:=129) (by decide +kernel)
  have start : 412498+419904*z=832402+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨832402,419904⟩) (clock:=6) (level:=2) (period:=1)
    (rs:=replace729_716) (.atreplace729_716) (.breplace729_716) safe729_716 check729_716 (z-1) live canPay below

theorem ray729_726 (z : ℕ) : CoveredAt (726+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(726+729*z)=418258+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=70) (j:=127) (by decide +kernel)
  have start : 418258+419904*z=838162+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨838162,419904⟩) (clock:=6) (level:=2) (period:=1)
    (rs:=replace729_726) (.atreplace729_726) (.breplace729_726) safe729_726 check729_726 (z-1) live canPay below

theorem ray729_7 (z : ℕ) : CoveredAt (7+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(7+729*z)=4114+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=19) (j:=46) (by decide +kernel)
  have start : 4114+419904*z=424018+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨424018,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_7) (.atreplace729_7) (.breplace729_7) safe729_7 check729_7 (z-1) live canPay below

theorem ray729_10 (z : ℕ) : CoveredAt (10+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(10+729*z)=5842+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=42) (j:=34) (by decide +kernel)
  have start : 5842+419904*z=425746+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨425746,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_10) (.atreplace729_10) (.breplace729_10) safe729_10 check729_10 (z-1) live canPay below

theorem ray2187_13 (z : ℕ) : CoveredAt (13+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(13+2187*z)=7570+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=80) (j:=50) (by decide +kernel)
  have start : 7570+1259712*z=1267282+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1267282,1259712⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace2187_13) (.atreplace2187_13) (.breplace2187_13) safe2187_13 check2187_13 (z-1) live canPay below

theorem ray2187_742 (z : ℕ) : CoveredAt (742+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(742+2187*z)=427474+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=75) (j:=75) (by decide +kernel)
  have start : 427474+1259712*z=1687186+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1687186,1259712⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace2187_742) (.atreplace2187_742) (.breplace2187_742) safe2187_742 check2187_742 (z-1) live canPay below

theorem ray2187_1471 (z : ℕ) : CoveredAt (1471+2187*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(1471+2187*z)=847378+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=132) (j:=94) (by decide +kernel)
  have start : 847378+1259712*z=2107090+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2107090,1259712⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace2187_1471) (.atreplace2187_1471) (.breplace2187_1471) safe2187_1471 check2187_1471 (z-1) live canPay below

theorem ray729_13 (z : ℕ) : CoveredAt (13+729*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have here : 13+729*z=13+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_13 (z/3) included inv positive live canPay below
  · have here : 13+729*z=742+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_742 (z/3) included inv positive live canPay below
  · have here : 13+729*z=1471+2187*(z/3) := by omega
    rw [here]
    intro P L ceiling fee W included inv positive live canPay below
    exact ray2187_1471 (z/3) included inv positive live canPay below

theorem ray729_21 (z : ℕ) : CoveredAt (21+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(21+729*z)=12178+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=38) (j:=87) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=42) (j:=42) (by decide +kernel)
  have start : 12178+419904*z=851986+419904*(z-2) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨851986,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_21) (.atreplace729_21) (.breplace729_21) safe729_21 check729_21 (z-2) live canPay below

theorem ray729_22 (z : ℕ) : CoveredAt (22+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(22+729*z)=12754+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=49) (j:=68) (by decide +kernel)
  have start : 12754+419904*z=432658+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨432658,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_22) (.atreplace729_22) (.breplace729_22) safe729_22 check729_22 (z-1) live canPay below

theorem ray729_30 (z : ℕ) : CoveredAt (30+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(30+729*z)=17362+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=44) (j:=63) (by decide +kernel)
  have start : 17362+419904*z=437266+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨437266,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_30) (.atreplace729_30) (.breplace729_30) safe729_30 check729_30 (z-1) live canPay below

theorem ray729_55 (z : ℕ) : CoveredAt (55+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(55+729*z)=31762+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=82) (j:=50) (by decide +kernel)
  have start : 31762+419904*z=451666+419904*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨451666,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_55) (.atreplace729_55) (.breplace729_55) safe729_55 check729_55 (z-1) live canPay below

theorem ray729_56 (z : ℕ) : CoveredAt (56+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(56+729*z)=32338+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=90) (j:=117) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=101) (j:=74) (by decide +kernel)
  have start : 32338+419904*z=872146+419904*(z-2) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨872146,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_56) (.atreplace729_56) (.breplace729_56) safe729_56 check729_56 (z-2) live canPay below

theorem ray729_60 (z : ℕ) : CoveredAt (60+729*z) := by
  intro P L ceiling fee W included inv _ live canPay below
  have begin : 82+576*(60+729*z)=34642+419904*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=25) (j:=25) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=76) (j:=95) (by decide +kernel)
  have start : 34642+419904*z=874450+419904*(z-2) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨874450,419904⟩) (clock:=6) (level:=3) (period:=1)
    (rs:=replace729_60) (.atreplace729_60) (.breplace729_60) safe729_60 check729_60 (z-2) live canPay below

end CollatzConjecture.Row314CarryOne
