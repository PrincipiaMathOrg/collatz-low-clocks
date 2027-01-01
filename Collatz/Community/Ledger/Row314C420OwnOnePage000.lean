import Collatz.Community.Ledger.Row314C420OwnOneCore

namespace CollatzConjecture.Row314C420OwnOne

open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314FootRank (Foot)
open Row314JointOwnOne
open Row314OwnOneFullGradeTable (grade)
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
open private meet from Collatz.Community.Ledger.Row314CompSixCore
theorem ray81_24 (z : ℕ) : CoveredAt (24+81*z) := by
  intro P L ceiling fee included inv _ live notFoot below
  have eq₁ : 82+576*(24+81*z)=13906+46656*z := by omega
  rw [eq₁] at live notFoot below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=50) (j:=115) (by decide +kernel)
  have eq₂ : 13906+46656*z=60562+46656*(z-1) := by omega
  rw [eq₂] at live notFoot below ⊢
  exact leaf included inv (f:=⟨60562,46656⟩) (clock:=6) (level:=1)
    (period:=9) (rs:=tickets81_24) (unchanged (Accepted.book81_24) (by decide +kernel))
    (by decide +kernel) (z-1) live notFoot below

theorem ray81_37 (z : ℕ) : CoveredAt (37+81*z) := by
  intro P L ceiling fee included inv _ live notFoot below
  have eq₁ : 82+576*(37+81*z)=21394+46656*z := by omega
  rw [eq₁] at live notFoot below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=58) (j:=58) (by decide +kernel)
  have eq₂ : 21394+46656*z=68050+46656*(z-1) := by omega
  rw [eq₂] at live notFoot below ⊢
  exact leaf included inv (f:=⟨68050,46656⟩) (clock:=6) (level:=1)
    (period:=9) (rs:=tickets81_37) (unchanged (Accepted.book81_37) (by decide +kernel))
    (by decide +kernel) (z-1) live notFoot below

theorem ray81_20 (z : ℕ) : CoveredAt (20+81*z) := by
  intro P L ceiling fee included inv _ live notFoot below
  have eq₁ : 82+576*(20+81*z)=11602+46656*z := by omega
  rw [eq₁] at live notFoot below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=49) (j:=106) (by decide +kernel)
  have eq₂ : 11602+46656*z=58258+46656*(z-1) := by omega
  rw [eq₂] at live notFoot below ⊢
  exact leaf included inv (f:=⟨58258,46656⟩) (clock:=6) (level:=1)
    (period:=9) (rs:=tickets81_20) (unchanged (Accepted.book81_20) (by decide +kernel))
    (by decide +kernel) (z-1) live notFoot below

theorem ray81_35 (z : ℕ) : CoveredAt (35+81*z) := by
  intro P L ceiling fee included inv _ live notFoot below
  have eq₁ : 82+576*(35+81*z)=20242+46656*z := by omega
  rw [eq₁] at live notFoot below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  have eq₂ : 20242+46656*z=66898+46656*(z-1) := by omega
  rw [eq₂] at live notFoot below ⊢
  exact leaf included inv (f:=⟨66898,46656⟩) (clock:=6) (level:=1)
    (period:=9) (rs:=tickets81_35) (unchanged (Accepted.book81_35) (by decide +kernel))
    (by decide +kernel) (z-1) live notFoot below

theorem ray81_53 (z : ℕ) : CoveredAt (53+81*z) := by
  intro P L ceiling fee included inv _ live notFoot below
  have eq₁ : 82+576*(53+81*z)=30610+46656*z := by omega
  rw [eq₁] at live notFoot below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=109) (j:=136) (by decide +kernel)
  have eq₂ : 30610+46656*z=77266+46656*(z-1) := by omega
  rw [eq₂] at live notFoot below ⊢
  exact leaf included inv (f:=⟨77266,46656⟩) (clock:=6) (level:=1)
    (period:=9) (rs:=tickets81_53) (unchanged (Accepted.book81_53) (by decide +kernel))
    (by decide +kernel) (z-1) live notFoot below

theorem ray243_0 (z : ℕ) : CoveredAt (0+243*z) := by
  intro P L ceiling fee included inv _ live notFoot below
  have eq₁ : 82+576*(0+243*z)=82+139968*z := by omega
  rw [eq₁] at live notFoot below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=4) (j:=23) (by decide +kernel)
  have eq₂ : 82+139968*z=140050+139968*(z-1) := by omega
  rw [eq₂] at live notFoot below ⊢
  exact leaf included inv (f:=⟨140050,139968⟩) (clock:=6) (level:=1)
    (period:=3) (rs:=tickets243_0) (unchanged (Accepted.book243_0) (by decide +kernel))
    (by decide +kernel) (z-1) live notFoot below

theorem ray243_81 (z : ℕ) : CoveredAt (81+243*z) := by
  intro P L ceiling fee included inv _ live notFoot below
  have eq₁ : 82+576*(81+243*z)=46738+139968*z := by omega
  rw [eq₁] at live notFoot below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=28) (j:=66) (by decide +kernel)
  have eq₂ : 46738+139968*z=186706+139968*(z-1) := by omega
  rw [eq₂] at live notFoot below ⊢
  exact leaf included inv (f:=⟨186706,139968⟩) (clock:=6) (level:=1)
    (period:=3) (rs:=tickets243_81) (unchanged (Accepted.book243_81) (by decide +kernel))
    (by decide +kernel) (z-1) live notFoot below

theorem ray243_54 (z : ℕ) : CoveredAt (54+243*z) := by
  intro P L ceiling fee included inv _ live notFoot below
  have eq₁ : 82+576*(54+243*z)=31186+139968*z := by omega
  rw [eq₁] at live notFoot below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=40) (j:=59) (by decide +kernel)
  have eq₂ : 31186+139968*z=171154+139968*(z-1) := by omega
  rw [eq₂] at live notFoot below ⊢
  exact leaf included inv (f:=⟨171154,139968⟩) (clock:=6) (level:=1)
    (period:=3) (rs:=tickets243_54) (unchanged (Accepted.book243_54) (by decide +kernel))
    (by decide +kernel) (z-1) live notFoot below

theorem ray243_117 (z : ℕ) : CoveredAt (117+243*z) := by
  intro P L ceiling fee included inv _ live notFoot below
  have eq₁ : 82+576*(117+243*z)=67474+139968*z := by omega
  rw [eq₁] at live notFoot below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=42) (j:=145) (by decide +kernel)
  have eq₂ : 67474+139968*z=207442+139968*(z-1) := by omega
  rw [eq₂] at live notFoot below ⊢
  exact leaf included inv (f:=⟨207442,139968⟩) (clock:=6) (level:=1)
    (period:=3) (rs:=tickets243_117) (unchanged (Accepted.book243_117) (by decide +kernel))
    (by decide +kernel) (z-1) live notFoot below

theorem ray243_225 (z : ℕ) : CoveredAt (225+243*z) := by
  intro P L ceiling fee included inv _ live notFoot below
  have eq₁ : 82+576*(225+243*z)=129682+139968*z := by omega
  rw [eq₁] at live notFoot below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=81) (j:=119) (by decide +kernel)
  have eq₂ : 129682+139968*z=269650+139968*(z-1) := by omega
  rw [eq₂] at live notFoot below ⊢
  exact leaf included inv (f:=⟨269650,139968⟩) (clock:=6) (level:=1)
    (period:=3) (rs:=tickets243_225) (unchanged (Accepted.book243_225) (by decide +kernel))
    (by decide +kernel) (z-1) live notFoot below

theorem ray243_18 (z : ℕ) : CoveredAt (18+243*z) := by
  intro P L ceiling fee included inv _ live notFoot below
  have eq₁ : 82+576*(18+243*z)=10450+139968*z := by omega
  rw [eq₁] at live notFoot below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=52) (j:=82) (by decide +kernel)
  have eq₂ : 10450+139968*z=150418+139968*(z-1) := by omega
  rw [eq₂] at live notFoot below ⊢
  exact leaf included inv (f:=⟨150418,139968⟩) (clock:=6) (level:=1)
    (period:=3) (rs:=tickets243_18) (unchanged (Accepted.book243_18) (by decide +kernel))
    (by decide +kernel) (z-1) live notFoot below

theorem ray243_99 (z : ℕ) : CoveredAt (99+243*z) := by
  intro P L ceiling fee included inv _ live notFoot below
  have eq₁ : 82+576*(99+243*z)=57106+139968*z := by omega
  rw [eq₁] at live notFoot below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=56) (j:=159) (by decide +kernel)
  have eq₂ : 57106+139968*z=197074+139968*(z-1) := by omega
  rw [eq₂] at live notFoot below ⊢
  exact leaf included inv (f:=⟨197074,139968⟩) (clock:=6) (level:=1)
    (period:=3) (rs:=tickets243_99) (unchanged (Accepted.book243_99) (by decide +kernel))
    (by decide +kernel) (z-1) live notFoot below

theorem ray243_126 (z : ℕ) : CoveredAt (126+243*z) := by
  intro P L ceiling fee included inv _ live notFoot below
  have eq₁ : 82+576*(126+243*z)=72658+139968*z := by omega
  rw [eq₁] at live notFoot below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=134) (j:=96) (by decide +kernel)
  have eq₂ : 72658+139968*z=212626+139968*(z-1) := by omega
  rw [eq₂] at live notFoot below ⊢
  exact leaf included inv (f:=⟨212626,139968⟩) (clock:=6) (level:=1)
    (period:=3) (rs:=tickets243_126) (unchanged (Accepted.book243_126) (by decide +kernel))
    (by decide +kernel) (z-1) live notFoot below

theorem ray243_234 (z : ℕ) : CoveredAt (234+243*z) := by
  intro P L ceiling fee included inv _ live notFoot below
  have eq₁ : 82+576*(234+243*z)=134866+139968*z := by omega
  rw [eq₁] at live notFoot below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=39) (j:=66) (by decide +kernel)
  have eq₂ : 134866+139968*z=274834+139968*(z-1) := by omega
  rw [eq₂] at live notFoot below ⊢
  exact leaf included inv (f:=⟨274834,139968⟩) (clock:=6) (level:=1)
    (period:=3) (rs:=tickets243_234) (unchanged (Accepted.book243_234) (by decide +kernel))
    (by decide +kernel) (z-1) live notFoot below

theorem ray243_57 (z : ℕ) : CoveredAt (57+243*z) := by
  intro P L ceiling fee included inv _ live notFoot below
  have eq₁ : 82+576*(57+243*z)=32914+139968*z := by omega
  rw [eq₁] at live notFoot below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=112) (j:=20) (by decide +kernel)
  have eq₂ : 32914+139968*z=172882+139968*(z-1) := by omega
  rw [eq₂] at live notFoot below ⊢
  exact leaf included inv (f:=⟨172882,139968⟩) (clock:=6) (level:=1)
    (period:=3) (rs:=tickets243_57) (unchanged (Accepted.book243_57) (by decide +kernel))
    (by decide +kernel) (z-1) live notFoot below

theorem ray243_39 (z : ℕ) : CoveredAt (39+243*z) := by
  intro P L ceiling fee included inv _ live notFoot below
  have eq₁ : 82+576*(39+243*z)=22546+139968*z := by omega
  rw [eq₁] at live notFoot below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=119) (j:=65) (by decide +kernel)
  have eq₂ : 22546+139968*z=162514+139968*(z-1) := by omega
  rw [eq₂] at live notFoot below ⊢
  exact leaf included inv (f:=⟨162514,139968⟩) (clock:=6) (level:=1)
    (period:=3) (rs:=tickets243_39) (unchanged (Accepted.book243_39) (by decide +kernel))
    (by decide +kernel) (z-1) live notFoot below

theorem ray243_120 (z : ℕ) : CoveredAt (120+243*z) := by
  intro P L ceiling fee included inv _ live notFoot below
  have eq₁ : 82+576*(120+243*z)=69202+139968*z := by omega
  rw [eq₁] at live notFoot below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=107) (j:=61) (by decide +kernel)
  have eq₂ : 69202+139968*z=209170+139968*(z-1) := by omega
  rw [eq₂] at live notFoot below ⊢
  exact leaf included inv (f:=⟨209170,139968⟩) (clock:=6) (level:=1)
    (period:=3) (rs:=tickets243_120) (unchanged (Accepted.book243_120) (by decide +kernel))
    (by decide +kernel) (z-1) live notFoot below

theorem ray243_201 (z : ℕ) : CoveredAt (201+243*z) := by
  intro P L ceiling fee included inv _ live notFoot below
  have eq₁ : 82+576*(201+243*z)=115858+139968*z := by omega
  rw [eq₁] at live notFoot below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=30) (j:=141) (by decide +kernel)
  have eq₂ : 115858+139968*z=255826+139968*(z-1) := by omega
  rw [eq₂] at live notFoot below ⊢
  exact leaf included inv (f:=⟨255826,139968⟩) (clock:=6) (level:=1)
    (period:=3) (rs:=tickets243_201) (unchanged (Accepted.book243_201) (by decide +kernel))
    (by decide +kernel) (z-1) live notFoot below

theorem ray243_66 (z : ℕ) : CoveredAt (66+243*z) := by
  intro P L ceiling fee included inv _ live notFoot below
  have eq₁ : 82+576*(66+243*z)=38098+139968*z := by omega
  rw [eq₁] at live notFoot below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=122) (j:=84) (by decide +kernel)
  have eq₂ : 38098+139968*z=178066+139968*(z-1) := by omega
  rw [eq₂] at live notFoot below ⊢
  exact leaf included inv (f:=⟨178066,139968⟩) (clock:=6) (level:=1)
    (period:=3) (rs:=tickets243_66) (unchanged (Accepted.book243_66) (by decide +kernel))
    (by decide +kernel) (z-1) live notFoot below

theorem ray243_147 (z : ℕ) : CoveredAt (147+243*z) := by
  intro P L ceiling fee included inv _ live notFoot below
  have eq₁ : 82+576*(147+243*z)=84754+139968*z := by omega
  rw [eq₁] at live notFoot below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=21) (j:=21) (by decide +kernel)
  have eq₂ : 84754+139968*z=224722+139968*(z-1) := by omega
  rw [eq₂] at live notFoot below ⊢
  exact leaf included inv (f:=⟨224722,139968⟩) (clock:=6) (level:=1)
    (period:=3) (rs:=tickets243_147) (unchanged (Accepted.book243_147) (by decide +kernel))
    (by decide +kernel) (z-1) live notFoot below

theorem ray243_129 (z : ℕ) : CoveredAt (129+243*z) := by
  intro P L ceiling fee included inv _ live notFoot below
  have eq₁ : 82+576*(129+243*z)=74386+139968*z := by omega
  rw [eq₁] at live notFoot below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=39) (j:=96) (by decide +kernel)
  have eq₂ : 74386+139968*z=214354+139968*(z-1) := by omega
  rw [eq₂] at live notFoot below ⊢
  exact leaf included inv (f:=⟨214354,139968⟩) (clock:=6) (level:=1)
    (period:=3) (rs:=tickets243_129) (unchanged (Accepted.book243_129) (by decide +kernel))
    (by decide +kernel) (z-1) live notFoot below

theorem ray243_210 (z : ℕ) : CoveredAt (210+243*z) := by
  intro P L ceiling fee included inv _ live notFoot below
  have eq₁ : 82+576*(210+243*z)=121042+139968*z := by omega
  rw [eq₁] at live notFoot below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=28) (j:=139) (by decide +kernel)
  have eq₂ : 121042+139968*z=261010+139968*(z-1) := by omega
  rw [eq₂] at live notFoot below ⊢
  exact leaf included inv (f:=⟨261010,139968⟩) (clock:=6) (level:=1)
    (period:=3) (rs:=tickets243_210) (unchanged (Accepted.book243_210) (by decide +kernel))
    (by decide +kernel) (z-1) live notFoot below

theorem ray243_168 (z : ℕ) : CoveredAt (168+243*z) := by
  intro P L ceiling fee included inv _ live notFoot below
  have eq₁ : 82+576*(168+243*z)=96850+139968*z := by omega
  rw [eq₁] at live notFoot below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=45) (j:=45) (by decide +kernel)
  have eq₂ : 96850+139968*z=236818+139968*(z-1) := by omega
  rw [eq₂] at live notFoot below ⊢
  exact leaf included inv (f:=⟨236818,139968⟩) (clock:=6) (level:=1)
    (period:=3) (rs:=tickets243_168) (unchanged (Accepted.book243_168) (by decide +kernel))
    (by decide +kernel) (z-1) live notFoot below

theorem ray243_114 (z : ℕ) : CoveredAt (114+243*z) := by
  intro P L ceiling fee included inv _ live notFoot below
  have eq₁ : 82+576*(114+243*z)=65746+139968*z := by omega
  rw [eq₁] at live notFoot below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=28) (j:=28) (by decide +kernel)
  have eq₂ : 65746+139968*z=205714+139968*(z-1) := by omega
  rw [eq₂] at live notFoot below ⊢
  exact leaf included inv (f:=⟨205714,139968⟩) (clock:=6) (level:=1)
    (period:=3) (rs:=tickets243_114) (unchanged (Accepted.book243_114) (by decide +kernel))
    (by decide +kernel) (z-1) live notFoot below


end CollatzConjecture.Row314C420OwnOne
