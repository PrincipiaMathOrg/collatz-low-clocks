import Mathlib
import Collatz.Community.Ledger.TriplingProfileRowForm
import Collatz.Community.Ledger.TriplingClockTwoNine
import Collatz.Community.Ledger.TriplingChargedClassListTransfer

/-! # Rows closed by a charged class, at every successor list of M9

The four classes `244 mod 288`, `28 mod 288`, `82 mod 288`, `460 mod 576` hold every admitted parent
of the profiles (2;2,4), (2;2,5), (3;1,4), (3;2,5).  So at ANY class list `bl` that carries one of
them, the row of that profile holds for every predicate at the rank
`TriplingChargedClassRank.rank bl`: its parents are never free (`row_224`, `row_225`, `row_314`,
`row_325`).  This is the statement of `TriplingEightProfilesRows.row_314` with the list left free.

`collatz_of_nine`: at any list that contains `TriplingClockTwoNine.marks` and has an accepted
cover (the 38-interval of that list), `ReachesOne n` for all positive `n` follows from the nine
rows of M9, each at the rank of that list.  A row whose class is in the list is discharged by the
lemmas above, so the theorem names, for each list, exactly which rows remain and that the one
other premise is the cover of that list.

`collatz_eightCommon82`, `collatz_threeCharge`: the instances at `M9 ++ [(576,460),(288,82)]` (the list of
`TriplingEightCommonVerified` followed by the class of (3;1,4)) and at
`M9 ++ [(288,82),(288,28),(576,460)]`.  Their covers are hypotheses here; nothing in this file
proves an interval.

`cert_of_sublist`: a cover at a list is a cover at every sublist, so a list without a cover
excludes every list above it. -/

namespace CollatzConjecture.TriplingRow314ChargedLists
open TriplingChargedClassRank TriplingProfileRowForm
open TriplingLowClockTree (NCover)

/-- Every admitted parent of the profile (3;1,4) lies in the class 82 mod 288. -/
theorem parent_314 {u v : ℕ} (ov : Odd v) (adm : (2^1*u)%9=1) (shape : 3^4*u=1+2^3*v) :
    (2^1*u)%288=82 := by
  obtain ⟨k,rfl⟩ := ov
  omega

/-- Every admitted parent of the profile (2;2,4) lies in the class 244 mod 288. -/
theorem parent_224 {u v : ℕ} (ov : Odd v) (adm : (2^2*u)%9=1) (shape : 3^4*u=1+2^2*v) :
    (2^2*u)%288=244 := by
  obtain ⟨k,rfl⟩ := ov
  omega

/-- Every admitted parent of the profile (2;2,5) lies in the class 28 mod 288. -/
theorem parent_225 {u v : ℕ} (ov : Odd v) (adm : (2^2*u)%9=1) (shape : 3^5*u=1+2^2*v) :
    (2^2*u)%288=28 := by
  obtain ⟨k,rfl⟩ := ov
  omega

/-- Every admitted parent of the profile (3;2,5) lies in the class 460 mod 576. -/
theorem parent_325 {u v : ℕ} (ov : Odd v) (adm : (2^2*u)%9=1) (shape : 3^5*u=1+2^3*v) :
    (2^2*u)%576=460 := by
  obtain ⟨k,rfl⟩ := ov
  omega

/-- Conversely, every number of the class 82 mod 288 is an admitted parent of (3;1,4). -/
theorem class_314 {b : ℕ} (h : b%288=82) :
    ∃ u v : ℕ, Odd u ∧ Odd v ∧ b=2^1*u ∧ (2^1*u)%9=1 ∧ 3^4*u=1+2^3*v := by
  refine ⟨b/2,(81*(b/2)-1)/8,?_,?_,?_,?_,?_⟩
  · rw [Nat.odd_iff]; omega
  · rw [Nat.odd_iff]; omega
  · omega
  · omega
  · omega

/-- The row (3;1,4) at every list that carries 82 mod 288, for every predicate. -/
theorem row_314 {bl : List (ℕ × ℕ)} (mem : (288,82) ∈ bl) (P : ℕ → Prop) : Row P bl 1 4 3 :=
  fun _ _ _ ov adm shape free _ => absurd (parent_314 ov adm shape) (free (288,82) mem)

/-- The row (2;2,4) at every list that carries 244 mod 288, for every predicate. -/
theorem row_224 {bl : List (ℕ × ℕ)} (mem : (288,244) ∈ bl) (P : ℕ → Prop) : Row P bl 2 4 2 :=
  fun _ _ _ ov adm shape free _ => absurd (parent_224 ov adm shape) (free (288,244) mem)

/-- The row (2;2,5) at every list that carries 28 mod 288, for every predicate. -/
theorem row_225 {bl : List (ℕ × ℕ)} (mem : (288,28) ∈ bl) (P : ℕ → Prop) : Row P bl 2 5 2 :=
  fun _ _ _ ov adm shape free _ => absurd (parent_225 ov adm shape) (free (288,28) mem)

/-- The row (3;2,5) at every list that carries 460 mod 576, for every predicate. -/
theorem row_325 {bl : List (ℕ × ℕ)} (mem : (576,460) ∈ bl) (P : ℕ → Prop) : Row P bl 2 5 3 :=
  fun _ _ _ ov adm shape free _ => absurd (parent_325 ov adm shape) (free (576,460) mem)

/-- The whole callback row of the profile (3;1,4) at the rank of any list carrying its class. -/
theorem row_314_statement {bl : List (ℕ × ℕ)} (mem : (288,82) ∈ bl) {P : ℕ → Prop} {u v : ℕ}
    (ou : Odd u) (ov : Odd v) (adm : (2^1*u)%9=1) (shape : 3^4*u=1+2^3*v)
    (free : Free bl (2^1*u)) (below : TriplingAgreementBelowWith (rank bl) P (2^1*u)) :
    (P u ↔ P v) :=
  row_314 mem P u v ou ov adm shape free below

theorem moduli : ∀ c ∈ TriplingClockTwoNine.marks, 576 % c.1 = 0 := by decide +kernel

/-- The residue test behind `residues`: `r` is not `1` mod `9`, or in a class of M9, or in the
class of one of the nine profiles left free by M9. -/
def test (r : ℕ) : Bool :=
  decide (r%9 ≠ 1) || TriplingClockTwoNine.marks.any (fun c => r%c.1==c.2) ||
    decide (r%16=14 ∨ r%16=10 ∨ r%32=20 ∨ r%32=28 ∨ r%64=56 ∨ r%16=11 ∨ r%32=22 ∨ r%32=18 ∨
      r%64=12)

theorem table : (List.range 576).all test = true := by decide +kernel

theorem residues {r : ℕ} (hr : r<576) (h9 : r%9=1)
    (hall : ∀ c ∈ TriplingClockTwoNine.marks, r % c.1 ≠ c.2) :
    (r%16=14 ∨ r%16=10 ∨ r%32=20 ∨ r%32=28 ∨ r%64=56 ∨ r%16=11 ∨ r%32=22 ∨ r%32=18 ∨
      r%64=12) := by
  have h := List.all_eq_true.mp table r (List.mem_range.mpr hr)
  unfold test at h
  rcases (Bool.or_eq_true _ _).mp h with h1 | h3
  · rcases (Bool.or_eq_true _ _).mp h1 with h1 | h2
    · exact absurd h9 (of_decide_eq_true h1)
    · obtain ⟨c, hc, e⟩ := List.any_eq_true.mp h2
      have e' : (r%c.1==c.2) = true := e
      exact absurd (beq_iff_eq.mp e') (hall c hc)
  · exact of_decide_eq_true h3

/-- At every list that contains M9, a free admitted parent lies in the class of one of the nine
profiles (2;1,3), (2;1,4), (2;2,4), (2;2,5), (2;3,5), (3;0,3), (3;1,3), (3;1,4), (3;2,5). -/
theorem free_rows {bl : List (ℕ × ℕ)} (sup : ∀ c ∈ TriplingClockTwoNine.marks, c ∈ bl) {b : ℕ}
    (adm : b%9=1) (free : Free bl b) :
    b%16=14 ∨ b%16=10 ∨ b%32=20 ∨ b%32=28 ∨ b%64=56 ∨ b%16=11 ∨ b%32=22 ∨ b%32=18 ∨
      b%64=12 := by
  have hall : ∀ c ∈ TriplingClockTwoNine.marks, b%576 % c.1 ≠ c.2 := by
    intro c hc
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero (moduli c hc))]
    exact free c (sup c hc)
  have m9 : b%576%9 = b%9 := Nat.mod_mod_of_dvd b (by norm_num)
  have fin := residues (r := b%576) (Nat.mod_lt _ (by norm_num)) (by rw [m9]; exact adm) hall
  have m16 : b%576%16 = b%16 := Nat.mod_mod_of_dvd b (by norm_num)
  have m32 : b%576%32 = b%32 := Nat.mod_mod_of_dvd b (by norm_num)
  have m64 : b%576%64 = b%64 := Nat.mod_mod_of_dvd b (by norm_num)
  rw [m16, m32, m64] at fin
  exact fin

/-- At any list that contains M9 and has an accepted cover, the nine rows of M9, each at the rank
of that list with the induction hypothesis below its own parent, give `ReachesOne n` for all
positive `n`. -/
theorem collatz_of_nine {bl : List (ℕ × ℕ)} (sup : ∀ c ∈ TriplingClockTwoNine.marks, c ∈ bl)
    (cert : ∃ t : NCover, gSafe bl 38 38 t 2 1=true)
    (h213 : Row ReachesOne bl 1 3 2)
    (h214 : Row ReachesOne bl 1 4 2)
    (h224 : Row ReachesOne bl 2 4 2)
    (h225 : Row ReachesOne bl 2 5 2)
    (h235 : Row ReachesOne bl 3 5 2)
    (h303 : Row ReachesOne bl 0 3 3)
    (h313 : Row ReachesOne bl 1 3 3)
    (h314 : Row ReachesOne bl 1 4 3)
    (h325 : Row ReachesOne bl 2 5 3)
    (n : ℕ) (pos : 0<n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  obtain ⟨t,ht⟩ := cert
  refine collatz_of ht ?_ n pos
  intro b _ adm free below
  rcases free_rows sup adm free with h|h|h|h|h|h|h|h|h
  · exact callback_two hp (d:=1) (D:=3) (g:=2) rfl h213 (b/2) ((27*(b/2)-1)/4) (by omega) (by rw [Nat.odd_iff]; omega)
      (by rw [Nat.odd_iff]; omega) (by omega) adm free below
  · exact callback_three hp (d:=1) (D:=4) (g:=2) (k:=0) rfl rfl h214 (b/2) ((81*(b/2)-1)/4) (by omega) (by rw [Nat.odd_iff]; omega)
      (by rw [Nat.odd_iff]; omega) (by omega) adm free below
  · exact callback_two hp (d:=2) (D:=4) (g:=2) rfl h224 (b/4) ((81*(b/4)-1)/4) (by omega) (by rw [Nat.odd_iff]; omega)
      (by rw [Nat.odd_iff]; omega) (by omega) adm free below
  · exact callback_three hp (d:=2) (D:=5) (g:=2) (k:=0) rfl rfl h225 (b/4) ((243*(b/4)-1)/4) (by omega) (by rw [Nat.odd_iff]; omega)
      (by rw [Nat.odd_iff]; omega) (by omega) adm free below
  · exact callback_two hp (d:=3) (D:=5) (g:=2) rfl h235 (b/8) ((243*(b/8)-1)/4) (by omega) (by rw [Nat.odd_iff]; omega)
      (by rw [Nat.odd_iff]; omega) (by omega) adm free below
  · exact callback_three hp (d:=0) (D:=3) (g:=3) (k:=1) rfl rfl h303 b ((27*b-1)/8) (by omega) (by rw [Nat.odd_iff]; omega)
      (by rw [Nat.odd_iff]; omega) (by omega) adm free below
  · exact callback_two hp (d:=1) (D:=3) (g:=3) rfl h313 (b/2) ((27*(b/2)-1)/8) (by omega) (by rw [Nat.odd_iff]; omega)
      (by rw [Nat.odd_iff]; omega) (by omega) adm free below
  · exact callback_three hp (d:=1) (D:=4) (g:=3) (k:=1) rfl rfl h314 (b/2) ((81*(b/2)-1)/8) (by omega) (by rw [Nat.odd_iff]; omega)
      (by rw [Nat.odd_iff]; omega) (by omega) adm free below
  · exact callback_three hp (d:=2) (D:=5) (g:=3) (k:=1) rfl rfl h325 (b/4) ((243*(b/4)-1)/8) (by omega) (by rw [Nat.odd_iff]; omega)
      (by rw [Nat.odd_iff]; omega) (by omega) adm free below

/-- The list of `TriplingEightCommonVerified` (M9 with 460 mod 576) followed by 82 mod 288. -/
def eightCommon82 : List (ℕ × ℕ) := TriplingClockTwoNine.marks ++ [(576,460),(288,82)]

/-- M9 with the classes of (3;1,4), (2;2,5) and (3;2,5). -/
def threeCharge : List (ℕ × ℕ) := TriplingClockTwoNine.marks ++ [(288,82),(288,28),(576,460)]

/-- At the list `eightCommon82`: a cover of that list and the seven rows (2;1,3), (2;1,4), (2;2,4),
(2;2,5), (2;3,5), (3;0,3), (3;1,3) give `ReachesOne n` for all positive `n`. -/
theorem collatz_eightCommon82 (cert : ∃ t : NCover, gSafe eightCommon82 38 38 t 2 1=true)
    (h213 : Row ReachesOne eightCommon82 1 3 2)
    (h214 : Row ReachesOne eightCommon82 1 4 2)
    (h224 : Row ReachesOne eightCommon82 2 4 2)
    (h225 : Row ReachesOne eightCommon82 2 5 2)
    (h235 : Row ReachesOne eightCommon82 3 5 2)
    (h303 : Row ReachesOne eightCommon82 0 3 3)
    (h313 : Row ReachesOne eightCommon82 1 3 3)
    (n : ℕ) (pos : 0<n) : ReachesOne n :=
  collatz_of_nine (fun _ hc => List.mem_append_left _ hc) cert h213 h214 h224 h225 h235 h303 h313
    (row_314 (List.mem_append_right _ (by decide)) _)
    (row_325 (List.mem_append_right _ (by decide)) _) n pos

/-- At the list `threeCharge`: a cover of that list and the six rows (2;1,3), (2;1,4), (2;2,4),
(2;3,5), (3;0,3), (3;1,3) give `ReachesOne n` for all positive `n`. -/
theorem collatz_threeCharge (cert : ∃ t : NCover, gSafe threeCharge 38 38 t 2 1=true)
    (h213 : Row ReachesOne threeCharge 1 3 2)
    (h214 : Row ReachesOne threeCharge 1 4 2)
    (h224 : Row ReachesOne threeCharge 2 4 2)
    (h235 : Row ReachesOne threeCharge 3 5 2)
    (h303 : Row ReachesOne threeCharge 0 3 3)
    (h313 : Row ReachesOne threeCharge 1 3 3)
    (n : ℕ) (pos : 0<n) : ReachesOne n :=
  collatz_of_nine (fun _ hc => List.mem_append_left _ hc) cert h213 h214 h224
    (row_225 (List.mem_append_right _ (by decide)) _) h235 h303 h313
    (row_314 (List.mem_append_right _ (by decide)) _)
    (row_325 (List.mem_append_right _ (by decide)) _) n pos

/-- A cover at a list is a cover at every sublist with reduced residues. -/
theorem cert_of_sublist {bl bl' : List (ℕ × ℕ)} (red : ∀ c ∈ bl, c.2 < c.1)
    (sub : ∀ c ∈ bl, c ∈ bl') (cert : ∃ t : NCover, gSafe bl' 38 38 t 2 1=true) :
    ∃ t : NCover, gSafe bl 38 38 t 2 1=true := by
  obtain ⟨t,ht⟩ := cert
  exact ⟨t,TriplingChargedClassListTransfer.gSafe_of_coarsens
    (fun c hc => ⟨c,sub c hc,dvd_refl _,Nat.mod_eq_of_lt (red c hc)⟩) t 2 1 ht⟩

/-- A cover at `threeCharge` gives a cover at `eightCommon82`: the three-charge interval is at least as
hard as the one of `eightCommon82`. -/
theorem eightCommon82_of_threeCharge (cert : ∃ t : NCover, gSafe threeCharge 38 38 t 2 1=true) :
    ∃ t : NCover, gSafe eightCommon82 38 38 t 2 1=true :=
  cert_of_sublist (by decide +kernel) (by decide +kernel) cert

#print axioms row_314
#print axioms row_224
#print axioms row_225
#print axioms row_325
#print axioms row_314_statement
#print axioms class_314
#print axioms free_rows
#print axioms collatz_of_nine
#print axioms collatz_eightCommon82
#print axioms collatz_threeCharge
#print axioms cert_of_sublist
#print axioms eightCommon82_of_threeCharge

end CollatzConjecture.TriplingRow314ChargedLists
