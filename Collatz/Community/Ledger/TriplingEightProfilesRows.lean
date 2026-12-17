import Mathlib
import Collatz.Community.Ledger.TriplingEightProfilesTree
import Collatz.Community.Ledger.TriplingProfileRowForm

/-! # The 8 open rows at the rank of `TriplingEightProfilesTree`

`free_rows`: an admitted parent that avoids the 11 classes of `TriplingEightProfilesTree.banned` lies in the
class of one of the 8 profiles (2;1,3), (2;1,4), (2;2,4), (2;2,5), (2;3,5), (3;0,3), (3;1,3), (3;2,5).

`row_*`: the cofactor rows of the profiles (3;1,4), (2;3,6), (2;4,6), (2;4,7), (3;2,4), (3;3,5), (2;5,7), (2;5,8), (2;6,8), (2;6,9)
hold at this rank for every predicate, because their parents are never free.

`collatz_of_rows`: the 8 remaining rows in cofactor form (`TriplingProfileRowForm.Row`), each
with the induction hypothesis below the rank of its own parent, give `ReachesOne n` for all
positive `n`. -/

namespace CollatzConjecture.TriplingEightProfilesRows
open TriplingChargedClassRank TriplingProfileRowForm
open TriplingAffineRoute TriplingTowerForkRoute
open TriplingEightProfilesTree (banned)

theorem moduli : ∀ c ∈ banned, 576 % c.1 = 0 := by decide +kernel

/-- The residue test behind `residues`: `r` is not `1` mod `9`, or in a class of `banned`, or in
the class of one of the open profiles. -/
def test (r : ℕ) : Bool :=
  decide (r%9 ≠ 1) || banned.any (fun c => r%c.1==c.2) ||
    decide (r%16=14 ∨ r%16=10 ∨ r%32=20 ∨ r%32=28 ∨ r%64=56 ∨ r%16=11 ∨ r%32=22 ∨ r%64=12)

theorem table : (List.range 576).all test = true := by decide +kernel

theorem residues {r : ℕ} (hr : r<576) (h9 : r%9=1) (hall : ∀ c ∈ banned, r % c.1 ≠ c.2) :
    (r%16=14 ∨ r%16=10 ∨ r%32=20 ∨ r%32=28 ∨ r%64=56 ∨ r%16=11 ∨ r%32=22 ∨ r%64=12) := by
  have h := List.all_eq_true.mp table r (List.mem_range.mpr hr)
  unfold test at h
  rcases (Bool.or_eq_true _ _).mp h with h1 | h3
  · rcases (Bool.or_eq_true _ _).mp h1 with h1 | h2
    · exact absurd h9 (of_decide_eq_true h1)
    · obtain ⟨c, hc, e⟩ := List.any_eq_true.mp h2
      have e' : (r%c.1==c.2) = true := e
      exact absurd (beq_iff_eq.mp e') (hall c hc)
  · exact of_decide_eq_true h3

/-- Every free admitted parent lies in the class of one of the 8 open profiles. -/
theorem free_rows {b : ℕ} (adm : b%9=1) (free : Free banned b) :
    b%16=14 ∨ b%16=10 ∨ b%32=20 ∨ b%32=28 ∨ b%64=56 ∨ b%16=11 ∨ b%32=22 ∨ b%64=12 := by
  have hall : ∀ c ∈ banned, b%576 % c.1 ≠ c.2 := by
    intro c hc
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero (moduli c hc))]
    exact free c hc
  have m9 : b%576%9 = b%9 := Nat.mod_mod_of_dvd b (by norm_num)
  have fin := residues (r := b%576) (Nat.mod_lt _ (by norm_num)) (by rw [m9]; exact adm) hall
  have m16 : b%576%16 = b%16 := Nat.mod_mod_of_dvd b (by norm_num)
  have m32 : b%576%32 = b%32 := Nat.mod_mod_of_dvd b (by norm_num)
  have m64 : b%576%64 = b%64 := Nat.mod_mod_of_dvd b (by norm_num)
  rw [m16, m32, m64] at fin
  exact fin

theorem not_free_314 {u v : ℕ} (ov : Odd v) (adm : (2^1*u)%9=1) (shape : 3^4*u=1+2^3*v) :
    ¬Free banned (2^1*u) := by
  intro free
  have h : (2^1*u)%288 ≠ 82 := free (288,82) (by decide)
  obtain ⟨k,rfl⟩ := ov
  omega

/-- The row of the profile (3;1,4) at this rank, for every predicate: its parents are charged. -/
theorem row_314 (P : ℕ → Prop) : Row P banned 1 4 3 :=
  fun _ _ _ ov adm shape free _ => absurd free (not_free_314 ov adm shape)

theorem not_free_236 {u v : ℕ} (ov : Odd v) (adm : (2^3*u)%9=1) (shape : 3^6*u=1+2^2*v) :
    ¬Free banned (2^3*u) := by
  intro free
  have h : (2^3*u)%288 ≠ 136 := free (288,136) (by decide)
  obtain ⟨k,rfl⟩ := ov
  omega

/-- The row of the profile (2;3,6) at this rank, for every predicate: its parents are charged. -/
theorem row_236 (P : ℕ → Prop) : Row P banned 3 6 2 :=
  fun _ _ _ ov adm shape free _ => absurd free (not_free_236 ov adm shape)

theorem not_free_246 {u v : ℕ} (ov : Odd v) (adm : (2^4*u)%9=1) (shape : 3^6*u=1+2^2*v) :
    ¬Free banned (2^4*u) := by
  intro free
  have h : (2^4*u)%144 ≠ 64 := free (144,64) (by decide)
  obtain ⟨k,rfl⟩ := ov
  omega

/-- The row of the profile (2;4,6) at this rank, for every predicate: its parents are charged. -/
theorem row_246 (P : ℕ → Prop) : Row P banned 4 6 2 :=
  fun _ _ _ ov adm shape free _ => absurd free (not_free_246 ov adm shape)

theorem not_free_247 {u v : ℕ} (ov : Odd v) (adm : (2^4*u)%9=1) (shape : 3^7*u=1+2^2*v) :
    ¬Free banned (2^4*u) := by
  intro free
  have h : (2^4*u)%144 ≠ 64 := free (144,64) (by decide)
  obtain ⟨k,rfl⟩ := ov
  omega

/-- The row of the profile (2;4,7) at this rank, for every predicate: its parents are charged. -/
theorem row_247 (P : ℕ → Prop) : Row P banned 4 7 2 :=
  fun _ _ _ ov adm shape free _ => absurd free (not_free_247 ov adm shape)

theorem not_free_324 {u v : ℕ} (ov : Odd v) (adm : (2^2*u)%9=1) (shape : 3^4*u=1+2^3*v) :
    ¬Free banned (2^2*u) := by
  intro free
  have h : (2^2*u)%288 ≠ 100 := free (288,100) (by decide)
  obtain ⟨k,rfl⟩ := ov
  omega

/-- The row of the profile (3;2,4) at this rank, for every predicate: its parents are charged. -/
theorem row_324 (P : ℕ → Prop) : Row P banned 2 4 3 :=
  fun _ _ _ ov adm shape free _ => absurd free (not_free_324 ov adm shape)

theorem not_free_335 {u v : ℕ} (ov : Odd v) (adm : (2^3*u)%9=1) (shape : 3^5*u=1+2^3*v) :
    ¬Free banned (2^3*u) := by
  intro free
  have h : (2^3*u)%576 ≠ 280 := free (576,280) (by decide)
  obtain ⟨k,rfl⟩ := ov
  omega

/-- The row of the profile (3;3,5) at this rank, for every predicate: its parents are charged. -/
theorem row_335 (P : ℕ → Prop) : Row P banned 3 5 3 :=
  fun _ _ _ ov adm shape free _ => absurd free (not_free_335 ov adm shape)

theorem not_free_257 {u v : ℕ} (ov : Odd v) (adm : (2^5*u)%9=1) (shape : 3^7*u=1+2^2*v) :
    ¬Free banned (2^5*u) := by
  intro free
  have h : (2^5*u)%144 ≠ 64 := free (144,64) (by decide)
  obtain ⟨k,rfl⟩ := ov
  omega

/-- The row of the profile (2;5,7) at this rank, for every predicate: its parents are charged. -/
theorem row_257 (P : ℕ → Prop) : Row P banned 5 7 2 :=
  fun _ _ _ ov adm shape free _ => absurd free (not_free_257 ov adm shape)

theorem not_free_258 {u v : ℕ} (ov : Odd v) (adm : (2^5*u)%9=1) (shape : 3^8*u=1+2^2*v) :
    ¬Free banned (2^5*u) := by
  intro free
  have h : (2^5*u)%144 ≠ 64 := free (144,64) (by decide)
  obtain ⟨k,rfl⟩ := ov
  omega

/-- The row of the profile (2;5,8) at this rank, for every predicate: its parents are charged. -/
theorem row_258 (P : ℕ → Prop) : Row P banned 5 8 2 :=
  fun _ _ _ ov adm shape free _ => absurd free (not_free_258 ov adm shape)

theorem not_free_268 {u v : ℕ} (ov : Odd v) (adm : (2^6*u)%9=1) (shape : 3^8*u=1+2^2*v) :
    ¬Free banned (2^6*u) := by
  intro free
  have h : (2^6*u)%144 ≠ 64 := free (144,64) (by decide)
  obtain ⟨k,rfl⟩ := ov
  omega

/-- The row of the profile (2;6,8) at this rank, for every predicate: its parents are charged. -/
theorem row_268 (P : ℕ → Prop) : Row P banned 6 8 2 :=
  fun _ _ _ ov adm shape free _ => absurd free (not_free_268 ov adm shape)

theorem not_free_269 {u v : ℕ} (ov : Odd v) (adm : (2^6*u)%9=1) (shape : 3^9*u=1+2^2*v) :
    ¬Free banned (2^6*u) := by
  intro free
  have h : (2^6*u)%144 ≠ 64 := free (144,64) (by decide)
  obtain ⟨k,rfl⟩ := ov
  omega

/-- The row of the profile (2;6,9) at this rank, for every predicate: its parents are charged. -/
theorem row_269 (P : ℕ → Prop) : Row P banned 6 9 2 :=
  fun _ _ _ ov adm shape free _ => absurd free (not_free_269 ov adm shape)

/-- The whole callback row of the profile (3;1,4) at the one rank `rank banned`. -/
theorem row_314_statement {P : ℕ → Prop} {u v : ℕ} (ou : Odd u) (ov : Odd v)
    (adm : (2^1*u)%9=1) (shape : 3^4*u=1+2^3*v) (free : Free banned (2^1*u))
    (below : TriplingAgreementBelowWith (rank banned) P (2^1*u)) : (P u ↔ P v) :=
  row_314 P u v ou ov adm shape free below

/-- The whole conjecture from the 8 open rows in cofactor form, each at the one rank
`rank banned` with the induction hypothesis below the rank of its own parent. -/
theorem collatz_of_rows
    (h213 : Row ReachesOne banned 1 3 2)
    (h214 : Row ReachesOne banned 1 4 2)
    (h224 : Row ReachesOne banned 2 4 2)
    (h225 : Row ReachesOne banned 2 5 2)
    (h235 : Row ReachesOne banned 3 5 2)
    (h303 : Row ReachesOne banned 0 3 3)
    (h313 : Row ReachesOne banned 1 3 3)
    (h325 : Row ReachesOne banned 2 5 3)
    (n : ℕ) (pos : 0<n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  refine TriplingEightProfilesTree.collatz ?_ n pos
  intro b _ adm free below
  rcases free_rows adm free with h|h|h|h|h|h|h|h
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
  · exact callback_three hp (d:=2) (D:=5) (g:=3) (k:=1) rfl rfl h325 (b/4) ((243*(b/4)-1)/8) (by omega) (by rw [Nat.odd_iff]; omega)
      (by rw [Nat.odd_iff]; omega) (by omega) adm free below

#print axioms free_rows
#print axioms row_314
#print axioms row_236
#print axioms row_246
#print axioms row_247
#print axioms row_324
#print axioms row_335
#print axioms row_257
#print axioms row_258
#print axioms row_268
#print axioms row_269
#print axioms collatz_of_rows
#print axioms row_314_statement

end CollatzConjecture.TriplingEightProfilesRows
