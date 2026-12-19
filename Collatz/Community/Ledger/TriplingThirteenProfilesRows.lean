import Mathlib
import Collatz.Community.Ledger.TriplingThirteenProfilesTree
import Collatz.Community.Ledger.TriplingProfileRowForm

/-! # The 13 open rows at the rank of `TriplingThirteenProfilesTree`

`free_rows`: an admitted parent that avoids the 37 classes of `TriplingThirteenProfilesTree.banned`
lies in the class of one of 13 profiles `(g; d, D)`.

`row_314`, `row_257`, `row_258`, `row_268`, `row_269`: the cofactor rows of the five profiles
charged in `TriplingThirteenProfilesTree` hold at this rank for every predicate, because their
parents are never free; `row_314_statement` spells the first one out.

`collatz_of_rows`: the 13 remaining rows in cofactor form (`TriplingProfileRowForm.Row`), each
with the induction hypothesis below the rank of its own parent, give `ReachesOne n` for all
positive `n`. -/

namespace CollatzConjecture.TriplingThirteenProfilesRows
open TriplingChargedClassRank TriplingProfileRowForm
open TriplingAffineRoute TriplingTowerForkRoute
open TriplingThirteenProfilesTree (banned)

/-- The classes of `banned` with a power of two as modulus that are used below. -/
def twoClasses : List (ℕ × ℕ) :=
  [(4,1),(128,0),(16,3),(32,6),(32,2),(64,4),(64,44),(128,88),(128,72),(256,144),(256,48),(512,96),(512,32),(1024,64),(1024,704),(1024,192),(1024,576),(512,352),(512,288),(256,16),(256,176),(128,8),(32,18),(256,224),(256,160),(512,320),(512,448)]

theorem twoClasses_banned : ∀ c ∈ twoClasses, 1024 % c.1 = 0 ∧ c ∈ banned := by decide +kernel

/-- The residue test behind `residues`: `r` is `7` mod `8`, or in a class of `twoClasses`, or in
the class of one of the 13 profiles. -/
def test (r : ℕ) : Bool :=
  decide (r%8=7) || twoClasses.any (fun c => r%c.1==c.2) ||
    decide (r%16=14 ∨ r%16=10 ∨ r%32=20 ∨ r%32=28 ∨ r%64=56 ∨ r%64=40 ∨
     r%128=80 ∨ r%128=112 ∨ r%16=11 ∨ r%32=22 ∨
     r%64=36 ∨ r%64=12 ∨ r%128=24)

theorem table : (List.range 1024).all test = true := by decide +kernel

theorem residues {r : ℕ} (hr : r<1024) (h8 : r%8 ≠ 7) (hall : ∀ c ∈ twoClasses, r % c.1 ≠ c.2) :
    r%16=14 ∨ r%16=10 ∨ r%32=20 ∨ r%32=28 ∨ r%64=56 ∨ r%64=40 ∨
     r%128=80 ∨ r%128=112 ∨ r%16=11 ∨ r%32=22 ∨
     r%64=36 ∨ r%64=12 ∨ r%128=24 := by
  have h := List.all_eq_true.mp table r (List.mem_range.mpr hr)
  unfold test at h
  rcases (Bool.or_eq_true _ _).mp h with h1 | h3
  · rcases (Bool.or_eq_true _ _).mp h1 with h1 | h2
    · exact absurd (of_decide_eq_true h1) h8
    · obtain ⟨c, hc, e⟩ := List.any_eq_true.mp h2
      have e' : (r%c.1==c.2) = true := e
      exact absurd (beq_iff_eq.mp e') (hall c hc)
  · exact of_decide_eq_true h3

/-- Every free admitted parent lies in the class of one of the 13 profiles
(2;1,3), (2;1,4), (2;2,4), (2;2,5), (2;3,5), (2;3,6), (2;4,6), (2;4,7), (3;0,3), (3;1,3), (3;2,4), (3;2,5), (3;3,5). -/
theorem free_rows {b : ℕ} (adm : b%9=1) (free : Free banned b) :
    b%16=14 ∨ b%16=10 ∨ b%32=20 ∨ b%32=28 ∨ b%64=56 ∨ b%64=40 ∨
    b%128=80 ∨ b%128=112 ∨ b%16=11 ∨ b%32=22 ∨
    b%64=36 ∨ b%64=12 ∨ b%128=24 := by
  have h72 : b%72 ≠ 55 := free (72,55) (by decide +kernel)
  have h8 : b%1024%8 ≠ 7 := by omega
  have hall : ∀ c ∈ twoClasses, b%1024 % c.1 ≠ c.2 := by
    intro c hc
    obtain ⟨dv, mem⟩ := twoClasses_banned c hc
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero dv)]
    exact free c mem
  have fin := residues (Nat.mod_lt b (by norm_num : 0<1024)) h8 hall
  have m16 : b%1024%16 = b%16 := Nat.mod_mod_of_dvd b (by norm_num)
  have m32 : b%1024%32 = b%32 := Nat.mod_mod_of_dvd b (by norm_num)
  have m64 : b%1024%64 = b%64 := Nat.mod_mod_of_dvd b (by norm_num)
  have m128 : b%1024%128 = b%128 := Nat.mod_mod_of_dvd b (by norm_num)
  rw [m16, m32, m64, m128] at fin
  exact fin

theorem mem_314 : ((32,18) : ℕ × ℕ) ∈ banned := List.mem_append_right _ (by decide)

theorem not_free_314 {u v : ℕ} (ov : Odd v) (shape : 3^4*u=1+2^3*v) : ¬Free banned (2^1*u) := by
  intro free
  have h : (2^1*u)%32 ≠ 18 := free (32,18) mem_314
  obtain ⟨k,rfl⟩ := ov
  omega

/-- The row of the profile (3;1,4) at this rank, for every predicate: its parents are charged. -/
theorem row_314 (P : ℕ → Prop) : Row P banned 1 4 3 :=
  fun _ _ _ ov _ shape free _ => absurd free (not_free_314 ov shape)

theorem mem_257 : ((256,224) : ℕ × ℕ) ∈ banned := List.mem_append_right _ (by decide)

theorem not_free_257 {u v : ℕ} (ov : Odd v) (shape : 3^7*u=1+2^2*v) : ¬Free banned (2^5*u) := by
  intro free
  have h : (2^5*u)%256 ≠ 224 := free (256,224) mem_257
  obtain ⟨k,rfl⟩ := ov
  omega

/-- The row of the profile (2;5,7) at this rank, for every predicate: its parents are charged. -/
theorem row_257 (P : ℕ → Prop) : Row P banned 5 7 2 :=
  fun _ _ _ ov _ shape free _ => absurd free (not_free_257 ov shape)

theorem mem_258 : ((256,160) : ℕ × ℕ) ∈ banned := List.mem_append_right _ (by decide)

theorem not_free_258 {u v : ℕ} (ov : Odd v) (shape : 3^8*u=1+2^2*v) : ¬Free banned (2^5*u) := by
  intro free
  have h : (2^5*u)%256 ≠ 160 := free (256,160) mem_258
  obtain ⟨k,rfl⟩ := ov
  omega

/-- The row of the profile (2;5,8) at this rank, for every predicate: its parents are charged. -/
theorem row_258 (P : ℕ → Prop) : Row P banned 5 8 2 :=
  fun _ _ _ ov _ shape free _ => absurd free (not_free_258 ov shape)

theorem mem_268 : ((512,320) : ℕ × ℕ) ∈ banned := List.mem_append_right _ (by decide)

theorem not_free_268 {u v : ℕ} (ov : Odd v) (shape : 3^8*u=1+2^2*v) : ¬Free banned (2^6*u) := by
  intro free
  have h : (2^6*u)%512 ≠ 320 := free (512,320) mem_268
  obtain ⟨k,rfl⟩ := ov
  omega

/-- The row of the profile (2;6,8) at this rank, for every predicate: its parents are charged. -/
theorem row_268 (P : ℕ → Prop) : Row P banned 6 8 2 :=
  fun _ _ _ ov _ shape free _ => absurd free (not_free_268 ov shape)

theorem mem_269 : ((512,448) : ℕ × ℕ) ∈ banned := List.mem_append_right _ (by decide)

theorem not_free_269 {u v : ℕ} (ov : Odd v) (shape : 3^9*u=1+2^2*v) : ¬Free banned (2^6*u) := by
  intro free
  have h : (2^6*u)%512 ≠ 448 := free (512,448) mem_269
  obtain ⟨k,rfl⟩ := ov
  omega

/-- The row of the profile (2;6,9) at this rank, for every predicate: its parents are charged. -/
theorem row_269 (P : ℕ → Prop) : Row P banned 6 9 2 :=
  fun _ _ _ ov _ shape free _ => absurd free (not_free_269 ov shape)

/-- The whole callback row of the profile (3;1,4) at the one rank `rank banned`. -/
theorem row_314_statement {P : ℕ → Prop} {u v : ℕ} (ou : Odd u) (ov : Odd v)
    (adm : (2^1*u)%9=1) (shape : 3^4*u=1+2^3*v) (free : Free banned (2^1*u))
    (below : TriplingAgreementBelowWith (rank banned) P (2^1*u)) : (P u ↔ P v) :=
  row_314 P u v ou ov adm shape free below

/-- The whole conjecture from the 13 open rows in cofactor form, each at the one rank
`rank banned` with the induction hypothesis below the rank of its own parent. -/
theorem collatz_of_rows
    (h213 : Row ReachesOne banned 1 3 2)
    (h214 : Row ReachesOne banned 1 4 2)
    (h224 : Row ReachesOne banned 2 4 2)
    (h225 : Row ReachesOne banned 2 5 2)
    (h235 : Row ReachesOne banned 3 5 2)
    (h236 : Row ReachesOne banned 3 6 2)
    (h246 : Row ReachesOne banned 4 6 2)
    (h247 : Row ReachesOne banned 4 7 2)
    (h303 : Row ReachesOne banned 0 3 3)
    (h313 : Row ReachesOne banned 1 3 3)
    (h324 : Row ReachesOne banned 2 4 3)
    (h325 : Row ReachesOne banned 2 5 3)
    (h335 : Row ReachesOne banned 3 5 3)
    (n : ℕ) (pos : 0<n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  refine TriplingThirteenProfilesTree.collatz ?_ n pos
  intro b _ adm free below
  rcases free_rows adm free with h|h|h|h|h|h|h|h|h|h|h|h|h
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
  · exact callback_three hp (d:=3) (D:=6) (g:=2) (k:=0) rfl rfl h236 (b/8) ((729*(b/8)-1)/4) (by omega) (by rw [Nat.odd_iff]; omega)
      (by rw [Nat.odd_iff]; omega) (by omega) adm free below
  · exact callback_two hp (d:=4) (D:=6) (g:=2) rfl h246 (b/16) ((729*(b/16)-1)/4) (by omega) (by rw [Nat.odd_iff]; omega)
      (by rw [Nat.odd_iff]; omega) (by omega) adm free below
  · exact callback_three hp (d:=4) (D:=7) (g:=2) (k:=0) rfl rfl h247 (b/16) ((2187*(b/16)-1)/4) (by omega) (by rw [Nat.odd_iff]; omega)
      (by rw [Nat.odd_iff]; omega) (by omega) adm free below
  · exact callback_three hp (d:=0) (D:=3) (g:=3) (k:=1) rfl rfl h303 b ((27*b-1)/8) (by omega) (by rw [Nat.odd_iff]; omega)
      (by rw [Nat.odd_iff]; omega) (by omega) adm free below
  · exact callback_two hp (d:=1) (D:=3) (g:=3) rfl h313 (b/2) ((27*(b/2)-1)/8) (by omega) (by rw [Nat.odd_iff]; omega)
      (by rw [Nat.odd_iff]; omega) (by omega) adm free below
  · exact callback_two hp (d:=2) (D:=4) (g:=3) rfl h324 (b/4) ((81*(b/4)-1)/8) (by omega) (by rw [Nat.odd_iff]; omega)
      (by rw [Nat.odd_iff]; omega) (by omega) adm free below
  · exact callback_three hp (d:=2) (D:=5) (g:=3) (k:=1) rfl rfl h325 (b/4) ((243*(b/4)-1)/8) (by omega) (by rw [Nat.odd_iff]; omega)
      (by rw [Nat.odd_iff]; omega) (by omega) adm free below
  · exact callback_two hp (d:=3) (D:=5) (g:=3) rfl h335 (b/8) ((243*(b/8)-1)/8) (by omega) (by rw [Nat.odd_iff]; omega)
      (by rw [Nat.odd_iff]; omega) (by omega) adm free below

#print axioms free_rows
#print axioms collatz_of_rows
#print axioms row_314_statement

end CollatzConjecture.TriplingThirteenProfilesRows
