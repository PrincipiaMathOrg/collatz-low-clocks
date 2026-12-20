import Mathlib.Tactic.Ring

/-!
Bridge family T16 arithmetic (lean-31abfd52d55e), source tcejvan19 n-2e7da98f88.

For B_k = 1590418 + 37748736k and B'_k = 53074 + 1259712k, sixteen shortcut
steps send B_k to B'_k and simultaneously 9B_k - 1 to 9B'_k - 1.  Each arm
has 7 odd and 9 even steps, hence slope 3^7 / 2^16 = 2187 / 65536.
Both buyers are 82 mod 288.  This is the constructible bridge arithmetic
only: prev equality, residuality and any Close/Purchased conclusion remain
explicit gaps (source note), and no callback is discharged.
-/

namespace BridgeFamilyT16

/-- Shortcut Collatz step. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

def B (k : Nat) : Nat := 1590418 + 37748736 * k
def Bp (k : Nat) : Nat := 53074 + 1259712 * k

theorem iterate16_B_affine (k : Nat) : T^[16] (1590418 + 37748736 * k) = 53074 + 1259712 * k := by
  have h1 : T (1590418 + 37748736 * k) = 795209 + 18874368 * k := by
    unfold T; split <;> omega
  have h2 : T (795209 + 18874368 * k) = 1192814 + 28311552 * k := by
    unfold T; split <;> omega
  have h3 : T (1192814 + 28311552 * k) = 596407 + 14155776 * k := by
    unfold T; split <;> omega
  have h4 : T (596407 + 14155776 * k) = 894611 + 21233664 * k := by
    unfold T; split <;> omega
  have h5 : T (894611 + 21233664 * k) = 1341917 + 31850496 * k := by
    unfold T; split <;> omega
  have h6 : T (1341917 + 31850496 * k) = 2012876 + 47775744 * k := by
    unfold T; split <;> omega
  have h7 : T (2012876 + 47775744 * k) = 1006438 + 23887872 * k := by
    unfold T; split <;> omega
  have h8 : T (1006438 + 23887872 * k) = 503219 + 11943936 * k := by
    unfold T; split <;> omega
  have h9 : T (503219 + 11943936 * k) = 754829 + 17915904 * k := by
    unfold T; split <;> omega
  have h10 : T (754829 + 17915904 * k) = 1132244 + 26873856 * k := by
    unfold T; split <;> omega
  have h11 : T (1132244 + 26873856 * k) = 566122 + 13436928 * k := by
    unfold T; split <;> omega
  have h12 : T (566122 + 13436928 * k) = 283061 + 6718464 * k := by
    unfold T; split <;> omega
  have h13 : T (283061 + 6718464 * k) = 424592 + 10077696 * k := by
    unfold T; split <;> omega
  have h14 : T (424592 + 10077696 * k) = 212296 + 5038848 * k := by
    unfold T; split <;> omega
  have h15 : T (212296 + 5038848 * k) = 106148 + 2519424 * k := by
    unfold T; split <;> omega
  have h16 : T (106148 + 2519424 * k) = 53074 + 1259712 * k := by
    unfold T; split <;> omega
  calc T^[16] (1590418 + 37748736 * k) = T^[15] (795209 + 18874368 * k) := by rw [Function.iterate_succ_apply, h1]
    _ = T^[14] (1192814 + 28311552 * k) := by rw [Function.iterate_succ_apply, h2]
    _ = T^[13] (596407 + 14155776 * k) := by rw [Function.iterate_succ_apply, h3]
    _ = T^[12] (894611 + 21233664 * k) := by rw [Function.iterate_succ_apply, h4]
    _ = T^[11] (1341917 + 31850496 * k) := by rw [Function.iterate_succ_apply, h5]
    _ = T^[10] (2012876 + 47775744 * k) := by rw [Function.iterate_succ_apply, h6]
    _ = T^[9] (1006438 + 23887872 * k) := by rw [Function.iterate_succ_apply, h7]
    _ = T^[8] (503219 + 11943936 * k) := by rw [Function.iterate_succ_apply, h8]
    _ = T^[7] (754829 + 17915904 * k) := by rw [Function.iterate_succ_apply, h9]
    _ = T^[6] (1132244 + 26873856 * k) := by rw [Function.iterate_succ_apply, h10]
    _ = T^[5] (566122 + 13436928 * k) := by rw [Function.iterate_succ_apply, h11]
    _ = T^[4] (283061 + 6718464 * k) := by rw [Function.iterate_succ_apply, h12]
    _ = T^[3] (424592 + 10077696 * k) := by rw [Function.iterate_succ_apply, h13]
    _ = T^[2] (212296 + 5038848 * k) := by rw [Function.iterate_succ_apply, h14]
    _ = T^[1] (106148 + 2519424 * k) := by rw [Function.iterate_succ_apply, h15]
    _ = T^[0] (53074 + 1259712 * k) := by rw [Function.iterate_succ_apply, h16]
    _ = 53074 + 1259712 * k := by rfl

theorem iterate16_companion_affine (k : Nat) : T^[16] (14313761 + 339738624 * k) = 477665 + 11337408 * k := by
  have h1 : T (14313761 + 339738624 * k) = 21470642 + 509607936 * k := by
    unfold T; split <;> omega
  have h2 : T (21470642 + 509607936 * k) = 10735321 + 254803968 * k := by
    unfold T; split <;> omega
  have h3 : T (10735321 + 254803968 * k) = 16102982 + 382205952 * k := by
    unfold T; split <;> omega
  have h4 : T (16102982 + 382205952 * k) = 8051491 + 191102976 * k := by
    unfold T; split <;> omega
  have h5 : T (8051491 + 191102976 * k) = 12077237 + 286654464 * k := by
    unfold T; split <;> omega
  have h6 : T (12077237 + 286654464 * k) = 18115856 + 429981696 * k := by
    unfold T; split <;> omega
  have h7 : T (18115856 + 429981696 * k) = 9057928 + 214990848 * k := by
    unfold T; split <;> omega
  have h8 : T (9057928 + 214990848 * k) = 4528964 + 107495424 * k := by
    unfold T; split <;> omega
  have h9 : T (4528964 + 107495424 * k) = 2264482 + 53747712 * k := by
    unfold T; split <;> omega
  have h10 : T (2264482 + 53747712 * k) = 1132241 + 26873856 * k := by
    unfold T; split <;> omega
  have h11 : T (1132241 + 26873856 * k) = 1698362 + 40310784 * k := by
    unfold T; split <;> omega
  have h12 : T (1698362 + 40310784 * k) = 849181 + 20155392 * k := by
    unfold T; split <;> omega
  have h13 : T (849181 + 20155392 * k) = 1273772 + 30233088 * k := by
    unfold T; split <;> omega
  have h14 : T (1273772 + 30233088 * k) = 636886 + 15116544 * k := by
    unfold T; split <;> omega
  have h15 : T (636886 + 15116544 * k) = 318443 + 7558272 * k := by
    unfold T; split <;> omega
  have h16 : T (318443 + 7558272 * k) = 477665 + 11337408 * k := by
    unfold T; split <;> omega
  calc T^[16] (14313761 + 339738624 * k) = T^[15] (21470642 + 509607936 * k) := by rw [Function.iterate_succ_apply, h1]
    _ = T^[14] (10735321 + 254803968 * k) := by rw [Function.iterate_succ_apply, h2]
    _ = T^[13] (16102982 + 382205952 * k) := by rw [Function.iterate_succ_apply, h3]
    _ = T^[12] (8051491 + 191102976 * k) := by rw [Function.iterate_succ_apply, h4]
    _ = T^[11] (12077237 + 286654464 * k) := by rw [Function.iterate_succ_apply, h5]
    _ = T^[10] (18115856 + 429981696 * k) := by rw [Function.iterate_succ_apply, h6]
    _ = T^[9] (9057928 + 214990848 * k) := by rw [Function.iterate_succ_apply, h7]
    _ = T^[8] (4528964 + 107495424 * k) := by rw [Function.iterate_succ_apply, h8]
    _ = T^[7] (2264482 + 53747712 * k) := by rw [Function.iterate_succ_apply, h9]
    _ = T^[6] (1132241 + 26873856 * k) := by rw [Function.iterate_succ_apply, h10]
    _ = T^[5] (1698362 + 40310784 * k) := by rw [Function.iterate_succ_apply, h11]
    _ = T^[4] (849181 + 20155392 * k) := by rw [Function.iterate_succ_apply, h12]
    _ = T^[3] (1273772 + 30233088 * k) := by rw [Function.iterate_succ_apply, h13]
    _ = T^[2] (636886 + 15116544 * k) := by rw [Function.iterate_succ_apply, h14]
    _ = T^[1] (318443 + 7558272 * k) := by rw [Function.iterate_succ_apply, h15]
    _ = T^[0] (477665 + 11337408 * k) := by rw [Function.iterate_succ_apply, h16]
    _ = 477665 + 11337408 * k := by rfl

theorem iterate16_B (k : Nat) : T^[16] (B k) = Bp k :=
  iterate16_B_affine k

theorem iterate16_companion (k : Nat) : T^[16] (9 * B k - 1) = 9 * Bp k - 1 := by
  have h := iterate16_companion_affine k
  have e1 : 9 * B k - 1 = 14313761 + 339738624 * k := by unfold B; omega
  have e2 : 9 * Bp k - 1 = 477665 + 11337408 * k := by unfold Bp; omega
  rw [e1, e2]; exact h

/-- Slope identity: the B' slope is 2187/65536 of the B slope. -/
theorem slope_identity : 65536 * 1259712 = 2187 * 37748736 := by decide

theorem B_mod288 (k : Nat) : B k % 288 = 82 := by unfold B; omega
theorem Bp_mod288 (k : Nat) : Bp k % 288 = 82 := by unfold Bp; omega

theorem B_eq (k : Nat) : B k = 82 + 288 * (5522 + 131072 * k) := by
  unfold B; omega
theorem Bp_eq (k : Nat) : Bp k = 82 + 288 * (184 + 4374 * k) := by
  unfold Bp; omega

theorem Bp_lt_B (k : Nat) : Bp k < B k := by unfold B Bp; omega
theorem Bp_pos (k : Nat) : 0 < Bp k := by unfold Bp; omega

/-- Bridge transfer under an explicitly assumed shortcut-invariant
predicate: the comparison at B_k is equivalent to that at the much
smaller B'_k.  Invariance itself is not proved here. -/
theorem comparison_iff_of_invariant (P : Nat -> Prop)
    (hP : ∀ n, P (T n) ↔ P n) (k : Nat) :
    (P (B k) ↔ P (9 * B k - 1)) ↔ (P (Bp k) ↔ P (9 * Bp k - 1)) := by
  have key : ∀ m n, P (T^[m] n) ↔ P n := by
    intro m
    induction m with
    | zero => intro n; exact Iff.rfl
    | succ m ih =>
      intro n
      rw [Function.iterate_succ_apply]
      exact (ih (T n)).trans (hP n)
  have eB : P (Bp k) ↔ P (B k) := by
    rw [← iterate16_B k]; exact key 16 (B k)
  have eC : P (9 * Bp k - 1) ↔ P (9 * B k - 1) := by
    rw [← iterate16_companion k]; exact key 16 (9 * B k - 1)
  exact Iff.intro (fun h => eB.trans (h.trans eC.symm))
    (fun h => eB.symm.trans (h.trans eC))

#print axioms iterate16_B
#print axioms iterate16_companion
#print axioms comparison_iff_of_invariant

end BridgeFamilyT16
