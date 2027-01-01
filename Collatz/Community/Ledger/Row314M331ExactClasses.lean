import Collatz.Community.Ledger.Row314M331PaidClasses
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.LinearCombination

namespace CollatzConjecture.Row314M331ExactClasses
open Row314M331TritDispatch (Realizes terminal)
open Row314M331PaidClasses (Address)
open Row314M331PairedWords (words)

private theorem difference {xs : List (ℕ×ℕ)} {d e c f : ℕ}
    (lhs : Realizes xs d c) (rhs : Realizes xs e f) :
    ((3:ℤ)^19)^xs.length*(↑d-↑e) = ((2:ℤ)^30)^xs.length*(↑c-↑f) := by
  induction xs generalizing d e with
  | nil =>
    change d=c at lhs
    change e=f at rhs
    simp [lhs,rhs]
  | cons w tail ih =>
    obtain ⟨a,b⟩ := w
    obtain ⟨i,rfl,p⟩ := lhs
    obtain ⟨j,rfl,q⟩ := rhs
    have eq := ih p q
    push_cast at eq ⊢
    rw [List.length_cons, pow_succ, pow_succ]
    linear_combination (2:ℤ)^30 * eq

/-- A fixed word and final tariff admit only one residue at this precision. -/
theorem same_residue {xs : List (ℕ×ℕ)} {s t : ℕ} (hs : Address xs s) (ht : Address xs t) :
    s ≡ t [MOD 3^(19*xs.length+37)] := by
  let u := 2^(30*xs.length+78)
  have cop : Nat.Coprime (3^(19*xs.length+37)) u :=
    ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
  apply Nat.ModEq.cancel_left_of_coprime (c:=u) cop
  rw [Nat.modEq_iff_dvd]
  obtain ⟨v,d,rfl,p⟩ := hs
  obtain ⟨w,e,rfl,q⟩ := ht
  have eq := difference q p
  refine ⟨(2:ℤ)^30*((e:ℤ)-d), ?_⟩
  change ((3:ℤ)^19)^((terminal::xs).length) *
      (↑(Row314M331ReturnLicence.donor e)-↑(Row314M331ReturnLicence.donor d)) =
      ((2:ℤ)^30)^((terminal::xs).length) *
      (↑(Row314M331PairedWords.connector w)-↑(Row314M331PairedWords.connector v)) at eq
  simp only [List.length_cons, pow_succ, Row314M331ReturnLicence.donor,
    Row314M331PairedWords.connector, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at eq
  dsimp [u]
  rw [pow_add (2:ℤ), pow_mul, pow_add (3:ℤ),pow_mul]
  linear_combination -27 * eq

/-- The accepted parameters for this word are exactly the full congruence class. -/
theorem exact_class (xs : List (ℕ×ℕ)) (ok : ∀ w ∈ xs, w ∈ words) :
    ∃ r < 3^(19*xs.length+37), ∀ s, Address xs s ↔ s % (3^(19*xs.length+37)) = r := by
  obtain ⟨r,hr,full⟩ := Row314M331PaidClasses.full_class xs ok
  have base : Address xs r := by simpa using full 0
  refine ⟨r,hr,?_⟩
  intro s
  constructor
  · intro hs
    have a := (same_residue hs base)
    change s % _ = r % _ at a
    simpa [Nat.mod_eq_of_lt hr] using a
  · intro residue
    have eq := Nat.mod_add_div s (3^(19*xs.length+37))
    rw [residue] at eq
    rw [←eq]
    exact full _

end CollatzConjecture.Row314M331ExactClasses
