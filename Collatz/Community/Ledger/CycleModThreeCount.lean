import Mathlib
import Collatz.Community.Ledger.CycleMaxResidue

/-!
# Residues mod 3 of a cycle count the parities of the halving counts

`2^e f(x) = 3x + 1 ≡ 1 (mod 3)` and `2^e ≡ (-1)^e`, so `f x ≡ 2 (mod 3) ↔ e x` odd.
As `f` permutes the cycle `A`: `#{y ∈ A : y ≡ 2 (mod 3)} = #{x ∈ A : e x odd}`.
In particular (with `CycleSingleHalvings`) at least `2K - S` states are `≡ 2 (mod 3)`.
-/

namespace CollatzConjecture.CycleModThreeCount

open Finset

theorem two_pow_mod_three (e : ℕ) : 2 ^ e % 3 = if e % 2 = 0 then 1 else 2 := by
  induction e with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs with h1 h2 h2 <;> omega

theorem image_mod_three {x y e : ℕ} (h : 3 * x + 1 = 2 ^ e * y) :
    y % 3 = 2 ↔ e % 2 = 1 := by
  have hm : (2 ^ e * y) % 3 = 1 := by rw [← h]; omega
  rw [Nat.mul_mod, two_pow_mod_three] at hm
  split_ifs at hm with he
  · constructor
    · intro hy; rw [hy] at hm; omega
    · intro h'; omega
  · constructor
    · intro _; omega
    · intro _
      have : y % 3 < 3 := Nat.mod_lt _ (by norm_num)
      interval_cases hr : y % 3 <;> omega

theorem count_eq {A : Finset ℕ} {f e : ℕ → ℕ} (hA : ∀ x ∈ A, f x ∈ A)
    (injA : Set.InjOn f A) (he : ∀ x ∈ A, 3 * x + 1 = 2 ^ e x * f x) :
    (A.filter (fun y => y % 3 = 2)).card = (A.filter (fun x => e x % 2 = 1)).card := by
  have himg : (A.filter (fun x => e x % 2 = 1)).image f = A.filter (fun y => y % 3 = 2) := by
    ext y
    simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨x, ⟨hx, hex⟩, rfl⟩
      exact ⟨hA x hx, (image_mod_three (he x hx)).2 hex⟩
    · rintro ⟨hy, hy3⟩
      obtain ⟨x, hx, rfl⟩ := CycleMaxResidue.exists_pred hA injA hy
      exact ⟨x, ⟨hx, (image_mod_three (he x hx)).1 hy3⟩, rfl⟩
  rw [← himg, card_image_of_injOn]
  intro a ha b hb hab
  exact injA (mem_filter.1 ha).1 (mem_filter.1 hb).1 hab

end CollatzConjecture.CycleModThreeCount
