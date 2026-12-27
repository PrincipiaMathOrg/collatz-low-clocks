/- Donor fiber emptiness, part lean-893491bb176d.  Core Lean only (no Mathlib).
   F_N(u) <= J  iff  Cheap N J (u % 3^(N+1)), where a block is E^e O:
   r |-> (2^(e+1) * r - 1) / 3, reduced mod 3^(remaining+1), unit at each step.
   Finite certificate only; this does not prove Collatz. -/
namespace DonorFiber

/-- Residue after one `E^e O` block, with `n` blocks still remaining. -/
def stepRes (n r e : Nat) : Nat := ((2 ^ (e + 1) * r - 1) / 3) % 3 ^ (n + 1)

/-- `Cheap n J r`: some word of `n` blocks, total `e <= J`, starting at
    residue `r` (mod `3^(n+1)`), every intermediate/final residue a unit.
    This is exactly `F_n(r) <= J` unfolded (min over words). -/
def Cheap : Nat -> Nat -> Nat -> Prop
  | 0, _, r => r % 3 ≠ 0
  | n + 1, J, r =>
      r % 3 ≠ 0 ∧ ∃ e, e ≤ J ∧ (2 ^ (e + 1) * r - 1) % 3 = 0 ∧
        Cheap n (J - e) (stepRes n r e)

/-- Executable mirror of `Cheap`: recursion over the word tree.
    No deduplication is needed at these parameters (frontier <= 27). -/
def cheapB : Nat -> Nat -> Nat -> Bool
  | 0, _, r => r % 3 != 0
  | n + 1, J, r =>
      (r % 3 != 0) && (List.range (J + 1)).any fun e =>
        ((2 ^ (e + 1) * r - 1) % 3 == 0) && cheapB n (J - e) (stepRes n r e)

theorem cheapB_eq_true_iff : ∀ n J r, cheapB n J r = true ↔ Cheap n J r
  | 0, _, r => by simp [cheapB, Cheap]
  | n + 1, J, r => by
      simp only [cheapB, Cheap, Bool.and_eq_true, bne_iff_ne, ne_eq,
        List.any_eq_true, List.mem_range, beq_iff_eq]
      constructor
      · rintro ⟨hr, e, he, hdiv, hrec⟩
        exact ⟨hr, e, Nat.lt_succ_iff.mp he, hdiv,
          (cheapB_eq_true_iff n (J - e) (stepRes n r e)).mp hrec⟩
      · rintro ⟨hr, e, he, hdiv, hrec⟩
        exact ⟨hr, e, Nat.lt_succ_of_le he, hdiv,
          (cheapB_eq_true_iff n (J - e) (stepRes n r e)).mpr hrec⟩

/-- The three values of `z = 9x + 8 (mod 3^18)` on the donor fiber
    `x = 1005904 + t * 3^15`: none is cheap at `J = 11`
    (in fact `F_17(z) = 13, 12, 12` respectively). -/
theorem donor_z_three_not_cheapB :
    cheapB 17 11 9053144 = false ∧
    cheapB 17 11 138193307 = false ∧
    cheapB 17 11 267333470 = false := by
  decide

/-- Donor fiber emptiness: no lift has both arms cheap at `J = 11`.
    Only the `z`-arm is needed. -/
theorem donor_not_both_cheap :
    ∀ t, t < 27 ->
      ¬ (Cheap 17 11 ((1005904 + t * 14348907) % 387420489) ∧
         Cheap 17 11 ((9 * (1005904 + t * 14348907) + 8) % 387420489)) := by
  intro t _ h
  have hz : cheapB 17 11 ((9 * (1005904 + t * 14348907) + 8) % 387420489) = true :=
    (cheapB_eq_true_iff 17 11 _).mpr h.2
  have hmod : (9 * (1005904 + t * 14348907) + 8) % 387420489
      = 9053144 + (t % 3) * 129140163 := by omega
  rw [hmod] at hz
  have hr : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases hr with hr | hr | hr <;> rw [hr] at hz
  · exact Bool.false_ne_true (donor_z_three_not_cheapB.1.symm.trans hz)
  · exact Bool.false_ne_true (donor_z_three_not_cheapB.2.1.symm.trans hz)
  · exact Bool.false_ne_true (donor_z_three_not_cheapB.2.2.symm.trans hz)

-- Smaller analogues: donor residues at N = 6, 8.
-- F_6(x mod 3^7) = 8 and F_8(x mod 3^9) = 10, so J = F - 1 is empty, J = F is not.
example : cheapB 6 7 (1005904 % 2187) = false ∧ cheapB 6 8 (1005904 % 2187) = true := by
  decide
example : cheapB 8 9 (1005904 % 19683) = false ∧ cheapB 8 10 (1005904 % 19683) = true := by
  decide

#print axioms donor_not_both_cheap

end DonorFiber
