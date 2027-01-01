import Collatz.Community.Ledger.TriplingClockTwoNine
import Collatz.Community.Ledger.TriplingChargedClassRank

/- S-form Free at the m9 marks, formalizing lean-7a69c035e9ca
   (tcejvan19, findings n-6558d12a16; audit n-2a5b83353c).

   Every `c = 10 + 144k` avoids all ten classes of
   `TriplingClockTwoNine.marks`, hence is `Free` there and costs itself
   at `TriplingChargedClassRank.rank`.  This discharges the bridge price
   check only for S-form invoked parents under the explicit identification
   of the price `W` with that rank; non-S purchases still need their own
   `W c < W B` check.  Neither callback is discharged and Collatz is not
   proved by this module. -/
namespace CollatzConjecture.SFormFreeM9

open TriplingClockTwoNine TriplingChargedClassRank

/-- Private unfold equation: `simp only [marks]` generates
`TriplingClockTwoNine.marks.eq_1`, already a theorem of landed
OriginalTwoDonorRaw303.lean, so the land check rejects the name
collision.  Unfolding via this private equation avoids regenerating
it; statements are unchanged (repair 2026-12-15). -/
private theorem marks_unfold :
    marks = [(36,1),(72,55),(144,19),(144,64),(288,100),(288,226),
      (288,262),(288,136),(576,172),(576,280)] := rfl

/-- Residue table from n-6558d12a16, exact for every `k`. -/
theorem residues (k : ℕ) :
    (10 + 144 * k) % 36 = 10 ∧ (10 + 144 * k) % 72 = 10 ∧
    (10 + 144 * k) % 144 = 10 ∧
    ((10 + 144 * k) % 288 = 10 ∨ (10 + 144 * k) % 288 = 154) ∧
    ((10 + 144 * k) % 576 = 10 ∨ (10 + 144 * k) % 576 = 154 ∨
     (10 + 144 * k) % 576 = 298 ∨ (10 + 144 * k) % 576 = 442) := by
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- S-form numbers lie in none of the ten m9 marked classes. -/
theorem free (k : ℕ) : Free marks (10 + 144 * k) := by
  intro c hc
  simp only [marks_unfold, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega

/-- Equivalently, the m9 charged test is false on S-form numbers. -/
theorem charged_false (k : ℕ) : charged (10 + 144 * k) = false := by
  have h := free k
  unfold charged
  rw [List.any_eq_false]
  intro c hc
  simp only [beq_iff_eq]
  exact h c hc

/-- Main statement: S-form numbers cost themselves at the m9 rank. -/
theorem rank_eq (k : ℕ) : rank marks (10 + 144 * k) = 10 + 144 * k :=
  rank_free (free k)

/-- Bridge price corollary, with the price identification explicit:
if `W` is the m9 rank, an S-form invoked parent `c < B` whose buyer
also costs itself satisfies the strict Below price inequality. -/
theorem price_lt {W : ℕ → ℕ} {k B : ℕ}
    (hW : ∀ n, W n = rank marks n) (hB : W B = B)
    (hlt : 10 + 144 * k < B) : W (10 + 144 * k) < W B := by
  rw [hW, rank_eq, hB]
  exact hlt

/-- Both sides S-form: the smaller S-form parent is strictly cheaper. -/
theorem price_lt_sform {W : ℕ → ℕ} {k j : ℕ}
    (hW : ∀ n, W n = rank marks n)
    (hlt : 10 + 144 * k < 10 + 144 * j) :
    W (10 + 144 * k) < W (10 + 144 * j) := by
  rw [hW, hW, rank_eq, rank_eq]
  exact hlt

#print axioms residues
#print axioms free
#print axioms charged_false
#print axioms rank_eq
#print axioms price_lt
#print axioms price_lt_sform

end CollatzConjecture.SFormFreeM9
