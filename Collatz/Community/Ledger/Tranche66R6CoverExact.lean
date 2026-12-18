import Mathlib
import Collatz.Community.Ledger.Tranche66R6CoverExact1
import Collatz.Community.Ledger.Tranche66R6CoverExact2
import Collatz.Community.Ledger.Tranche66R6CoverExact3
import Collatz.Community.Ledger.Tranche66R6CoverExact4
namespace CollatzConjecture.Tranche66R6Cover
theorem templates_exact_bool : templates.all (fun t =>
    (List.range t.p).all (fun r =>
      validBool t.seq r == decide (r ∈ t.res))) = true := by
  have e1 : templates = templates.take 113 ++ templates.drop 113 :=
    (List.take_append_drop 113 templates).symm
  have e2 : templates.drop 113 =
      (templates.drop 113).take 38 ++ templates.drop 151 := by
    have h := (List.take_append_drop 38 (templates.drop 113)).symm
    simpa [List.drop_drop] using h
  have e3 : templates.drop 151 =
      (templates.drop 151).take 39 ++ templates.drop 190 := by
    have h := (List.take_append_drop 39 (templates.drop 151)).symm
    simpa [List.drop_drop] using h
  rw [e1, List.all_append, e2, List.all_append, e3, List.all_append]
  simp [templates_exact_chunk1, templates_exact_chunk2,
    templates_exact_chunk3, templates_exact_chunk4]
theorem validQ_mod_period {t : Template} (ht : t ∈ templates) (y : Nat) :
    ValidQ t.seq (y : ℚ) ↔ ValidQ t.seq ((y % t.p : Nat) : ℚ) := by
  have hp : 0 < t.p := by
    unfold Template.p; positivity
  have hdecomp : y = y % t.p + (y / t.p) * t.p := by
    rw [Nat.mul_comm (y / t.p) t.p]
    exact (Nat.mod_add_div y t.p).symm
  have key : ∀ k : Nat, ValidQ t.seq (((y % t.p + k * t.p : Nat)) : ℚ) ↔
      ValidQ t.seq ((y % t.p : Nat) : ℚ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have e1 : ((y % t.p + (k + 1) * t.p : Nat) : ℚ) =
            (((((y % t.p + k * t.p : Nat) : ℤ) + (t.p : ℤ) : ℤ)) : ℚ) := by
          simp only [Int.cast_add, Int.cast_natCast]
          norm_cast
          ring
        have e2 : ((((y % t.p + k * t.p : Nat) : ℤ)) : ℚ) =
            ((y % t.p + k * t.p : Nat) : ℚ) := by norm_cast
        rw [e1, ValidQ_add_period (t.p : ℤ) t.seq _ (template_invOK_p ht), e2]
        exact ih
  have := key (y / t.p)
  rw [← hdecomp] at this
  exact this
theorem template_valid_iff {t : Template} (ht : t ∈ templates) (y : Nat) :
    ValidQ t.seq (y : ℚ) ↔ y % t.p ∈ t.res := by
  rw [validQ_mod_period ht y, validQ_iff_evalNat]
  have h := List.all_eq_true.mp templates_exact_bool t ht
  have hr : y % t.p < t.p := Nat.mod_lt _ (by unfold Template.p; positivity)
  have h2 := List.all_eq_true.mp h (y % t.p) (List.mem_range.mpr hr)
  have h2' : validBool t.seq (y % t.p) = decide (y % t.p ∈ t.res) := by
    simpa using h2
  constructor
  · intro hz
    have h3 : validBool t.seq (y % t.p) = true := by
      rw [validBool, Option.isSome_iff_exists]; exact hz
    rw [h2'] at h3
    exact of_decide_eq_true h3
  · intro hmem
    have h3 : validBool t.seq (y % t.p) = true := by
      rw [h2']; simp [hmem]
    rw [validBool, Option.isSome_iff_exists] at h3
    exact h3
end CollatzConjecture.Tranche66R6Cover
