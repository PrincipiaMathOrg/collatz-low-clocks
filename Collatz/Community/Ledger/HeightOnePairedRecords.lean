import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

namespace CollatzConjecture.HeightOnePairedRecords

def record (T : ℕ → ℕ) (h b : ℕ) : ℕ × ℕ := (T^[h] b, T^[h] (9*b-1))

/-- A finite search only examines strictly smaller positive legal buyers. -/
def Earlier (T W : ℕ → ℕ) (h b : ℕ) : Prop :=
  ∃ c, 0 < c ∧ c < b ∧ c%9 = 1 ∧ W c < W b ∧ record T h c = record T h b

private theorem labels {T : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (T n))
    (h n : ℕ) : P n ↔ P (T^[h] n) := by
  induction h generalizing n with
  | zero => rfl
  | succ k ih => exact (inv n).trans (by simpa [Function.iterate_succ_apply] using ih (T n))

theorem matched {T W : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (T n)) {h b c : ℕ}
    (pos : 0 < c) (unit : c%9 = 1) (price : W c < W b)
    (match' : record T h c = record T h b)
    (below : ∀ c, 0 < c → c%9 = 1 → W c < W b → (P c ↔ P (9*c-1))) :
    P b ↔ P (9*b-1) := by
  have lo := congrArg Prod.fst match'
  have hi := congrArg Prod.snd match'
  change T^[h] c = T^[h] b at lo
  change T^[h] (9*c-1) = T^[h] (9*b-1) at hi
  exact (labels inv h b).trans ((lo ▸ labels inv h c).symm.trans
    ((below c pos unit price).trans ((hi ▸ labels inv h (9*c-1)).trans (labels inv h (9*b-1)).symm)))

theorem comparison {T W : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (T n)) {h b : ℕ}
    (hit : Earlier T W h b)
    (below : ∀ c, 0 < c → c%9 = 1 → W c < W b → (P c ↔ P (9*c-1))) :
    P b ↔ P (9*b-1) := by
  obtain ⟨c, pos, _, unit, price, match'⟩ := hit
  exact matched inv pos unit price match' below

/-- Within one positive tariff each repeated record supplies an earlier original comparison. -/
theorem of_common_tariff {T W : ℕ → ℕ} {h b c fee : ℕ} (pos : 0 < c) (smaller : c < b)
    (unit : c%9 = 1) (positive : 0 < fee) (cb : W c = fee*c) (bb : W b = fee*b)
    (same : record T h c = record T h b) : Earlier T W h b := by
  refine ⟨c,pos,smaller,unit,?_,same⟩
  rw [cb,bb]
  exact Nat.mul_lt_mul_of_pos_left smaller positive

/-- Among potential representatives, a tariff and an endpoint pair identify at most one buyer. -/
theorem representative_unique {T W : ℕ → ℕ} {h b c fee : ℕ}
    (pb : 0 < b) (pc : 0 < c) (ub : b%9=1) (uc : c%9=1) (positive : 0 < fee)
    (bb : W b = fee*b) (cb : W c = fee*c) (same : record T h b = record T h c)
    (mb : ¬Earlier T W h b) (mc : ¬Earlier T W h c) : b = c := by
  rcases lt_trichotomy b c with lt | eq | gt
  · exact False.elim (mc (of_common_tariff pb lt ub positive bb cb same))
  · exact eq
  · exact False.elim (mb (of_common_tariff pc gt uc positive cb bb same.symm))

#print axioms representative_unique
#print axioms comparison
end CollatzConjecture.HeightOnePairedRecords
