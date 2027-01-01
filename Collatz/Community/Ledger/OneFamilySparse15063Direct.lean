import Collatz.Community.Ledger.OneFamilySparse15063Paid
import Collatz.Community.Ledger.OneFamilySparseTwoSiblings
import Collatz.Community.Ledger.HeightOneSparseJacobiOriginal

namespace CollatzConjecture.OneFamilySparse15063Direct
open TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyChainEndToEnd
open private coeff affine label from Collatz.Community.Ledger.OneFamilySparseTwoSiblings

private def B (t : ℕ) := 1141976458+1207959552*t
private def L (t : ℕ) := 25405912+26873856*t
private def M (t : ℕ) := 21436237+22674816*t
private def U (t : ℕ) := 64308709+68024448*t

private theorem row (a d h e s t : ℕ) (stride : 2^h ∣ d) (ok : coeff a d h = (e,s)) :
    shortcutStep^[h] (a+d*t) = e+s*t := by rw [affine _ _ _ _ stride,ok]
private theorem top (a d : ℕ) (ha : 0<a) (t : ℕ) :
    9*(a+d*t)-1=(9*a-1)+(9*d)*t := by rw [Nat.mul_add,←Nat.mul_assoc]; omega

theorem paths (t : ℕ) :
    shortcutStep^[27] (B t) = shortcutStep^[12] (L t) ∧
    shortcutStep^[12] (9*L t-1) = shortcutStep^[7] (M t) ∧
    shortcutStep^[7] (9*M t-1) = shortcutStep^[7] (U t) ∧
    shortcutStep^[7] (9*U t-1) = shortcutStep^[27] (9*B t-1) := by
  unfold B L M U
  rw [top _ _ (by decide : 0<1141976458) t,top _ _ (by decide : 0<25405912) t,
      top _ _ (by decide : 0<21436237) t,top _ _ (by decide : 0<64308709) t]
  have h₀ := row 1141976458 1207959552 27 502412 531441 t (by decide +kernel) (by decide +kernel)
  have h₁ := row 25405912 26873856 12 502412 531441 t (by decide +kernel) (by decide +kernel)
  have h₂ := row (9*25405912-1) (9*26873856) 12 4521707 4782969 t (by decide +kernel) (by decide +kernel)
  have h₃ := row 21436237 22674816 7 4521707 4782969 t (by decide +kernel) (by decide +kernel)
  have h₄ := row (9*21436237-1) (9*22674816) 7 13565119 14348907 t (by decide +kernel) (by decide +kernel)
  have h₅ := row 64308709 68024448 7 13565119 14348907 t (by decide +kernel) (by decide +kernel)
  have h₆ := row (9*64308709-1) (9*68024448) 7 40695355 43046721 t (by decide +kernel) (by decide +kernel)
  have h₇ := row (9*1141976458-1) (9*1207959552) 27 40695355 43046721 t (by decide +kernel) (by decide +kernel)
  exact ⟨h₀.trans h₁.symm,h₂.trans h₃.symm,h₄.trans h₅.symm,h₆.trans h₇.symm⟩

private theorem cost_le (c : ℕ) : V c ≤ 9*196609*c := by
  unfold V rank
  split <;> omega

private theorem move {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h j x y : ℕ}
    (eqn : shortcutStep^[h] x = shortcutStep^[j] y) : P x ↔ P y :=
  (label inv h x).trans ((Iff.of_eq (congrArg P eqn)).trans (label inv j y).symm)

/-- Three strictly cheaper, mod-nine-admissible ordinary comparisons at the outside rank.
All uses of Below check the positive input, residue one, and strict original price. -/
theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith V P (1141976458+1207959552*t)) :
    Q P (1141976458+1207959552*t) := by
  have off := OneFamilySparse15063.no_source t
  change ¬ sparse Nat.size paperRequests (B t) = true at off
  have bb : V (B t) = 9*196609*(B t) := by simp [V,rank,Bool.eq_false_iff.mpr off]
  have buy (c : ℕ) (pos : 0<c) (raw : c%9=1) (less : c<B t) : Q P c := by
    apply below c pos raw
    change V c < V (B t)
    rw [bb]
    exact (cost_le c).trans_lt (by omega)
  have pl := buy (L t) (by unfold L; omega) (by unfold L; omega) (by unfold L B; omega)
  have pm := buy (M t) (by unfold M; omega) (by unfold M; omega) (by unfold M B; omega)
  have pu := buy (U t) (by unfold U; omega) (by unfold U; omega) (by unfold U B; omega)
  obtain ⟨p₀,p₁,p₂,p₃⟩ := paths t
  exact (move inv p₀).trans (pl.trans ((move inv p₁).trans (pm.trans
    ((move inv p₂).trans (pu.trans (move inv p₃))))))

theorem selected {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ}
    (hit : HeightOneSparseJacobiOriginal.Accepts b 1141976458 (2^27*3^2))
    (below : TriplingAgreementBelowWith V P b) : ¬S b ∧ Q P b := by
  obtain ⟨t,rfl⟩ := (HeightOneSparseJacobiOriginal.actual_membership _ _ 27 2).mp hit
  exact ⟨OneFamilySparse15063.no_source t,paid inv t below⟩

#print axioms paths
#print axioms paid
#print axioms selected
end CollatzConjecture.OneFamilySparse15063Direct
