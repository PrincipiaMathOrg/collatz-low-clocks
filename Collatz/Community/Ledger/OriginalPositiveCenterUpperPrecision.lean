import Collatz.Community.Ledger.OriginalPositiveCenterPaidCriterion

/-! # Exact slope obstruction at the full ternary precision of an upper arm -/
namespace CollatzConjecture.OriginalPositiveCenterPaidCriterion
open Function
open OriginalSinglePairReduction (upper)
open private rates_ne from Collatz.Community.Ledger.OriginalPositiveCenterPaidCriterion
local notation "T" => shortcutStep
local notation "fee" => (196609:ℕ)

/-- The precision can be specified directly at the upper target. This
keeps the extra ternary digits contributed by multiplication by nine. -/
theorem of_upper_visit {a B H u j y : ℕ} (ap : 0<a) (bp : 0<B) (far : 9*a<u)
    (phase : upper B=upper a+3^H*u) (_yp : 0<y) (cost : 196609*y ≤ B)
    (fits : shortcutOddCount j y ≤ H) (hit : T^[j] y=upper B) : Favorable a j := by
  let o:=shortcutOddCount j y
  let v:=3^(H-o)*u
  have factor : 3^H*u=3^o*v := by
    dsimp only [v];rw [←Nat.mul_assoc,←pow_add,show o+(H-o)=H by omega]
  have target:=phase.trans (congrArg (upper a+·) factor)
  have raw : 9*B=9*a+3^o*v := by unfold upper at target; omega
  have pos : 0<upper a := by unfold upper;omega
  obtain ⟨z,zp,ref,src,odds,_⟩:=WidePaidShortPaths.lift_from_center pos rfl (hit.trans target)
  have budget : (9*fee)*z+(9*fee*2^j)*v ≤ 9*a+3^o*v := calc
    _ = 9*(fee*y) := by rw [src];ring
    _ ≤ _ := (Nat.mul_le_mul_left 9 cost).trans_eq raw
  have room : 9*a<v := far.trans_le (Nat.le_mul_of_pos_left u (by positivity : 0<(3:ℕ)^(H-o)))
  have gain : 9*fee*2^j < 3^o := by
    by_contra! small
    have strict:=lt_of_le_of_ne small (rates_ne o j)
    have cmp:=Nat.mul_le_mul_right v (Nat.succ_le_of_lt strict)
    rw [Nat.succ_mul] at cmp
    omega
  exact ⟨z,zp,ref,by rw [odds];exact gain⟩

/-- When no center word has the required gain, every affordable path
at this upper address must spend more than H odd steps at any clock. -/
theorem costly {a B H u j y : ℕ} (ap : 0<a) (bp : 0<B) (far : 9*a<u)
    (phase : upper B=upper a+3^H*u) (forbid : ∀ i, ¬Favorable a i)
    (yp : 0<y) (cost : 196609*y ≤ B) (hit : T^[j] y=upper B) : H<shortcutOddCount j y := by
  by_contra! cheap
  exact forbid j (of_upper_visit ap bp far phase yp cost cheap hit)

#print axioms of_upper_visit
#print axioms costly
end CollatzConjecture.OriginalPositiveCenterPaidCriterion
