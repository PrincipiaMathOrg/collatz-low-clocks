import Collatz.Community.Ledger.OriginalPostExitSparseCriterion
import Collatz.Community.Ledger.OriginalSparseEvenStrict
namespace CollatzConjecture.OriginalSpineMaskStrict
open OriginalSparseEvenCriterion (gate clock Keep)
open OriginalSparseEvenDonors (covered)
open OriginalPostExitSparseCriterion (height control exits)
open private early mersenne from Collatz.Community.Ledger.OriginalSparseEvenStrict
open Function
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 400000

def a (z : ℕ):=OriginalSpinePhaseReceipts.a (9*z)
def k (z : ℕ):=(2^(a z)-2)/27
theorem ternary (z : ℕ) : 2^(a z)%243=164 :=by
  induction z with
  | zero=>decide +kernel
  | succ z ih=>
    have e : a (z+1)=a z+331776 :=by unfold a OriginalSpinePhaseReceipts.a;omega
    have per : (2:ℕ)^331776%243=1 :=by decide +kernel
    rw [e,pow_add,Nat.mul_mod,ih,per]
theorem data (z : ℕ) : 2+27*k z=2^(a z) ∧ k z%9=6 :=by
  have value:=ternary z
  have part:=Nat.mod_add_div (2^(a z)) 243
  rw [value] at part
  unfold k
  omega
private theorem uncovered {v : ℕ} (r : v%9=6) : covered v=false :=by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨s,mem,test⟩:=List.any_eq_true.mp hit
  have e : v%s.buyer.slope=s.buyer.constant :=by simpa using test
  have crib : OriginalSparseEvenDonors.book.all (fun w=>decide (9∣w.buyer.slope ∧ w.buyer.constant%9≠6))=true :=by decide_cbv
  obtain ⟨dvd,no⟩:=of_decide_eq_true (List.all_eq_true.mp crib _ mem)
  apply no
  rw [←e,Nat.mod_mod_of_dvd _ dvd,r]

theorem overpriced {v a j : ℕ} (pos : 0<v) (power : 2+27*v=2^a) (within : j≤clock v) :
    gate v<196609*shortcutStep^[j] (gate v) :=by
  have qp : v<2^a :=by omega
  have lev : v.log2<a :=by
    by_contra! no
    exact qp.not_ge ((Nat.pow_le_pow_right (by decide) no).trans (Nat.log2_self_le pos.ne'))
  have bound : j≤a+5 :=by unfold clock OriginalSparseEvenCriterion.grade at within;omega
  have high : 1+27*v ≤ shortcutStep^[j] (gate v) :=by
    by_cases low : j<5
    · exact early _ _ low
    have part : j=(j-5)+5 :=by omega
    have base : 1+27*v=2^a-1 :=by omega
    have lift:=mersenne (j-5) a (by omega)
    conv_rhs=>rw [part,iterate_add_apply,(OriginalSparseEvenCriterion.five _).1,base]
    simpa only [←base] using lift
  unfold gate at *;omega

theorem strict (z : ℕ) : Keep (k z) ∧ covered (k z)=false ∧ exits 14 (k z)=true :=by
  obtain ⟨power,res⟩:=data z
  have pos : 0<k z :=by omega
  refine ⟨Or.inl ?_,uncovered res,?_⟩
  · have h:=overpriced pos power (j:=clock (k z)) le_rfl
    omega
  · have ht : height (k z)=a z :=by unfold height;rw [power];exact Nat.factorization_pow_self Nat.prime_two
    have ctrl : control (k z)=1 :=by
      unfold OriginalPostExitSparseCriterion.control;rw [power,ht,Nat.div_self (Nat.two_pow_pos _)]
    unfold exits;rw [ht,ctrl,Nat.mul_one]
    have tall : 8≤a z :=by unfold a OriginalSpinePhaseReceipts.a;omega
    rw [show decide (8≤a z)=true from decide_eq_true tall,Bool.true_and]
    exact OriginalSpinePhaseReceipts.pure_test _
#print axioms data
#print axioms overpriced
#print axioms strict
end CollatzConjecture.OriginalSpineMaskStrict
