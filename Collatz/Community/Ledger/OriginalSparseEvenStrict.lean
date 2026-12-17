import Collatz.Community.Ledger.OriginalSparseEvenDonors
namespace CollatzConjecture.OriginalSparseEvenStrict
open OriginalSparseEvenCriterion (gate clock Keep)
open OriginalSparseEvenDonors (covered)
open Function
open private endpoint_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 50000

def exponent (i : ℕ):=31537+39366*i
def q (i : ℕ):=319962+559872*(2^(exponent i)/15116544)
private theorem phase (i : ℕ) : 2^(exponent i)%15116544=8638976 :=by
  induction i with
  | zero=>decide +kernel
  | succ i ih=>
    have e : exponent (i+1)=exponent i+39366 :=by unfold exponent;omega
    rw [e,pow_add,Nat.mul_mod,ih]
    rw [show (2:ℕ)^39366%15116544=6082048 by decide +kernel]

theorem shape (i : ℕ) : 2+27*q i=2^(exponent i) :=by
  have whole:=Nat.mod_add_div (2^(exponent i)) 15116544
  rw [phase] at whole
  unfold q;omega

private theorem mersenne (n a : ℕ) (bound : n≤a) :
    2^a-1 ≤ shortcutStep^[n] (2^a-1) :=by
  have run (j z : ℕ) (pos : 0<z) : shortcutStep^[j] (2^j*z-1)=3^j*z-1 :=by
    induction j generalizing z with
    | zero=>simp
    | succ j ih=>
      have xp : 0<2^j*z :=Nat.mul_pos (Nat.two_pow_pos _) pos
      have e : 2^(j+1)*z=2*(2^j*z) :=by rw [pow_succ];ring
      have one : shortcutStep (2*(2^j*z)-1)=3*(2^j*z)-1 :=by
        unfold shortcutStep
        split <;> simp_all [Nat.even_iff] <;> omega
      rw [iterate_succ_apply,e,one,show 3*(2^j*z)=2^j*(3*z) by ring,ih (3*z) (by omega),pow_succ]
      congr 1;ring
  let z:=2^(a-n)
  have p : 0<z :=Nat.two_pow_pos _
  have split : 2^a=2^n*z :=by dsimp [z];rw [←pow_add];congr 1;omega
  rw [split,run n z p]
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_right z (Nat.pow_le_pow_left (by decide) n)) 1

private theorem early (k j : ℕ) (short : j<5) :
    1+27*k ≤ shortcutStep^[j] (gate k) :=by
  let f : ThreeHeightSixGateCertificates.Form:=⟨10,288⟩
  have value (d : ℕ) (small : d<5) : shortcutStep^[d] (gate k)=
      ThreeHeightSixGateCertificates.value (ThreeHeightSixGateCertificates.endpoint f d) k :=by
    exact endpoint_value f d k (by interval_cases d <;> decide +kernel)
  rw [value j short]
  have coeff : 1≤(ThreeHeightSixGateCertificates.endpoint f j).constant ∧
      27≤(ThreeHeightSixGateCertificates.endpoint f j).slope :=by interval_cases j <;> decide +kernel
  exact Nat.add_le_add coeff.1 (Nat.mul_le_mul_right _ coeff.2)

theorem overpriced (i j : ℕ) (window : j≤clock (q i)) :
    gate (q i)<196609*shortcutStep^[j] (gate (q i)) :=by
  have full:=shape i
  have positive : 0<q i :=by unfold q;omega
  have qp : q i<2^(exponent i) :=by omega
  have lev : (q i).log2<exponent i :=by
    by_contra! no
    exact qp.not_ge ((Nat.pow_le_pow_right (by decide) no).trans (Nat.log2_self_le positive.ne'))
  have bound : j≤exponent i+5 :=by unfold clock OriginalSparseEvenCriterion.grade at window;omega
  have high : 1+27*q i ≤ shortcutStep^[j] (gate (q i)) :=by
    by_cases low : j<5
    · exact early _ _ low
    have part : j=(j-5)+5 :=by omega
    have base : 1+27*q i=2^(exponent i)-1 :=by omega
    have lift:=mersenne (j-5) (exponent i) (by omega)
    conv_rhs=>rw [part,iterate_add_apply,(OriginalSparseEvenCriterion.five _).1,base]
    simpa only [←base] using lift
  unfold gate at *;omega

theorem strict (i : ℕ) : Keep (q i) ∧ covered (q i)=true :=by
  constructor
  · apply Or.inl
    have h:=overpriced i (clock (q i)) le_rfl
    omega
  · apply List.any_eq_true.mpr
    let first : OriginalSparseEvenDonors.Sheet:=⟨⟨319962,559872⟩,⟨299626,524288⟩,16,24⟩
    refine ⟨first,by decide +kernel,?_⟩
    change ((319962+559872*(2^(exponent i)/15116544))%559872==319962)=true
    simp
#print axioms shape
#print axioms overpriced
#print axioms strict
end CollatzConjecture.OriginalSparseEvenStrict
