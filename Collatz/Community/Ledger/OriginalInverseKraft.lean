import Mathlib.Tactic
namespace CollatzConjecture.OriginalInverseKraft
open Finset
inductive Menu where
  | stop
  | branch (n : ℕ) (children : Fin n → Menu)

def charge (i : ℕ) : ℚ := 3/(4^(i+1))
def scale (q : ℚ) (i : ℕ) := q*2^(i+1)/3
def volume : Menu → ℚ
  | .stop => 1
  | .branch _ f => (∑ i,volume (f i))/3
def Fits : Menu → ℚ → Prop
  | .stop,q => q≤1
  | .branch _ f,q => ∀ i,Fits (f i) (scale q i.val)

theorem total (n : ℕ) : (∑ i ∈ range n,charge i)+(1/4:ℚ)^n=1 :=by
  induction n with
  | zero =>norm_num
  | succ n ih =>
    rw [sum_range_succ,pow_succ]
    have index : charge n=(3/4:ℚ)*(1/4:ℚ)^n :=by
      unfold charge
      rw [one_div,inv_pow,div_eq_mul_inv,pow_succ]
      field_simp
    rw [index];linarith

theorem bound (w : Menu) (q : ℚ) (qp : 0≤q) (valid : Fits w q) :
    q^2*volume w≤1 :=by
  induction w generalizing q with
  | stop =>
    change q≤1 at valid
    change q^2*1≤1
    nlinarith [mul_nonneg qp (sub_nonneg.mpr valid)]
  | branch n f ih =>
    change q^2*((∑ i,volume (f i))/3)≤1
    have each (i : Fin n) : (q^2/3)*volume (f i)≤charge i.val :=by
      have sub:=ih i (scale q i.val) (by unfold scale;positivity) (valid i)
      have paid:=mul_le_mul_of_nonneg_left sub (show 0≤charge i.val by unfold charge;positivity)
      rw [mul_one] at paid
      convert paid using 1
      unfold scale charge
      have factor : (4:ℚ)^(i.val+1)=((2:ℚ)^(i.val+1))^2 :=by rw [←pow_mul, Nat.mul_comm,pow_mul];norm_num
      rw [factor];field_simp <;> ring
    have h:=Finset.sum_le_sum fun i (_ : i∈(Finset.univ:Finset (Fin n)))=>each i
    rw [←Finset.mul_sum] at h
    have money : (∑ i : Fin n,charge i.val)≤1 :=by
      rw [Fin.sum_univ_eq_sum_range]
      have positive : 0≤(1/4:ℚ)^n :=by positivity
      linarith [total n]
    linarith [h.trans money]
#print axioms total
#print axioms bound
end CollatzConjecture.OriginalInverseKraft
