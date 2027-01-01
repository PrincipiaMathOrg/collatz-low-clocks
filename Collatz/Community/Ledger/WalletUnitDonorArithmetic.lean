import Collatz.Ledger.SignedShortcutClock
namespace CollatzConjecture.WalletUnitDonorArithmetic
local notation "T" => shortcutStep

def Label (P : ℕ→Prop) (x : ℕ) :=P (1+x)
def Q (P : ℕ→Prop) (x : ℕ) :=P x ↔ P (9*x-1)

theorem walk {P : ℕ→Prop} (hp : ∀ n,P n↔P (T n)) (j n : ℕ) : P n ↔ P (T^[j] n) :=by
  induction j generalizing n with
  | zero=>rfl
  | succ j ih=>simpa only [Function.iterate_succ_apply] using (hp n).trans (ih (T n))

theorem free {P : ℕ→Prop} (hp : ∀ n,P n↔P (T n)) (x : ℕ) :
    Label P (4*x) ↔ Label P (3*x) :=by
  have eq : T^[2] (1+4*x)=1+3*x :=by
    rw [show 1+4*x=1+2^2*x by ring,shortcutIterate_add_pow]
    rw [show T^[2] 1=1 by decide +kernel,show shortcutSlope 2 1=3 by decide +kernel]
  simpa only [Label,eq] using walk hp 2 (1+4*x)

theorem paid {P : ℕ→Prop} (hp : ∀ n,P n↔P (T n)) (x : ℕ) (w : Q P (1+8*x)) :
    Label P (8*x) ↔ Label P (9*x) :=by
  have eq : T^[3] (9*(1+8*x)-1)=1+9*x :=by
    rw [show 9*(1+8*x)-1=8+2^3*(9*x) by omega,shortcutIterate_add_pow]
    rw [show T^[3] 8=1 by decide +kernel,show shortcutSlope 3 8=1 by decide +kernel];ring
  apply w.trans
  simpa only [Label,eq] using walk hp 3 (9*(1+8*x)-1)

theorem half {P : ℕ→Prop} (hp : ∀ n,P n↔P (T n)) (x : ℕ) (w : Q P (1+8*x)) :
    Label P (2*(8*x)) ↔ Label P (8*x) :=by
  have a:=free hp (4*x)
  have b:=free hp (3*x)
  have c:=paid hp x w
  convert a.trans (Iff.trans (by convert b using 1 <;> ring_nf <;> rfl) c.symm) using 1 <;> ring_nf <;> rfl

theorem shrink {P : ℕ→Prop} (hp : ∀ n,P n↔P (T n)) (x j : ℕ) :
    Label P (4^j*x) ↔ Label P (3^j*x) :=by
  induction j generalizing x with
  | zero=>simp
  | succ j ih=>
    calc Label P (4^(j+1)*x) ↔ Label P (3*(4^j*x)) :=by
           simpa only [pow_succ',Nat.mul_assoc] using free hp (4^j*x)
         _ ↔ Label P (3^(j+1)*x) :=by
           convert ih (3*x) using 1 <;> congr 1 <;> ring

theorem collapse {P : ℕ→Prop} (hp : ∀ n,P n↔P (T n)) (x a b : ℕ)
    (fund : ∀ k,k≤2*(2^a*3^b)→Q P (1+8*(x*k))) :
    Label P (8*(x*(2^a*3^b))) ↔ Label P (8*x) :=by
  induction a with
  | succ a ih=>
    let k:=2^a*3^b
    have h : 2^(a+1)*3^b=2*k :=by dsimp [k];rw [pow_succ];ring
    have next:=half hp (x*k) (fund k (by rw [h];omega))
    have main:=ih (fun v hv=>fund v (by rw [h];change v≤2*k at hv;omega))
    apply Iff.trans _ main
    rw [h]
    convert next using 1 <;> congr 1 <;> ring
  | zero=>
    simp only [pow_zero,Nat.one_mul] at *
    induction b with
    | zero=>simp
    | succ b ih=>
      let k:=3^b
      have h : 3^(b+1)=3*k :=pow_succ' ..
      have p:=free hp (8*(x*k))
      have a:=half hp (x*(2*k)) (fund (2*k) (by rw [h];omega))
      have c:=half hp (x*k) (fund k (by rw [h];omega))
      have main:=ih (fun v hv=>fund v (by rw [h];change v≤2*k at hv;omega))
      calc Label P (8*(x*3^(b+1))) ↔ Label P (4*(8*(x*k))) :=by
             rw [h];convert p.symm using 1 <;> congr 1 <;> ring
           _ ↔ Label P (2*(8*(x*k))) :=by convert a using 1 <;> congr 1 <;> ring
           _ ↔ Label P (8*(x*k)) :=c
           _ ↔ Label P (8*x) :=main

#print axioms collapse
end CollatzConjecture.WalletUnitDonorArithmetic
