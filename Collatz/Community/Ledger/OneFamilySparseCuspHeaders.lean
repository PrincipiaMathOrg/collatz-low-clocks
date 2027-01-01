import Collatz.Community.Ledger.SparseExponentialFamily
import Collatz.Community.Ledger.OneFamilySparse15063Direct
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

namespace CollatzConjecture.OneFamilySparseCuspHeaders

open OneFamilyChainEndToEnd (V label_iterate)
open TriplingOneFamilySparseRequests
open private row from Collatz.Community.Ledger.OneFamilySparse15063Direct

/-- The two ordinary paths with a fixed normalized exit difference of fourteen odd departures. -/
def Exit (x : ℕ) : Prop :=
  ∃ k, shortcutStep^[k] (x-1)=shortcutStep^[k] (3^14*x-1)

/-- The first of 2,844 verified complete binary exit classes. -/
theorem first_exit (j : ℕ) : Exit (251818303+4294967296*j) := by
  refine ⟨32,?_⟩
  have l := row (251818303-1) 4294967296 32 68144573 1162261467 j
    (by decide +kernel) (by decide +kernel)
  have r := row (3^14*251818303-1) (3^14*4294967296) 32 68144573 1162261467 j
    (by decide +kernel) (by decide +kernel)
  rw [show 251818303+4294967296*j-1=(251818303-1)+4294967296*j by omega,
      show 3^14*(251818303+4294967296*j)-1=(3^14*251818303-1)+3^14*4294967296*j by
        rw [Nat.mul_add,← Nat.mul_assoc]; omega]
  exact l.trans r.symm

private theorem halve (i z : ℕ) : shortcutStep^[i] (2^i*z)=z := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply,pow_succ,
        show 2^i*2*z=2*(2^i*z) by ring,SparseExponentialFamily.step_even,ih]

private theorem pay {P : ℕ → Prop} (inv : ∀ k, P k ↔ P (shortcutStep k))
    {B W n e a z X Y : ℕ} (below : TriplingAgreementBelowWith V P B)
    (title : a+e=14) (w : W=2^e*(2^n*z)) (pos : 0<z)
    (large : 1<2^n*z) (fee : 196609*(2^n*z)≤B)
    (k0 : ℕ) (lo : shortcutStep^[k0] X=3^a*W-1)
    (hi : shortcutStep^[k0] Y=W) (hit : Exit (3^n*z)) :
    (P X ↔ P Y) := by
  let D := 2^n*z-1
  have rank_bound : B≤V B := by unfold V rank; split <;> omega
  have up : z≤2^n*z := by calc
    _ = 1*z := by simp
    _ ≤ _ := Nat.mul_le_mul_right z (show 1≤2^n from Nat.two_pow_pos n)
  have paid (u : ℕ) (hu : 0<u) (cash : u≤2^n*z) : P u ↔ P 1 := by
    exact interval OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds inv below hu
      ((Nat.mul_le_mul_left 196609 cash).trans (fee.trans rank_bound))
  have fromD : P D ↔ P (3^n*z-1) := by
    have h := label_iterate inv n D
    simpa [D,SparseExponentialFamily.tower n z pos] using h
  have mulF : 3^a*W = 2^(e+n)*(3^a*z) := by rw [w,pow_add]; ring
  have highrun : shortcutStep^[e+n] (3^a*W-1)=3^14*(3^n*z)-1 := by
    rw [mulF,SparseExponentialFamily.tower _ _ (by positivity)]
    have eq : 3^(e+n)*(3^a*z)=3^(a+e)*(3^n*z) := by simp only [pow_add]; ring
    rw [eq,title]
  have smallrun : shortcutStep^[e+n] W=z := by
    rw [show W=2^(e+n)*z by rw [w,pow_add]; ring,halve]
  obtain ⟨k,hk⟩ := hit
  have merger : P (3^n*z-1) ↔ P (3^14*(3^n*z)-1) :=
    (label_iterate inv k _).trans ((Iff.of_eq (congrArg P hk)).trans (label_iterate inv k _).symm)
  have lp := (label_iterate inv k0 X).trans ((Iff.of_eq (congrArg P lo)).trans
    ((label_iterate inv (e+n) _).trans (Iff.of_eq (congrArg P highrun))))
  have hp := (label_iterate inv k0 Y).trans ((Iff.of_eq (congrArg P hi)).trans
    ((label_iterate inv (e+n) _).trans (Iff.of_eq (congrArg P smallrun))))
  exact (lp.trans (merger.symm.trans (fromD.symm.trans (paid D (by dsimp [D];omega) (by dsimp [D];omega))))).trans
    ((hp.trans (paid z pos up)).symm)


theorem first_original {P : ℕ → Prop} (inv : ∀ i, P i ↔ P (shortcutStep i))
    (t n z : ℕ) (hw : 1364278+4782969*t = 2^13*(2^n*z)) (hit : Exit (3^n*z))
    (below : TriplingAgreementBelowWith V P (43069258+150994944*t)) : Q P (43069258+150994944*t) := by
  have positive : 0<z := by
    by_contra! hz
    have zero : z=0 := by omega
    simp [zero] at hw
  have l := row 43069258 150994944 24 4092833 14348907 t (by decide +kernel) (by decide +kernel)
  have u := row (9*43069258-1) (9*150994944) 24 1364278 4782969 t (by decide +kernel) (by decide +kernel)
  apply pay (n:=n) (a:=1) (e:=13) inv below (by decide) hw positive (by omega) (by omega) 24
  · exact l.trans (by omega)
  · rw [show 9*(43069258+150994944*t)-1=(9*43069258-1)+(9*150994944)*t by omega]; exact u
  · exact hit

theorem second_original {P : ℕ → Prop} (inv : ∀ i, P i ↔ P (shortcutStep i))
    (t n z : ℕ) (hw : 6356+1594323*t = 2^12*(2^n*z)) (hit : Exit (3^n*z))
    (below : TriplingAgreementBelowWith V P (601930+150994944*t)) : Q P (601930+150994944*t) := by
  have positive : 0<z := by
    by_contra! hz
    have zero : z=0 := by omega
    simp [zero] at hw
  have l := row 601930 150994944 24 57203 14348907 t (by decide +kernel) (by decide +kernel)
  have u := row (9*601930-1) (9*150994944) 24 6356 1594323 t (by decide +kernel) (by decide +kernel)
  apply pay (n:=n) (a:=2) (e:=12) inv below (by decide) hw positive (by omega) (by omega) 24
  · exact l.trans (by omega)
  · rw [show 9*(601930+150994944*t)-1=(9*601930-1)+(9*150994944)*t by omega]; exact u
  · exact hit

theorem original41 {P : ℕ → Prop} (inv : ∀ i, P i ↔ P (shortcutStep i))
    (t n z : ℕ) (hw : 71+81*t = 2^11*(2^n*z))
    (large : 1<2^n*z) (hit : Exit (3^n*z))
    (below : TriplingAgreementBelowWith V P (8074+9216*t)) : Q P (8074+9216*t) := by
  have positive : 0<z := by
    by_contra! hz
    have zero : z=0 := by omega
    simp [zero] at large
  have w := row 8074 9216 10 71 81 t (by decide +kernel) (by decide +kernel)
  have f := row (9*8074-1) (9*9216) 10 1916 2187 t
    (by decide +kernel) (by decide +kernel)
  have F : shortcutStep^[10] (9*(8074+9216*t)-1)=3^3*(71+81*t)-1 := by
    rw [show 9*(8074+9216*t)-1=(9*8074-1)+(9*9216)*t by omega,f]
    omega
  exact (pay (n:=n) (a:=3) (e:=11) inv below (by decide) hw positive large (by omega) 10 F w hit).symm

theorem original5425 {P : ℕ → Prop} (inv : ∀ i, P i ↔ P (shortcutStep i))
    (t n z : ℕ) (hw : 188+243*t = 2^11*(2^n*z))
    (large : 1<2^n*z) (hit : Exit (3^n*z))
    (below : TriplingAgreementBelowWith V P (114058+147456*t)) : Q P (114058+147456*t) := by
  have positive : 0<z := by
    by_contra! hz
    have zero : z=0 := by omega
    simp [zero] at large
  have w := row 114058 147456 14 188 243 t (by decide +kernel) (by decide +kernel)
  have f := row (9*114058-1) (9*147456) 14 5075 6561 t
    (by decide +kernel) (by decide +kernel)
  have F : shortcutStep^[14] (9*(114058+147456*t)-1)=3^3*(188+243*t)-1 := by
    rw [show 9*(114058+147456*t)-1=(9*114058-1)+(9*147456)*t by omega,f]
    omega
  exact (pay (n:=n) (a:=3) (e:=11) inv below (by decide) hw positive large (by omega) 14 F w hit).symm

#print axioms original41
#print axioms original5425
#print axioms first_exit
#print axioms first_original
#print axioms second_original
end CollatzConjecture.OneFamilySparseCuspHeaders
