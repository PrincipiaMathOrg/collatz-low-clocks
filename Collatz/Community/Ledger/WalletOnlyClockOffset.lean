import Collatz.Community.Ledger.WalletSeparateRationalGerm
import Collatz.Community.Ledger.WalletAffineClockGrade
namespace CollatzConjecture.WalletOnlyClockOffset
open AffineMergeChecker (Aff)
open WalletSeparateRationalGerm (At see)
open private next_div ext_point from Collatz.Community.Ledger.WalletAffineUnitChain
open private div move from Collatz.Community.Ledger.WalletSeparateRationalGerm

def height (f : Aff) :=f.s.factorization 2
def normal (f : Aff) :=Aff.step^[height f] f

private theorem iter_height (f : Aff) (n : ℕ) (p : 0<f.s) (dv : 2^n∣f.s) :
    height f=height (Aff.step^[n] f)+n :=by
  induction n generalizing f with
  | zero=>simp
  | succ n ih=>
    obtain ⟨even,more⟩:=next_div dv
    have ready:=WalletAffineClockGrade.step_grade f p even
    have afterSteps:=ih f.step ready.1 more
    rw [Function.iterate_succ_apply]
    change f.s.factorization 2=_;change f.step.s.factorization 2=_ at afterSteps
    omega

private theorem at_height (f : Aff) (r d : ℕ) (p : 0<f.s) : height (f.at_ r (2^d))=height f+d :=by
  change (f.s*2^d).factorization 2=f.s.factorization 2+d
  rw [Nat.factorization_mul p.ne' (by positivity),Finsupp.add_apply]
  have eq : (2^d:ℕ).factorization 2=d :=by simp [Nat.factorization_pow,Nat.Prime.factorization_self Nat.prime_two]
  rw [eq]

/-- A common affine contact forces the exact difference of its two ordinary
clocks: no freedom survives after subtracting the initial dyadic heights. -/
theorem balance {D Z : ℤ} (odd : D%2=1) {i j : ℕ} {f g : Aff}
    (pf : 0<f.s) (pg : 0<g.s) (hit : At D Z i j f g) :
    i+height g=j+height f :=by
  let d:=max i j
  obtain ⟨r,_,ctr⟩:=WalletSeparateRationalGerm.residue odd Z d
  let F:=f.at_ r (2^d);let G:=g.at_ r (2^d)
  have fd:2^i∣F.s:=div _ _ _ (le_max_left ..)
  have gd:2^j∣G.s:=div _ _ _ (le_max_right ..)
  have eq:Aff.step^[i] F=Aff.step^[j] G:=by
    have all:=(WalletSeparateRationalGerm.fixed odd ctr f g fd gd).mp hit
    apply ext_point
    intro t
    rw [WalletAffineUnitChain.eval_steps F i fd,WalletAffineUnitChain.eval_steps G j gd]
    simpa only [F,G,Aff.eval_at] using all t
  have le:=iter_height F i (Nat.mul_pos pf (Nat.two_pow_pos _)) fd
  have re:=iter_height G j (Nat.mul_pos pg (Nat.two_pow_pos _)) gd
  rw [eq] at le
  have hf:=at_height f r d pf;have hg:=at_height g r d pg
  change height F=_ at hf;change height G=_ at hg
  omega

private theorem pad {D Z : ℤ} {i j : ℕ} {f g : Aff} (h : At D Z i j f g) (t : ℕ) :
    At D Z (t+i) (t+j) f g :=by
  unfold At at *;rw [Function.iterate_add_apply,Function.iterate_add_apply,h]

theorem clocks {D Z : ℤ} (odd : D%2=1) (f g : Aff) (pf : 0<f.s) (pg : 0<g.s) :
    (∃ i j,At D Z i j f g) ↔ ∃ h,At D Z (height f+h) (height g+h) f g :=by
  constructor
  · rintro ⟨i,j,h⟩
    have off:=balance odd pf pg h
    refine ⟨i,?_⟩
    have eq:height g+i=height f+j:=by omega
    rw [eq];exact pad h (height f)
  · rintro ⟨n,h⟩;exact ⟨_,_,h⟩

theorem normal_at {D Z : ℤ} (odd : D%2=1) (f : Aff) :
    see D Z 0 (normal f)=(WalletRationalGerm.T D)^[height f] (see D Z 0 f) :=
  move D Z odd 0 f (height f) (Nat.ordProj_dvd f.s 2)

theorem synchronous {D Z : ℤ} (odd : D%2=1) (f g : Aff) (pf : 0<f.s) (pg : 0<g.s) :
    (∃ i j,At D Z i j f g) ↔ ∃ h,At D Z h h (normal f) (normal g) :=by
  rw [clocks odd f g pf pg]
  apply exists_congr;intro n
  unfold At
  rw [normal_at odd,normal_at odd,Nat.add_comm (height f) n,Nat.add_comm (height g) n,
    Function.iterate_add_apply,Function.iterate_add_apply]
#print axioms balance
#print axioms clocks
#print axioms synchronous
end CollatzConjecture.WalletOnlyClockOffset
