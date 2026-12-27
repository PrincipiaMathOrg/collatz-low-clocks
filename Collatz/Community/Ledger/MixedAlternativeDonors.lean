import Collatz.Community.Ledger.MixedParentTwoDonors
import Collatz.Community.Ledger.CommonRankMixedCentre
namespace CollatzConjecture.MixedAlternativeDonors
open Function MixedNamedEvenHelper MersenneFiveWords MixedParentTwoDonors
open private follow lab from Collatz.Community.Ledger.MersenneFiveWords
open private blocks from Collatz.Community.Ledger.CommonRankMixedCentre
set_option maxHeartbeats 2400000
set_option maxRecDepth 30000

def alternate : Form := (70039981404865953775,354577405862133891072)
def index (u : ℕ) := 139+704*u
def block (u : ℕ) := 751+3456*u
def z (u : ℕ) := (3:ℕ)^(7*block u+3)

theorem phase (u : ℕ) : z u%512=497 := by
  unfold z
  induction u with
  | zero => rw [←Nat.powMod_def];decide +kernel
  | succ u ih =>
    rw [show 7*block (u+1)+3=(7*block u+3)+24192 by unfold block;omega,pow_add,Nat.mul_mod,ih,
      show 3^24192%512=1 by rw [←Nat.powMod_def];decide +kernel]

theorem pair {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (free : ∀ e : ℕ,e%2=1 → (P (2^e-1) ↔ P (2^(e+1)-1)))
    (s k : ℕ) (e : 2^(a (9*s))=base k)
    (paid : ∀ f∈[L0,L1,L2],P (val k f) ↔ P (9*val k f-1)) :
    (P (B (9*s)) ↔ P (9*B (9*s)-1)) ↔
    (P (243*2^(a (9*s)-10)-17) ↔ P (729*2^(a (9*s)-9)-17)) := by
  let n:=a (9*s)
  have fac (j : ℕ) (lim : j≤n) : base k/2^j=2^(n-j) := by
    have h : base k=2^(n-j)*2^j := by rw [←pow_add,Nat.sub_add_cancel lim,e]
    rw [h,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have original : B (9*s)=val k BB := by unfold B;rw [e];unfold val BB base;omega
  have upper : 9*B (9*s)-1=val k UB := by rw [original];unfold val BB UB;omega
  have f4 : val k M4=2^(n-4)-1 := by rw [←fac 4 (by unfold n a;omega)];unfold val M4 base;omega
  have f5 : val k M5=2^(n-5)-1 := by rw [←fac 5 (by unfold n a;omega)];unfold val M5 base;omega
  have link:=free (n-5) (by unfold n a;omega)
  rw [show n-5+1=n-4 by unfold n a;omega,←f4,←f5] at link
  have p0:=paid L0 (by simp)
  rw [show 9*val k L0-1=val k U0 by unfold val L0 U0;omega] at p0
  have p1:=paid L1 (by simp)
  rw [show 9*val k L1-1=val k U1 by unfold val L1 U1;omega] at p1
  have p2:=paid L2 (by simp)
  rw [show 9*val k L2-1=val k U2 by unfold val L2 U2;omega] at p2
  have h0:=follow inv k BB M4 5 1 (by decide +kernel)
  have h1:=follow inv k M5 L0 0 6 (by decide +kernel)
  have h2:=follow inv k U0 L1 14 8 (by decide +kernel)
  have h3:=follow inv k U1 U2 20 24 (by decide +kernel)
  have h4:=follow inv k L2 alternate 9 0 (by decide +kernel)
  have h5:=follow inv k UB Y 9 0 (by decide +kernel)
  have lo:=h0.trans (link.symm.trans (h1.trans (p0.trans (h2.trans (p1.trans (h3.trans (p2.symm.trans h4)))))))
  have xx : val k alternate=243*2^(n-10)-17 := by rw [←fac 10 (by unfold n a;omega)];unfold val alternate base;omega
  have yy : val k Y=729*2^(n-9)-17 := by rw [←fac 9 (by unfold n a;omega)];unfold val Y base;omega
  rw [xx,←original] at lo
  rw [yy,←upper] at h5
  exact ⟨fun old=>lo.symm.trans (old.trans h5),fun hit=>lo.trans (hit.trans h5.symm)⟩

theorem hit {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (u : ℕ) :
    P (243*2^(a (9*index u)-10)-17) ↔ P (729*2^(a (9*index u)-9)-17) := by
  let g:=block u
  have e : a (9*index u)=11*g+15 := by unfold a g block index;omega
  have shapeL : 243*2^(a (9*index u)-10)=2^(11*g)*7776 := by
    rw [show a (9*index u)-10=11*g+5 by omega,pow_add];ring
  have shapeU : 729*2^(a (9*index u)-9)=2^(11*g)*46656 := by
    rw [show a (9*index u)-9=11*g+6 by omega,pow_add];ring
  have pwr : (2187:ℕ)^g=3^(7*g) := by rw [show (2187:ℕ)=3^7 by decide,←pow_mul]
  have zz : z u=3^(7*g)*27 := by unfold z g;rw [pow_add];rfl
  let v:=288*z u
  have lo:=lab inv (11*g) (2^(11*g)*7776-17)
  have hi:=lab inv (11*g) (2^(11*g)*46656-17)
  rw [blocks _ _ (by decide),pwr,show 3^(7*g)*7776=v by dsimp [v];rw [zz];ring] at lo
  rw [blocks _ _ (by decide),pwr,show 3^(7*g)*46656=6*v by dsimp [v];rw [zz];ring] at hi
  have repr:=Nat.mod_add_div (z u) 512
  rw [phase] at repr
  have mod : v%16384=12064 := by dsimp [v];omega
  have form:=Nat.mod_add_div v 16384
  rw [mod] at form
  let k:=v/16384
  have x : v-17=val k (12064-17,16384) := by dsimp [val,k];omega
  have y : 6*v-17=val k (6*12064-17,6*16384) := by dsimp [val,k];omega
  have paid:=follow inv k (12064-17,16384) (6*12064-17,6*16384) 14 15 (by decide +kernel)
  rw [←x,←y] at paid
  rw [shapeL,shapeU];exact lo.trans (paid.trans hi.symm)

theorem first_pair_misses (u j : ℕ) (lim : j≤16) :
    let v:=64*z u
    shortcutStep^[4+j] (16*v-17)≠shortcutStep^[j] (27*v-17) := by
  dsimp only
  let v:=64*z u
  have form:=Nat.mod_add_div (z u) 512
  rw [phase] at form
  have branches : v%65536=31808 ∨ v%65536=64576 := by dsimp [v];omega
  let k:=v/65536
  have rep:=Nat.mod_add_div v 65536
  have gone : shortcutStep^[4+16] (16*v-17)≠shortcutStep^[16] (27*v-17) := by
    rcases branches with h|h <;> rw [h] at rep
    · rw [show 16*v-17=508911+2^20*k by dsimp [k];omega,
        show 27*v-17=858799+2^16*(27*k) by dsimp [k];omega,
        shortcutIterate_add_pow,shortcutIterate_add_pow,
        show shortcutStep^[20] 508911=85976 by decide +kernel,show shortcutSlope 20 508911=177147 by decide +kernel,
        show shortcutStep^[16] 858799=9553 by decide +kernel,show shortcutSlope 16 858799=729 by decide +kernel];omega
    · rw [show 16*v-17=1033199+2^20*k by dsimp [k];omega,
        show 27*v-17=1743535+2^16*(27*k) by dsimp [k];omega,
        shortcutIterate_add_pow,shortcutIterate_add_pow,
        show shortcutStep^[20] 1033199=523649 by decide +kernel,show shortcutSlope 20 1033199=531441 by decide +kernel,
        show shortcutStep^[16] 1743535=58184 by decide +kernel,show shortcutSlope 16 1743535=2187 by decide +kernel];omega
  intro eqn
  apply gone
  calc
    _ = shortcutStep^[16-j] (shortcutStep^[4+j] (16*v-17)) := by rw [←iterate_add_apply];congr 1;omega
    _ = shortcutStep^[16-j] (shortcutStep^[j] (27*v-17)) := congrArg _ eqn
    _ = _ := by rw [←iterate_add_apply, Nat.sub_add_cancel lim]

#print axioms hit
#print axioms first_pair_misses
end CollatzConjecture.MixedAlternativeDonors
