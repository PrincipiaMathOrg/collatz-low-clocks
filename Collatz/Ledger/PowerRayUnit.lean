import Collatz.Ledger.PowerRayCollapse
import Collatz.Ledger.Row314TowerZero
import Collatz.Community.Ledger.WalletTernaryPower

/-!
# Recovering every ternary unit from the common period

The two allowable exponents differ by a ternary multiplicative
period of 2. On the negative tower this changes the residue mod 16
by a factor of 9. One of the two residues always has a short
unconditional match with the positive tower.
-/
namespace CollatzConjecture.PowerRayUnit
open PowerRayLift (F meet)
open PowerPairTransfer (Inv)
open PowerRayUniversal (Period)
open PowerRayCollapse (triple double)
open PowerBoundaryQuartet (halves)
open ThreeHeightSixGateCertificates (Form endpoint value)
open Row314TowerZero (minus_line)
set_option maxRecDepth 60000
set_option maxHeartbeats 9600000

variable {P : ℕ → Prop} {x y r j k s d n a b : ℕ}

def home (P : ℕ → Prop) (s x : ℕ) := F P (3^s*x)

theorem threes (inv : Inv P) (h : Period P s) (l : s≤a) (x : ℕ) :
    F P (3^a*x) ↔ home P s x := by
  induction a, l using Nat.le_induction with
  | base => rfl
  | succ a le ih =>
    rw [show 3^(a+1)*x=3*(3^a*x) by ring]
    exact (triple inv h (dvd_mul_of_dvd_left (pow_dvd_pow _ le) x)).trans ih

theorem unitTwo (inv : Inv P) (h : Period P s) (x : ℕ) :
    home P s (2*x) ↔ home P s x := by
  unfold home
  rw [show 3^s*(2*x)=2*(3^s*x) by ring]
  exact double inv h (dvd_mul_right _ _)

theorem unitThree (inv : Inv P) (h : Period P s) (x : ℕ) :
    home P s (3*x) ↔ home P s x := by
  unfold home
  rw [show 3^s*(3*x)=3*(3^s*x) by ring]
  exact triple inv h (dvd_mul_right _ _)

theorem powers (inv : Inv P) (a x : ℕ) : P (2^a*x) ↔ P x := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show 2^(a+1)*x=2*(2^a*x) by ring]
    exact (halves inv _).trans ih

theorem lower (inv : Inv P) (h : Period P s) (p : 0 < x)
    (b : 0 < a) (c : 2^a*x ≡ 1 [MOD 3^s]) : P x ↔ P (3^a*x-1) := by
  have g : 0 < 2^a*x := by positivity
  have w : 3^s ∣ 2^a*x-1 := (Nat.modEq_iff_dvd' (show 1≤2^a*x by omega)).mp c.symm
  have z:=triple inv h w
  unfold F at z
  rw [show 1+(2^a*x-1)=2^a*x by omega] at z
  have l:=(powers inv a x).symm.trans z.symm
  obtain ⟨i,rfl⟩:=Nat.exists_eq_succ_of_ne_zero b.ne'
  have u : 0 < 2^i*x := by positivity
  have m:=minus_line inv i (3*x) (by omega)
  rw [show 3^i*(3*x)=3^(i+1)*x by ring] at m
  rw [show 2^(i+1)*x=2*(2^i*x) by ring,
      show 1+3*(2*(2^i*x)-1)=2*(2^i*(3*x)-1) by
        rw [show 2^i*(3*x)=3*(2^i*x) by ring]
        omega] at l
  exact l.trans ((halves inv _).trans m)

theorem shift (s : ℕ) :
    ∃ d : ℕ, 2^d ≡ 1 [MOD 3^s] ∧ 3^d ≡ 9 [MOD 16] := by
  have aux : ∀ i : ℕ, ∃ d j : ℕ, 2^d=1+3^(i+1)*j ∧ 3^d ≡ 9 [MOD 16] := by
    intro i
    induction i with
    | zero => exact ⟨2,1,by decide,by decide⟩
    | succ i ih =>
      obtain ⟨d,j,u,v⟩:=ih
      refine ⟨d*3,j+3^(i+1)*j^2+3^(2*i+1)*j^3,?_,?_⟩
      · rw [pow_mul,u]
        ring
      rw [pow_mul]
      exact (v.pow 3).trans (by decide)
  obtain ⟨d,j,u,v⟩:=aux s
  refine ⟨d,?_,v⟩
  rw [u,show 3^(s+1)*j=3^s*(3*j) by ring]
  exact Nat.add_mul_mod_self_left 1 (3^s) (3*j)

def Fits (x : ℕ) := x%16=9 ∨ x%16=3 ∨ x%8=5 ∨ x%8=7

theorem cases (o : x%2=1) (v : 3^d ≡ 9 [MOD 16]) :
    Fits x ∨ Fits (3^d*x) := by
  have m := v.mul_right x
  unfold Nat.ModEq at m
  by_cases z : Fits x
  · exact .inl z
  right
  have l : x%16=1 ∨ x%16=11 := by unfold Fits at z;omega
  have e : 3^d*x%16=9*(x%16)%16 := m.trans (Nat.mul_mod_mod 9 x 16).symm
  rcases l with l|l
  · left
    rw [e,l]
  right;left
  rw [e,l]

theorem odd (x a : ℕ) (o : x%2=1) : 3^a*x%2=1 := by
  induction a with
  | zero => simpa
  | succ a ih =>
    rw [show 3^(a+1)*x=3*(3^a*x) by ring]
    omega

theorem gate (inv : Inv P) (p : 0 < r)
    (e : endpoint ⟨r-1,2^j⟩ j=endpoint ⟨1+b*r,b*2^j⟩ j)
    (t : x%2^j=r) : P (x-1) ↔ F P (b*x) := by
  let k:=x/2^j
  have h : x=r+2^j*k := by unfold k;rw [←t,Nat.mod_add_div]
  have z:=meet inv ⟨r-1,2^j⟩ ⟨1+b*r,b*2^j⟩ j k (dvd_refl _) (dvd_mul_left _ _) e
  unfold F
  rw [h,show r+2^j*k-1=r-1+2^j*k by omega,
    show 1+b*(r+2^j*k)=1+b*r+b*2^j*k by ring]
  exact z

theorem positive (inv : Inv P) (z : Fits x) :
    ∃ j : ℕ, P (x-1) ↔ F P (3^j*x) := by
  rcases z with z|z|z|z
  · exact ⟨0,gate (j:=4) (r:=9) inv (by decide) (by decide +kernel) z⟩
  · exact ⟨1,gate (j:=4) (r:=3) inv (by decide) (by decide +kernel) z⟩
  · exact ⟨1,gate (j:=3) (r:=5) inv (by decide) (by decide +kernel) z⟩
  exact ⟨2,gate (j:=3) (r:=7) inv (by decide) (by decide +kernel) z⟩

theorem hit (inv : Inv P) (h : Period P s) (p : 0 < x)
    (b : s+1≤a) (c : 2^a*x ≡ 1 [MOD 3^s]) (z : Fits (3^a*x)) :
    P x ↔ home P s x := by
  obtain ⟨j,g⟩:=positive inv z
  rw [←Nat.mul_assoc,←pow_add] at g
  exact (lower inv h p (by omega) c).trans (g.trans (threes inv h (by omega) _))

theorem oddUnit (inv : Inv P) (h : Period P s) (o : x%2=1) (u : x%3≠0) :
    P x ↔ home P s x := by
  obtain ⟨a,b,c⟩:=WalletTernaryPower.scaled s 1 x (s+1) (Or.inr (by decide)) (by omega)
  obtain ⟨d,v,w⟩:=shift s
  rcases cases (odd x a o) w with z|z
  · exact hit inv h (by omega) b c z
  have e : 2^(d+a)*x ≡ 1 [MOD 3^s] := by
    rw [pow_add,Nat.mul_assoc]
    simpa only [one_mul] using v.mul c
  rw [←Nat.mul_assoc,←pow_add] at z
  exact hit inv h (by omega) (by omega) e z

theorem unit (inv : Inv P) (h : Period P s) (u : x%3≠0) :
    P x ↔ home P s x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases b : x%2=1
    · exact oddUnit inv h b u
    have l:=ih (x/2) (by omega) (by omega)
    have r:=(halves inv (x/2)).trans (l.trans (unitTwo inv h _).symm)
    rwa [show 2*(x/2)=x by omega] at r

#print axioms threes
#print axioms unitTwo
#print axioms unitThree
#print axioms powers
#print axioms lower
#print axioms shift
#print axioms cases
#print axioms odd
#print axioms gate
#print axioms positive
#print axioms hit
#print axioms oddUnit
#print axioms unit
end CollatzConjecture.PowerRayUnit
