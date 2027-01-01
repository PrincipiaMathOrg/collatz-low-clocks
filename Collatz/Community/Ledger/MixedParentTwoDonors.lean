import Collatz.Community.Ledger.MersenneFiveWords
namespace CollatzConjecture.MixedParentTwoDonors
open Function MixedNamedEvenHelper MersenneFiveWords
open private follow from Collatz.Community.Ledger.MersenneFiveWords
set_option maxHeartbeats 1800000
set_option maxRecDepth 30000
def BB : Form := (295147905179352825844,1494186269970473680896)
def UB : Form := (2656331146614175432595,13447676429734263128064)
def M4 : Form := (18446744073709551615,93386641873154605056)
def M8 : Form := (1152921504606846975,5836665117072162816)
def M9 : Form := (576460752303423487,2918332558536081408)
def D : Form := (295147905179352825835,1494186269970473680896)
def UD : Form := (2656331146614175432514,13447676429734263128064)
def X : Form := (249031044995078946799,1260719665287587168256)
def Y : Form := (420239888429195722735,2127464435172803346432)

theorem donor_fee_row (k : ℕ) : normal (val k D) ∧ 0<val k D ∧ val k D%9=1 ∧ val k D<base k-12 := by
  unfold val D base;refine ⟨Or.inr ⟨by omega,?_,by omega⟩,by omega,by omega,by omega⟩
  rintro ⟨u,hu⟩;omega

theorem pair {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (free : ∀ e : ℕ,e%2=1 → (P (2^e-1) ↔ P (2^(e+1)-1)))
    (s k : ℕ) (e : 2^(a (9*s))=base k)
    (one : P (val k L0) ↔ P (9*val k L0-1)) (two : P (val k D) ↔ P (9*val k D-1)) :
    (P (B (9*s)) ↔ P (9*B (9*s)-1)) ↔
    (P (27*2^(a (9*s)-5)-17) ↔ P (729*2^(a (9*s)-9)-17)) := by
  let n:=a (9*s)
  have fac (j : ℕ) (lim : j≤n) : base k/2^j=2^(n-j) := by
    have h : base k=2^(n-j)*2^j := by rw [←pow_add,Nat.sub_add_cancel lim,e]
    rw [h,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have original : B (9*s)=val k BB := by unfold B;rw [e];unfold val BB base;omega
  have upper : 9*B (9*s)-1=val k UB := by rw [original];unfold val BB UB;omega
  have lab (j : ℕ) (f : Form) (lim : j≤n) (h : val k f=base k/2^j-1) :
      val k f=2^(n-j)-1 := by rw [h,fac j lim]
  have f4:=lab 4 M4 (by unfold n a;omega) (by unfold val M4 base;omega)
  have f5:=lab 5 M5 (by unfold n a;omega) (by unfold val M5 base;omega)
  have f8:=lab 8 M8 (by unfold n a;omega) (by unfold val M8 base;omega)
  have f9:=lab 9 M9 (by unfold n a;omega) (by unfold val M9 base;omega)
  have odd (j : ℕ) (isodd : j%2=1) (lt : j≤n) : (n-j)%2=1 := by unfold n a at *;omega
  have link5:=free (n-5) (odd 5 (by decide) (by unfold n a;omega))
  have link9:=free (n-9) (odd 9 (by decide) (by unfold n a;omega))
  rw [show n-5+1=n-4 by unfold n a;omega,←f4,←f5] at link5
  rw [show n-9+1=n-8 by unfold n a;omega,←f8,←f9] at link9
  rw [show 9*val k L0-1=val k U0 by unfold val L0 U0;omega] at one
  rw [show 9*val k D-1=val k UD by unfold val D UD;omega] at two
  have l0:=follow inv k BB M4 5 1 (by decide +kernel)
  have l1:=follow inv k M5 L0 0 6 (by decide +kernel)
  have l2:=follow inv k U0 M8 14 5 (by decide +kernel)
  have l3:=follow inv k M9 UD 8 17 (by decide +kernel)
  have l4:=follow inv k D X 5 0 (by decide +kernel)
  have l5:=follow inv k UB Y 9 0 (by decide +kernel)
  have lo:=l0.trans (link5.symm.trans (l1.trans (one.trans (l2.trans (link9.symm.trans (l3.trans (two.symm.trans l4)))))))
  have xx : val k X=27*2^(n-5)-17 := by rw [←fac 5 (by unfold n a;omega)];unfold val X base;omega
  have yy : val k Y=729*2^(n-9)-17 := by rw [←fac 9 (by unfold n a;omega)];unfold val Y base;omega
  rw [xx,←original] at lo
  rw [yy,←upper] at l5
  exact ⟨fun old=>lo.symm.trans (old.trans l5),fun hit=>lo.trans (hit.trans l5.symm)⟩

#print axioms pair
end CollatzConjecture.MixedParentTwoDonors
