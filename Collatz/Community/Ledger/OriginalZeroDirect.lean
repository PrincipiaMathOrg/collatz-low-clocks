import Collatz.Community.Ledger.MersenneFiveWords
import Collatz.Community.Ledger.PredecessorMixedPhase
namespace CollatzConjecture.OriginalZeroDirect
open MersenneFiveWords (Form val normal)
open MixedNamedEvenHelper (a B)
open private follow from Collatz.Community.Ledger.MersenneFiveWords
open private evaluate sound from Collatz.Community.Ledger.PredecessorMixedPhase
set_option maxHeartbeats 4000000
set_option maxRecDepth 48000

def index (u : ℕ) := 2289060+129140163*u
def scale (k : ℕ) := 2^192*(3667730116+10460353203*k)

theorem coordinate (u : ℕ) : ∃ k,2^(a (9*index u))=scale k := by
  have b:=sound 10460353203 48 123609818 (by decide +kernel)
  have d:=sound 10460353203 48 6973568802 (by decide +kernel)
  rw [show evaluate 10460353203 48 123609818=3667730116 by decide +kernel] at b
  rw [show evaluate 10460353203 48 6973568802=1 by decide +kernel] at d
  have e : a (9*index u)-192=123609818+6973568802*u := by unfold a index;omega
  have h : 2^(a (9*index u)-192) ≡ 3667730116 [MOD 10460353203] := by
    rw [e,pow_add,pow_mul];simpa using b.symm.mul (d.symm.pow u)
  change _%10460353203=3667730116%10460353203 at h
  let z:=2^(a (9*index u)-192)
  have split:=Nat.mod_add_div z 10460353203
  change z%10460353203=3667730116 at h;rw [h] at split
  use z/10460353203;unfold scale
  rw [split,←pow_add];congr 1;unfold a index;omega

def B0 : Form := (23022715076073591942798408546133027436420396402197304861812049575924,65660701243308924571528186459083835929831804549343852035274218405888)
def U0 : Form := (207204435684662327485185676915197246927783567619775743756308446183315,590946311189780321143753678131754523368486240944094668317467965652992)
def G0 : Form := (21269269248875096167058996937925728399136612229869590721109347469083,60659880001088939538000783945794169015683574950716288082483123060736)
def H0 : Form := (191423423239875865503530972441331555592229510068826316489984127221746,545938920009800455842007055512147521141152174556446592742348107546624)

def gates : List Form := [G0]
private theorem row0 (k : ℕ) : normal (val k G0) ∧ 0<val k G0 ∧ val k G0%9=1 ∧ val k G0<val k B0 := by
  unfold val G0 B0;refine ⟨Or.inr ⟨by omega,?_,by omega⟩,by omega,by omega,by omega⟩
  rintro ⟨j,hj⟩;omega

theorem prices (k : ℕ) (g : Form) (mem : g∈gates) : normal (val k g) ∧ 0<val k g ∧ val k g%9=1 ∧ val k g<val k B0 := by
  simp only [gates,List.mem_cons,List.not_mem_nil,or_false] at mem
  subst g
  exact row0 k

theorem chain {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (odd : ∀ e : ℕ,e%2=1 → (P (2^e-1) ↔ P (2^(e+1)-1)))
    (u k : ℕ) (e : 2^(a (9*index u))=scale k)
    (paid : ∀ g∈gates,P (val k g) ↔ P (9*val k g-1)) :
    P (B (9*index u)) ↔ P (9*B (9*index u)-1) := by
  let a0:=a (9*index u)
  have fac (j : ℕ) (lim : j≤a0) : scale k/2^j=2^(a0-j) := by
    have h : scale k=2^(a0-j)*2^j := by rw [←pow_add,Nat.sub_add_cancel lim,e]
    rw [h,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have hh : B (9*index u)=val k B0 := by unfold B;rw [e];unfold scale val B0;omega
  rw [hh,show 9*val k B0-1=val k U0 by unfold val B0 U0;omega]
  have pay0:=paid G0 (by simp [gates])
  rw [show 9*val k G0-1=val k H0 by unfold val G0 H0;omega] at pay0
  have link0:=follow inv k B0 H0 0 30 (by decide +kernel)
  have link1:=follow inv k G0 U0 30 0 (by decide +kernel)
  exact link0.trans (pay0.symm.trans (link1))

#print axioms chain
end CollatzConjecture.OriginalZeroDirect
