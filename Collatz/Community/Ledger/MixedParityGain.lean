import Collatz.Community.Ledger.MixedParityClock
import Collatz.Community.Ledger.MixedParityPortfolio
import Collatz.Community.Ledger.MixedPopulationGains
namespace CollatzConjecture.MixedParityGain
open Function MixedParityPortfolio MixedParityMesh MixedPopulationEndpoints
open ExactEvenGateCriterion (accepts)
set_option maxRecDepth 7000
set_option exponentiation.threshold 5000

private theorem physical {a p q n v b c d : ℕ} (np : 0 < n)
    (yes : v∈good (3^(p+48*n)) 1 (3^q) c n)
    (ap : 768 ≤ a) (pp : 0 < p) (dp : 0 < d) (sz : 2*d < b)
    (shape : b+d=2^(a+48*n)*v) (cheap : (2:ℕ)^a≤3^(p-1)) (gap : q+2*n+3≤p+48*n)
    (lo : shortcutStep^[a+48*n] b+1=3^(p+48*n)*v)
    (hi : shortcutStep^[a+48*n] (9*b-1)+c=3^q*v) :
    b<2^(a+168*n) ∧ ∀ j ≤ max 768 b.log2, b≤d*shortcutStep^[j] b ∧
      shortcutStep^[j] b≠shortcutStep^[j] (9*b-1) := by
  obtain ⟨half,cap,phase,words⟩:=MixedParityPortfolio.read np yes
  have vp : 0 < v := by omega
  have full:=MixedParityPortfolio.cover np half
  have early (h : ℕ) (clock : h≤cut n) :
      b ≤ shortcutStep^[a+48*n+h] b ∧ shortcutStep^[a+48*n+h] (9*b-1)+1 < shortcutStep^[a+48*n+h] b := by
    obtain ⟨l,u⟩:=words h clock
    have sl:=l (by omega);have su:=u (by omega)
    rw [show 3^(p+48*n)*v-1=shortcutStep^[a+48*n] b by omega] at sl
    rw [show 3^q*v-c=shortcutStep^[a+48*n] (9*b-1) by omega] at su
    exact MixedParityClock.suffix clock vp pp shape cheap gap full lo hi sl su
  have large := Nat.mul_lt_mul_of_pos_left cap (Nat.two_pow_pos (a+48*n))
  change 2^(a+48*n)*v<2^(a+48*n)*2^(120*n) at large
  rw [←shape,←pow_add,show a+48*n+120*n=a+168*n by omega] at large
  have top : b<2^(a+168*n) := by omega
  have log:=(Nat.log2_lt (by omega : b≠0)).mpr top
  refine ⟨top,?_⟩;intro j time
  by_cases before : j≤a+48*n
  · have floor:=ExactGateReflection.bound dp (show 2^j ∣ b+d by
      rw [shape];exact (pow_dvd_pow 2 before).trans (dvd_mul_right ..))
    have sep:=(early 0 (Nat.zero_le _)).2
    simp only [Nat.add_zero] at sep
    refine ⟨floor,?_⟩;intro joined
    have same : shortcutStep^[a+48*n] b=shortcutStep^[a+48*n] (9*b-1) := by
      rw [show a+48*n=(a+48*n-j)+j by omega,iterate_add_apply _ _ j b,iterate_add_apply _ _ j (9*b-1),joined]
    omega
  have rest : j-(a+48*n)≤cut n := by unfold cut;omega
  obtain ⟨floor,sep⟩:=early _ rest
  rw [show a+48*n+(j-(a+48*n))=j by omega] at floor sep
  exact ⟨floor.trans (Nat.le_mul_of_pos_left _ dp),by omega⟩

def four (m : ℕ) := good (3^(1745+48*(11*m))) 1 (3^(1110+336*m)) 17 (11*m)
def three (m : ℕ) := good (3^(545+48*m)) 1 (3^(447+32*m)) 10 m

theorem gain97 {m v : ℕ} (np : 0 < m) (mem : v∈four m) :
    b97 (8*m) v<2^(1843+1848*m) ∧ b97 (8*m) v%1152=1108 ∧
    SeparateWalletCriterion.passes (b97 (8*m) v)=false ∧ accepts (b97 (8*m) v)=true := by
  have npos : 0 < (11*m) := by omega
  have phase:=(MixedParityPortfolio.read (A:=3^(1745+48*(11*m))) (c:=1)
    (D:=3^(1110+336*m)) (z:=17) npos mem).2.2.1
  have vp : 0 < v := by omega
  have f : 1+9*(v/9)=v := by omega
  obtain ⟨row,fee,yes⟩:=MixedPopulationGains.source97 (8*m) (v/9)
  rw [f] at row fee yes
  obtain ⟨sz,origin⟩:=MixedPopulationGains.size97 (8*m) v vp
  obtain ⟨lo,hi⟩:=endpoints97 (8*m) v vp
  have eq : ExactGateNinetySeven.a (8*m)=1843+48*(11*m) := by unfold ExactGateNinetySeven.a;omega
  rw [eq] at lo hi origin
  rw [show 1745+66*(8*m)=1745+48*(11*m) by omega] at lo
  rw [show 1110+42*(8*m)=1110+336*m by omega] at hi
  obtain ⟨bound,checks⟩:=physical (a:=1843) (p:=1745) (q:=1110+336*m) (n:=(11*m))
    (d:=SeparatePilotLifts.centre 97) npos mem (by decide) (by decide) (by decide +kernel) sz origin
    (by decide +kernel) (by omega) lo hi
  rw [show 1843+168*(11*m)=1843+1848*m by omega] at bound
  exact ⟨bound,row,ExactEvenGateCriterion.old_false (B:=b97 (8*m) v) (d:=SeparatePilotLifts.centre 97) fee sz (by decide +kernel)
    (fun j hj=>(checks j hj).1) (fun j hj=>(checks j hj).2),yes⟩

theorem gain3 {m v : ℕ} (np : 0 < m) (mem : v∈three m) :
    b3 (8*m) v<2^(779+168*m) ∧ b3 (8*m) v%576=244 ∧
    SeparateWalletCriterion.passes (b3 (8*m) v)=false ∧ accepts (b3 (8*m) v)=true := by
  have npos : 0 < m := by omega
  have phase:=(MixedParityPortfolio.read (A:=3^(545+48*m)) (c:=1)
    (D:=3^(447+32*m)) (z:=10) npos mem).2.2.1
  have vp : 0 < v := by omega
  have f : 1+9*(v/9)=v := by omega
  obtain ⟨row,fee,yes⟩:=MixedPopulationGains.source3 (8*m) (v/9)
  rw [f] at row fee yes
  obtain ⟨sz,origin⟩:=MixedPopulationGains.size3 (8*m) v vp
  obtain ⟨lo,hi⟩:=endpoints3 (8*m) v vp
  have eq : ExactGateHeightThree.a (8*m)=779+48*m := by unfold ExactGateHeightThree.a;omega
  rw [eq] at lo hi origin
  rw [show 545+6*(8*m)=545+48*m by omega] at lo
  rw [show 447+4*(8*m)=447+32*m by omega] at hi
  obtain ⟨bound,checks⟩:=physical (a:=779) (p:=545) (q:=447+32*m) (n:=m)
    (d:=ExactGateHeightThree.D) npos mem (by decide) (by decide) (by decide +kernel) sz origin
    (by decide +kernel) (by omega) lo hi
  rw [show 779+168*m=779+168*m by omega] at bound
  exact ⟨bound,row,ExactEvenGateCriterion.old_false (B:=b3 (8*m) v) (d:=ExactGateHeightThree.D) fee sz (by decide +kernel)
    (fun j hj=>(checks j hj).1) (fun j hj=>(checks j hj).2),yes⟩

#print axioms gain97
#print axioms gain3
end CollatzConjecture.MixedParityGain
