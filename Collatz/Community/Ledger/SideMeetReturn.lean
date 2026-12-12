import Collatz.Community.Ledger.SideMeetWords
import Collatz.Community.Ledger.KeptPairLanguage

namespace CollatzConjecture.SideMeetReturn
open Function SideMeetGuards KeptPairTile KeptPairLanguage
open SideMeetWords (link contact)
open Row314RepriceLower (DirectImages)
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

structure Port where
  lane : Bool
  a : ℕ
  n : ℕ
  r : ℕ
  j : ℕ
  x : ℕ
  s : ℕ
  deriving DecidableEq

def ports : List Port := [
  ⟨false,9151936,10616832,40,43,19720286319361,22876792454961⟩,
  ⟨false,8496576,10616832,114,43,18308138636956,22876792454961⟩,
  ⟨true,21039,82944,40,36,214933830436,847288609443⟩,
  ⟨true,29231,82944,114,36,298616656060,847288609443⟩]

def c (l : Bool) := if l then 498764220562 else 357017716882
def g (l : Bool) := if l then 280554874066 else 200822465746
def d (l : Bool) := if l then 710154524980 else 508331866420
def C (l : Bool) (u : ℕ) := c l+309237645312*u
def G (l : Bool) (u : ℕ) := g l+173946175488*u
def D (l : Bool) (u : ℕ) := d l+440301256704*u
def h (l : Bool) (u : ℕ) := (if l then 1731820210 else 1239644850)+1073741824*u
def v (p : Port) (z : ℕ) := p.a+p.n*z
def seed (p : Port) (z : ℕ) := p.x+p.s*z

theorem geometry (l : Bool) (u : ℕ) : DirectImages (C l u) ∧ DirectImages (G l u) ∧
    G l u<C l u ∧ C l u=82+288*h l u ∧ C l u%576=82 ∧ G l u%576=82 ∧
    (h l u/2)%1024=345 ∧ h l u%512=178 := by
  cases l
  · refine ⟨.ray15 u,.ray13 u,?_⟩
    norm_num [C,G,g,c,h];omega
  refine ⟨.ray16 u,.ray14 u,?_⟩
  norm_num [C,G,g,c,h];omega

theorem original (l : Bool) (u : ℕ) :
    shortcutStep^[8] (C l u)=shortcutStep^[4] (G l u) ∧
    shortcutStep^[9] (9*C l u-1)=D l u ∧
    shortcutStep^[9] (9*G l u-1)=shortcutStep^[4] (9*D l u-1) := by
  have hi : 9*C l u-1=9*c l-1+9*309237645312*u := by cases l <;> norm_num [C,c] <;> omega
  have hg : 9*G l u-1=9*g l-1+9*173946175488*u := by cases l <;> norm_num [G,g] <;> omega
  have hd : 9*D l u-1=9*d l-1+9*440301256704*u := by cases l <;> norm_num [D,d] <;> omega
  rw [hi,hg,hd]
  exact ⟨contact (a:=c l) (b:=g l) (s:=309237645312) (t:=173946175488)
            (by cases l <;> decide +kernel) u,
    contact (a:=9*c l-1) (b:=d l) (s:=9*309237645312) (t:=440301256704) (j:=0)
            (by cases l <;> decide +kernel) u,
    contact (a:=9*g l-1) (b:=9*d l-1) (s:=9*173946175488) (t:=9*440301256704)
            (by cases l <;> decide +kernel) u⟩

def checkPort (p : Port) := decide (
    4≤p.j ∧ p.s%2=1 ∧ (p.r,162)∈safe ∧ h p.lane p.a%162=p.r ∧
      (1073741824*p.n)%162=0) &&
    link (D p.lane p.a) (p.x+1) (440301256704*p.n) p.s p.j 0 &&
    link (9*D p.lane p.a-1) p.x (9*(440301256704*p.n)) p.s p.j 0

theorem enter {p : Port} (mem : p∈ports) (z : ℕ) :
    4≤p.j ∧ Odd p.s ∧ Free (h p.lane (v p z)) ∧
    shortcutStep^[p.j] (D p.lane (v p z))=seed p z+1 ∧
    shortcutStep^[p.j] (9*D p.lane (v p z)-1)=seed p z := by
  have test : ports.all checkPort=true := by decide +kernel
  have ok:=List.all_eq_true.mp test p mem
  simp only [checkPort,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨sz,odd,good,hr,step⟩,lo⟩,hi⟩:=ok
  have phase : h p.lane (v p z)%162=p.r := by
    rw [show h p.lane (v p z)=h p.lane p.a+1073741824*p.n*z by unfold h v;ring,
      Nat.add_mod,Nat.mul_mod (1073741824*p.n),step,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod,hr]
  have bin:=(geometry p.lane (v p z)).2.2.2.2.2.2.2
  have e : D p.lane (v p z)=D p.lane p.a+440301256704*p.n*z := by unfold D v;ring
  have pos : 0<D p.lane p.a := by unfold D d;split <;> omega
  have f : 9*D p.lane (v p z)-1=9*D p.lane p.a-1+9*(440301256704*p.n)*z := by
    rw [e,mul_add,←mul_assoc];omega
  refine ⟨sz,Nat.odd_iff.mpr odd,excluded phase (certified good) (by omega) (by omega),?_,?_⟩
  · rw [e,contact lo z,iterate_zero_apply];unfold seed;omega
  rw [f];exact contact hi z

theorem words {p : Port} (mem : p∈ports) (w : List Tile) (hw : ∀ t∈w,t∈loops)
    {f : Tile} (hf : f∈exits) :
    ∃ r, r<2^bits (w++[f]) ∧ ∀ i : ℕ,
      let u:=v p (r+2^bits (w++[f])*i)
      let j:=bits (w++[f])+p.j
      Free (h p.lane u) ∧ shortcutStep^[j+9] (9*C p.lane u-1)=
        shortcutStep^[j+5] (9*G p.lane u-1) := by
  have reg : Regular (w++[f]) := by
    have r:=regular (e:=⟨2296,13,205,729⟩) (w:=w) (f:=f) ⟨by decide,hw,hf⟩
    exact fun _ m => r _ (List.mem_cons_of_mem _ m)
  obtain ⟨r,sm,fit⟩:=KeptPairLanguage.lift _ reg p.x p.s (enter mem 0).2.1
  refine ⟨r,sm,?_⟩
  intro i
  let z:=r+2^bits (w++[f])*i
  let u:=v p z
  let j:=bits (w++[f])+p.j
  obtain ⟨sz,_,free,lo,hi⟩:=enter mem z
  obtain ⟨y,a⟩:=consecutive hw hf (fit i)
  have meet : shortcutStep^[j] (D p.lane u)=shortcutStep^[j] (9*D p.lane u-1) := by
    unfold j u
    rw [iterate_add_apply,lo,iterate_add_apply shortcutStep _ p.j (9*D p.lane (v p z)-1),hi]
    exact a.2.2.trans a.2.1.symm
  refine ⟨free,?_⟩
  change shortcutStep^[j+9] (9*C p.lane u-1)=shortcutStep^[j+5] (9*G p.lane u-1)
  rw [iterate_add_apply,(original ..).2.1,meet,show j+5=j-4+9 by unfold j;omega,
    iterate_add_apply shortcutStep (j-4) 9,(original ..).2.2,←iterate_add_apply,
    show j-4+4=j by unfold j;omega]

#print axioms original
#print axioms geometry
#print axioms enter
#print axioms words
end CollatzConjecture.SideMeetReturn
