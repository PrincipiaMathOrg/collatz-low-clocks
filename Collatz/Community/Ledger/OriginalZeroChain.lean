import Collatz.Community.Ledger.MersenneFiveWords
import Collatz.Community.Ledger.PredecessorMixedPhase
namespace CollatzConjecture.OriginalZeroChain
open MersenneFiveWords (Form val normal)
open MixedNamedEvenHelper (a B)
open private follow from Collatz.Community.Ledger.MersenneFiveWords
open private evaluate sound from Collatz.Community.Ledger.PredecessorMixedPhase
set_option maxHeartbeats 4000000
set_option maxRecDepth 48000

def index (u : ℕ) := 18090783+43046721*u
def scale (k : ℕ) := 2^192*(3075166840+3486784401*k)

theorem coordinate (u : ℕ) : ∃ k,2^(a (9*index u))=scale k := by
  have b:=sound 3486784401 48 976902860 (by decide +kernel)
  have d:=sound 3486784401 48 2324522934 (by decide +kernel)
  rw [show evaluate 3486784401 48 976902860=3075166840 by decide +kernel] at b
  rw [show evaluate 3486784401 48 2324522934=1 by decide +kernel] at d
  have e : a (9*index u)-192=976902860+2324522934*u := by unfold a index;omega
  have h : 2^(a (9*index u)-192) ≡ 3075166840 [MOD 3486784401] := by
    rw [e,pow_add,pow_mul];simpa using b.symm.mul (d.symm.pow u)
  change _%3486784401=3075166840%3486784401 at h
  let z:=2^(a (9*index u)-192)
  have split:=Nat.mod_add_div z 3486784401
  change z%3486784401=3075166840 at h;rw [h] at split
  use z/3486784401;unfold scale
  rw [split,←pow_add];congr 1;unfold a index;omega

def B0 : Form := (19303135107967575262613690839470942196579605508709260506673331568628,21886900414436308190509395486361278643277268183114617345091406135296)
def U0 : Form := (173728215971708177363523217555238479769216449578383344560059984117651,196982103729926773714584559377251507789495413648031556105822655217664)
def Ma0 : Form := (603222972123986726956677838733466943643112672147164390833541611519,683965637951134630953418608948789957602414630722331792034106441728)
def Mb0 : Form := (1206445944247973453913355677466933887286225344294328781667083223039,1367931275902269261906837217897579915204829261444663584068212883456)
def G1 : Form := (12868756738645050175075793892980628131053070339139507004448887712404,14591266942957538793672930324240852428851512122076411563394270756864)
def H1 : Form := (115818810647805451575682145036825653179477633052255563040039989411635,131321402486617849143056372918167671859663609098687704070548436811776)
def G2 : Form := (10858013498231761085220201097202404985576028098648959035003749007316,12311381483120423357161534961078219236843463353001972256613915951104)
def H2 : Form := (97722121484085849766981809874821644870184252887840631315033741065843,110802433348083810214453814649703973131591170177017750309525243559936)
def G3 : Form := (17392438125463521601594174657896723415616289149227495173012596981716,19720452614929955480062702851473192483625479262462387689366187147264)
def H3 : Form := (156531943129171694414347571921070510740546602343047456557113372835443,177484073534369599320564325663258732352629313362161489204295684325376)
def G4 : Form := (13374733711971762285484147051232505070965640242714376202058964420603,15164970000272234884500195986448542253920893737679072020620780765184)
def H4 : Form := (120372603407745860569357323461092545638690762184429385818530679785426,136484730002450113960501763878036880285288043639111648185587026886656)

def gates : List Form := [G1,G2,G3,G4]
private theorem row1 (k : ℕ) : normal (val k G1) ∧ 0<val k G1 ∧ val k G1%9=1 ∧ val k G1<val k B0 := by
  unfold val G1 B0;refine ⟨Or.inl ⟨by omega,?_,by omega⟩,by omega,by omega,by omega⟩
  rintro ⟨j,hj⟩;omega
private theorem row2 (k : ℕ) : normal (val k G2) ∧ 0<val k G2 ∧ val k G2%9=1 ∧ val k G2<val k B0 := by
  unfold val G2 B0;refine ⟨Or.inl ⟨by omega,?_,by omega⟩,by omega,by omega,by omega⟩
  rintro ⟨j,hj⟩;omega
private theorem row3 (k : ℕ) : normal (val k G3) ∧ 0<val k G3 ∧ val k G3%9=1 ∧ val k G3<val k B0 := by
  unfold val G3 B0;refine ⟨Or.inl ⟨by omega,?_,by omega⟩,by omega,by omega,by omega⟩
  rintro ⟨j,hj⟩;omega
private theorem row4 (k : ℕ) : normal (val k G4) ∧ 0<val k G4 ∧ val k G4%9=1 ∧ val k G4<val k B0 := by
  unfold val G4 B0;refine ⟨Or.inr ⟨by omega,?_,by omega⟩,by omega,by omega,by omega⟩
  rintro ⟨j,hj⟩;omega

theorem prices (k : ℕ) (g : Form) (mem : g∈gates) : normal (val k g) ∧ 0<val k g ∧ val k g%9=1 ∧ val k g<val k B0 := by
  simp only [gates,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact row1 k
  · exact row2 k
  · exact row3 k
  · exact row4 k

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
  have vMa0 : val k Ma0=2^(a0-5)-1 := by rw [←fac 5 (by unfold a0 a index;omega)];unfold val Ma0 scale;omega
  have vMb0 : val k Mb0=2^(a0-4)-1 := by rw [←fac 4 (by unfold a0 a index;omega)];unfold val Mb0 scale;omega
  have free0:=odd (a0-5) (by unfold a0 a index;omega)
  rw [show a0-5+1=a0-4 by unfold a0 a index;omega,←vMb0,←vMa0] at free0
  have pay1:=paid G1 (by simp [gates])
  rw [show 9*val k G1-1=val k H1 by unfold val G1 H1;omega] at pay1
  have pay2:=paid G2 (by simp [gates])
  rw [show 9*val k G2-1=val k H2 by unfold val G2 H2;omega] at pay2
  have pay3:=paid G3 (by simp [gates])
  rw [show 9*val k G3-1=val k H3 by unfold val G3 H3;omega] at pay3
  have pay4:=paid G4 (by simp [gates])
  rw [show 9*val k G4-1=val k H4 by unfold val G4 H4;omega] at pay4
  have link0:=follow inv k B0 Mb0 5 1 (by decide +kernel)
  have link1:=follow inv k Ma0 G1 0 6 (by decide +kernel)
  have link2:=follow inv k H1 G2 14 9 (by decide +kernel)
  have link3:=follow inv k H2 H3 32 20 (by decide +kernel)
  have link4:=follow inv k G3 G4 11 55 (by decide +kernel)
  have link5:=follow inv k H4 U0 36 8 (by decide +kernel)
  exact link0.trans (free0.symm.trans (link1.trans (pay1.trans (link2.trans (pay2.trans (link3.trans (pay3.symm.trans (link4.trans (pay4.trans (link5))))))))))

#print axioms chain
end CollatzConjecture.OriginalZeroChain
