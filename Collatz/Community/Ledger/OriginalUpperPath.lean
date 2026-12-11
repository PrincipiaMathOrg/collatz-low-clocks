import Collatz.Community.Ledger.MersenneFiveWords
import Collatz.Community.Ledger.PredecessorMixedPhase
namespace CollatzConjecture.OriginalUpperPath
open MersenneFiveWords (Form val normal)
open MixedNamedEvenHelper (a B)
open private follow from Collatz.Community.Ledger.MersenneFiveWords
open private evaluate sound from Collatz.Community.Ledger.PredecessorMixedPhase
set_option maxHeartbeats 4000000
set_option maxRecDepth 48000

def index (u : ℕ) := 53900+59049*u
def scale (k : ℕ) := 2^192*(1338259+4782969*k)

theorem coordinate (u : ℕ) : ∃ k,2^(a (9*index u))=scale k := by
  have b:=sound 4782969 48 2911178 (by decide +kernel)
  have d:=sound 4782969 48 3188646 (by decide +kernel)
  rw [show evaluate 4782969 48 2911178=1338259 by decide +kernel] at b
  rw [show evaluate 4782969 48 3188646=1 by decide +kernel] at d
  have e : a (9*index u)-192=2911178+3188646*u := by unfold a index;omega
  have h : 2^(a (9*index u)-192) ≡ 1338259 [MOD 4782969] := by
    rw [e,pow_add,pow_mul];simpa using b.symm.mul (d.symm.pow u)
  change _%4782969=1338259%4782969 at h
  let z:=2^(a (9*index u)-192)
  have split:=Nat.mod_add_div z 4782969
  change z%4782969=1338259 at h;rw [h] at split
  use z/4782969;unfold scale
  rw [split,←pow_add];congr 1;unfold a index;omega

def B0 : Form := (8400387891296844012330119717712468450346722094752994363193688052,30023183010200697106322901901730149030558666917852698690111668224)
def U0 : Form := (75603491021671596110971077459412216053120498852776949268743192467,270208647091806273956906117115571341275028002260674288211005014016)
def Ma0 : Form := (262512121603026375385316241178514639073335065461031073849802751,938224469068771784572590684429067157204958341182896834065989632)
def Mb0 : Form := (525024243206052750770632482357029278146670130922062147699605503,1876448938137543569145181368858134314409916682365793668131979264)
def G1 : Form := (5600258594197896008220079811808312300231148063168662908795792020,20015455340133798070881934601153432687039111278568465793407778816)
def H1 : Form := (50402327347781064073980718306274810702080332568517966179162128179,180139098061204182637937411410380894183352001507116192140670009344)
def G2 : Form := (4725218188854474756935692341213263503320031178298559329296449492,16888040443237892122306632319723208829689250141292143013187813376)
def H2 : Form := (42526963699690272812421231070919371529880280604687033963668045427,151992363989141029100759690877508879467203251271629287118690320384)
def G3 : Form := (7568885873309133027406024768237358848945977675980675722537598932,27051375329122023978138138342212884065329875531498474196661436416)
def H3 : Form := (68119972859782197246654222914136229640513799083826081502838390387,243462377962098215803243245079915956587968879783486267769952927744)
def Ma4 : Form := (1025437975011821778848891567103572808880215099457152632225791,3664939332299889783486682361051043582831868520245690758070272)
def Mb4 : Form := (2050875950023643557697783134207145617760430198914305264451583,7329878664599779566973364722102087165663737040491381516140544)
def G5 : Form := (2800129297098948004110039905904156150115574031584331454397895988,10007727670066899035440967300576716343519555639284232896703889408)
def H5 : Form := (25201163673890532036990359153137405351040166284258983089581063891,90069549030602091318968705705190447091676000753558096070335004672)
def Ma6 : Form := (65628030400756593846329060294628659768333766365257768462450687,234556117267192946143147671107266789301239585295724208516497408)
def Mb6 : Form := (131256060801513187692658120589257319536667532730515536924901375,469112234534385892286295342214533578602479170591448417032994816)
def G7 : Form := (8287321766202155561081161985168691649487680163205055516398042907,29619082031781708758789445286032309089689245581404437540274962432)
def H7 : Form := (74585895895819400049730457866518224845389121468845499647582386162,266571738286035378829105007574290781807203210232639937862474661888)

def gates : List Form := [G1,G2,G3,G5,G7]
private theorem row1 (k : ℕ) : normal (val k G1) ∧ 0<val k G1 ∧ val k G1%9=1 ∧ val k G1<val k B0 := by
  unfold val G1 B0;refine ⟨Or.inl ⟨by omega,?_,by omega⟩,by omega,by omega,by omega⟩
  rintro ⟨j,hj⟩;omega
private theorem row2 (k : ℕ) : normal (val k G2) ∧ 0<val k G2 ∧ val k G2%9=1 ∧ val k G2<val k B0 := by
  unfold val G2 B0;refine ⟨Or.inl ⟨by omega,?_,by omega⟩,by omega,by omega,by omega⟩
  rintro ⟨j,hj⟩;omega
private theorem row3 (k : ℕ) : normal (val k G3) ∧ 0<val k G3 ∧ val k G3%9=1 ∧ val k G3<val k B0 := by
  unfold val G3 B0;refine ⟨Or.inl ⟨by omega,?_,by omega⟩,by omega,by omega,by omega⟩
  rintro ⟨j,hj⟩;omega
private theorem row5 (k : ℕ) : normal (val k G5) ∧ 0<val k G5 ∧ val k G5%9=1 ∧ val k G5<val k B0 := by
  unfold val G5 B0;refine ⟨Or.inl ⟨by omega,?_,by omega⟩,by omega,by omega,by omega⟩
  rintro ⟨j,hj⟩;omega
private theorem row7 (k : ℕ) : normal (val k G7) ∧ 0<val k G7 ∧ val k G7%9=1 ∧ val k G7<val k B0 := by
  unfold val G7 B0;refine ⟨Or.inr ⟨by omega,?_,by omega⟩,by omega,by omega,by omega⟩
  rintro ⟨j,hj⟩;omega

theorem prices (k : ℕ) (g : Form) (mem : g∈gates) : normal (val k g) ∧ 0<val k g ∧ val k g%9=1 ∧ val k g<val k B0 := by
  simp only [gates,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact row1 k
  · exact row2 k
  · exact row3 k
  · exact row5 k
  · exact row7 k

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
  have vMa4 : val k Ma4=2^(a0-13)-1 := by rw [←fac 13 (by unfold a0 a index;omega)];unfold val Ma4 scale;omega
  have vMb4 : val k Mb4=2^(a0-12)-1 := by rw [←fac 12 (by unfold a0 a index;omega)];unfold val Mb4 scale;omega
  have free4:=odd (a0-13) (by unfold a0 a index;omega)
  rw [show a0-13+1=a0-12 by unfold a0 a index;omega,←vMb4,←vMa4] at free4
  have vMa6 : val k Ma6=2^(a0-7)-1 := by rw [←fac 7 (by unfold a0 a index;omega)];unfold val Ma6 scale;omega
  have vMb6 : val k Mb6=2^(a0-6)-1 := by rw [←fac 6 (by unfold a0 a index;omega)];unfold val Mb6 scale;omega
  have free6:=odd (a0-7) (by unfold a0 a index;omega)
  rw [show a0-7+1=a0-6 by unfold a0 a index;omega,←vMb6,←vMa6] at free6
  have pay1:=paid G1 (by simp [gates])
  rw [show 9*val k G1-1=val k H1 by unfold val G1 H1;omega] at pay1
  have pay2:=paid G2 (by simp [gates])
  rw [show 9*val k G2-1=val k H2 by unfold val G2 H2;omega] at pay2
  have pay3:=paid G3 (by simp [gates])
  rw [show 9*val k G3-1=val k H3 by unfold val G3 H3;omega] at pay3
  have pay5:=paid G5 (by simp [gates])
  rw [show 9*val k G5-1=val k H5 by unfold val G5 H5;omega] at pay5
  have pay7:=paid G7 (by simp [gates])
  rw [show 9*val k G7-1=val k H7 by unfold val G7 H7;omega] at pay7
  have link0:=follow inv k B0 Mb0 5 1 (by decide +kernel)
  have link1:=follow inv k Ma0 G1 0 6 (by decide +kernel)
  have link2:=follow inv k H1 G2 14 9 (by decide +kernel)
  have link3:=follow inv k H2 H3 32 20 (by decide +kernel)
  have link4:=follow inv k G3 Mb4 7 11 (by decide +kernel)
  have link5:=follow inv k Ma4 H5 11 24 (by decide +kernel)
  have link6:=follow inv k G5 Ma6 8 1 (by decide +kernel)
  have link7:=follow inv k Mb6 H7 4 29 (by decide +kernel)
  have link8:=follow inv k G7 U0 19 0 (by decide +kernel)
  exact link0.trans (free0.symm.trans (link1.trans (pay1.trans (link2.trans (pay2.trans (link3.trans (pay3.symm.trans (link4.trans (free4.symm.trans (link5.trans (pay5.symm.trans (link6.trans (free6.trans (link7.trans (pay7.symm.trans (link8))))))))))))))))

#print axioms chain
end CollatzConjecture.OriginalUpperPath
