import Collatz.Community.Ledger.TriplingLowerFirstHeightOneSandwich
import Collatz.Community.Ledger.TriplingLowerFirstSmallGap

namespace CollatzConjecture.TriplingLowerFirstCommonAffineGap
open TriplingAffineRoute
open private join from Collatz.Community.Ledger.TriplingLowerFirstShortTwo

/-- An affordable comparison at an affine source, using the actual original weight. -/
private theorem gate {P : ℕ→Prop} {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W)
    (g b : Form) (good : light g=true ∧ 0<g.1 ∧ g.1%9=1 ∧ g.2%9=0 ∧ g.1<19*b.1 ∧ g.2≤19*b.2)
    (i B : ℕ) (cap : 19*value b i≤B) (below : TriplingAgreementBelowWith W P B) :
    P (value g i)↔P (value (9*g.1-1,9*g.2) i) := by
  rcases good with ⟨lg,positive,init,stride,c0,c1⟩
  have gp : 0<value g i := positive.trans_le (Nat.le_add_right _ _)
  have am : value g i%9=1 := by unfold value;rw [Nat.add_mod,Nat.mul_mod,init,stride];simp
  have fee:=Nat.add_lt_add_of_lt_of_le c0 (Nat.mul_le_mul_right i c1)
  have bound : value g i<19*value b i := by dsimp [value];linarith only [fee]
  have eqn : value (9*g.1-1,9*g.2) i=9*value g i-1 := by
    dsimp [value];rw [Nat.mul_add,Nat.mul_assoc];clear * -positive;omega
  rw [eqn]
  exact below _ gp am ((light_sound hw lg i).trans_lt ((bound.trans_le cap).trans_le
    ((extendedTriplingWeight_ge B).trans (hw.1 B))))

private theorem interval {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) (x b : Form)
    (good : 0<x.1 ∧ 38*x.1<19*b.1 ∧ 38*x.2≤19*b.2)
    (i B : ℕ) (cap : 19*value b i≤B) (below : TriplingAgreementBelowWith W P B) :
    P (value x i)↔P 1 := by
  rcases good with ⟨p,c0,c1⟩
  have fee:=Nat.add_lt_add_of_lt_of_le c0 (Nat.mul_le_mul_right i c1)
  have bound : 38*value x i<19*value b i := by dsimp [value];linarith only [fee]
  exact TriplingInitialInterval38.initial_interval hp hw below (p.trans_le (Nat.le_add_right _ _))
    ((bound.trans_le cap).trans_le ((extendedTriplingWeight_ge B).trans (hw.1 B)))

private theorem leaf0 {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) (i B : ℕ) (cap : 19*value (1024,1296) i≤B)
    (lower4 : P (value (4097,5184) i)↔P 1)
    (below : TriplingAgreementBelowWith W P B) : P (value (9218,11664) i)↔P 1 := by
  have cmp:=gate hw (16390,20736) (1024,1296) (by decide) i B cap below
  exact (join hp (9218,11664) (147509,186624) 4 8 (by decide) i).trans (cmp.symm.trans ((join hp (16390,20736) (4097,5184) 5 3 (by decide) i).trans lower4))

private theorem leaf8 {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) (i B : ℕ) (cap : 19*value (376,1296) i≤B)
    (lower4 : P (value (1505,5184) i)↔P 1)
    (below : TriplingAgreementBelowWith W P B) : P (value (3386,11664) i)↔P 1 := by
  have left:=(join hp (211,729) (187,648) 0 3 (by decide) i).trans (interval hp hw (187,648) (376,1296) (by decide) i B cap below)
  have right:=(join hp (1907,6561) (1505,5184) 0 6 (by decide) i).trans lower4
  have nb:=TriplingLowerFirstHeightOneSandwich.neighbors hp (show 0<value (212,729) i by dsimp [value];omega)
  rw [show value (212,729) i-1=value (211,729) i by dsimp [value];clear * -i;omega,
    show 3*value (212,729) i-1=value (635,2187) i by dsimp [value];clear * -i;omega,
    show 9*value (212,729) i-1=value (1907,6561) i by dsimp [value];clear * -i;omega] at nb
  exact (join hp (3386,11664) (635,2187) 4 0 (by decide) i).trans (nb.elim (fun e=>e.symm.trans left) (fun e=>e.symm.trans right))

private theorem leaf4 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n))
    (i : ℕ)
     (lower9 : P (value (12133,23328) i)↔P 1)
     : P (value (12134,23328) i)↔P 1 := by
  exact (join hp (12134,23328) (12133,23328) 5 5 (by decide) i).trans lower9

private theorem leaf20 {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) (i B : ℕ) (cap : 19*value (52,2592) i≤B)
    (lower4 : P (value (209,10368) i)↔P 1)
    (below : TriplingAgreementBelowWith W P B) : P (value (470,23328) i)↔P 1 := by
  have cmp:=gate hw (118,5832) (52,2592) (by decide) i B cap below
  exact (join hp (470,23328) (1061,52488) 5 3 (by decide) i).trans (cmp.symm.trans ((join hp (118,5832) (209,10368) 0 4 (by decide) i).trans lower4))

private theorem leaf12 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n))
    (i : ℕ)
     (lower9 : P (value (6301,11664) i)↔P 1)
     : P (value (56720,104976) i)↔P 1 := by
  exact (join hp (56720,104976) (6301,11664) 4 4 (by decide) i).trans lower9

private theorem leaf2 {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) (i B : ℕ) (cap : 19*value (538,648) i≤B)
    (lower4 : P (value (2153,2592) i)↔P 1)
    (below : TriplingAgreementBelowWith W P B) : P (value (4844,5832) i)↔P 1 := by
  have cmp:=gate hw (8614,10368) (538,648) (by decide) i B cap below
  exact (join hp (4844,5832) (77525,93312) 3 7 (by decide) i).trans (cmp.symm.trans ((join hp (8614,10368) (2153,2592) 5 3 (by decide) i).trans lower4))

private theorem leaf6 {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) (i B : ℕ) (cap : 19*value (214,648) i≤B)
    (lower4 : P (value (857,2592) i)↔P 1)
    (below : TriplingAgreementBelowWith W P B) : P (value (1928,5832) i)↔P 1 := by
  have left:=(join hp (160,486) (80,243) 1 0 (by decide) i).trans (interval hp hw (80,243) (214,648) (by decide) i B cap below)
  have right:=(join hp (1448,4374) (857,2592) 0 4 (by decide) i).trans lower4
  have nb:=TriplingLowerFirstHeightOneSandwich.neighbors hp (show 0<value (161,486) i by dsimp [value];omega)
  rw [show value (161,486) i-1=value (160,486) i by dsimp [value];clear * -i;omega,
    show 3*value (161,486) i-1=value (482,1458) i by dsimp [value];clear * -i;omega,
    show 9*value (161,486) i-1=value (1448,4374) i by dsimp [value];clear * -i;omega] at nb
  exact (join hp (1928,5832) (482,1458) 2 0 (by decide) i).trans (nb.elim (fun e=>e.symm.trans left) (fun e=>e.symm.trans right))

/-- For an even b congruent to 52 modulo 81 the two smaller funded labels control
the map b ↦ 9b+2. In the one remaining residue its second iterate is funded. -/
theorem even {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {b B : ℕ} (tri : b%81=52) (parity : b%2=0)
    (cap : 19*b≤B) (lower4 : P (4*b+1)↔P 1) (lower9 : P (9*b+1)↔P 1)
    (below : TriplingAgreementBelowWith W P B) :
    (P (9*b+2)↔P 1) ∨ (b%16=12 ∧ (P (81*b+20)↔P 1)) := by
  let t:=b/81
  have bt : b=52+81*t := by dsimp [t];omega
  clear_value t
  by_cases row0 : t%16=12
  · let i:=t/16
    have eqn : b=value (1024,1296) i := by dsimp [value,i];clear * -bt row0;omega
    clear_value i
    have cc : 19*value (1024,1296) i≤B := eqn ▸ cap
    have l4 : 4*b+1=value (4097,5184) i := by rw [eqn];dsimp [value];ring

    have hit:=leaf0 hp hw i B cc (l4 ▸ lower4) below
    exact .inl (by rw [show 9*b+2=value (9218,11664) i by rw [eqn];dsimp [value];ring];exact hit)
  by_cases row8 : t%16=4
  · let i:=t/16
    have eqn : b=value (376,1296) i := by dsimp [value,i];clear * -bt row8;omega
    clear_value i
    have cc : 19*value (376,1296) i≤B := eqn ▸ cap
    have l4 : 4*b+1=value (1505,5184) i := by rw [eqn];dsimp [value];ring

    have hit:=leaf8 hp hw i B cc (l4 ▸ lower4) below
    exact .inl (by rw [show 9*b+2=value (3386,11664) i by rw [eqn];dsimp [value];ring];exact hit)
  by_cases row4 : t%32=16
  · let i:=t/32
    have eqn : b=value (1348,2592) i := by dsimp [value,i];clear * -bt row4;omega
    clear_value i

    have l9 : 9*b+1=value (12133,23328) i := by rw [eqn];dsimp [value];ring
    have hit:=leaf4 hp i (l9 ▸ lower9)
    exact .inl (by rw [show 9*b+2=value (12134,23328) i by rw [eqn];dsimp [value];ring];exact hit)
  by_cases row20 : t%32=0
  · let i:=t/32
    have eqn : b=value (52,2592) i := by dsimp [value,i];clear * -bt row20;omega
    clear_value i
    have cc : 19*value (52,2592) i≤B := eqn ▸ cap
    have l4 : 4*b+1=value (209,10368) i := by rw [eqn];dsimp [value];ring

    have hit:=leaf20 hp hw i B cc (l4 ▸ lower4) below
    exact .inl (by rw [show 9*b+2=value (470,23328) i by rw [eqn];dsimp [value];ring];exact hit)
  by_cases row12 : t%16=8
  · let i:=t/16
    have eqn : b=value (700,1296) i := by dsimp [value,i];clear * -bt row12;omega
    clear_value i

    have l9 : 9*b+1=value (6301,11664) i := by rw [eqn];dsimp [value];ring
    have hit:=leaf12 hp i (l9 ▸ lower9)
    refine .inr ⟨by clear * -bt row12;omega,?_⟩
    rw [show 81*b+20=value (56720,104976) i by rw [eqn];dsimp [value];ring]
    exact hit
  by_cases row2 : t%8=6
  · let i:=t/8
    have eqn : b=value (538,648) i := by dsimp [value,i];clear * -bt row2;omega
    clear_value i
    have cc : 19*value (538,648) i≤B := eqn ▸ cap
    have l4 : 4*b+1=value (2153,2592) i := by rw [eqn];dsimp [value];ring

    have hit:=leaf2 hp hw i B cc (l4 ▸ lower4) below
    exact .inl (by rw [show 9*b+2=value (4844,5832) i by rw [eqn];dsimp [value];ring];exact hit)
  have row6 : t%8=2 := by clear * -bt parity row0 row8 row4 row20 row12 row2;omega
  let i:=t/8
  have eqn : b=value (214,648) i := by dsimp [value,i];clear * -bt row6;omega
  clear_value i
  have cc : 19*value (214,648) i≤B := eqn ▸ cap
  have l4 : 4*b+1=value (857,2592) i := by rw [eqn];dsimp [value];ring

  have hit:=leaf6 hp hw i B cc (l4 ▸ lower4) below
  exact .inl (by rw [show 9*b+2=value (1928,5832) i by rw [eqn];dsimp [value];ring];exact hit)

open private buy terminal from Collatz.Community.Ledger.TriplingLowerFirstShortCofactor
open private residue from Collatz.Community.Ledger.TriplingLowerFirstShortCrest
private abbrev c_b : Form := (56869906763255032137326056, 58149737003040059690390169)
private abbrev c_budget : Form := (2761226471553503131153889299, 2823366561775568012263292928)
private abbrev c_L4 : Form := (227479627053020128549304225, 232598948012160238761560676)
private abbrev c_L9 : Form := (511829160869295289235934505, 523347633027360537213511521)
private abbrev c_F : Form := (511829160869295289235934506, 523347633027360537213511521)
private abbrev c_g : Form := (2621007939794926800274980850, 2679992478560402449140547584)
private abbrev c_qg : Form := (23589071458154341202474827649, 24119932307043622042264928256)
private abbrev c_sm : Form := (13651083019765243751432191, 13958294159168762755940352)
private abbrev c_lowc : Form := (2156843871317524181800810423, 2205382618189371152702204928)
private abbrev c_hi : Form := (2156843871317524181800810427, 2205382618189371152702204928)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
/-- The physical odd middle row shares the same two smaller labels and the same map. -/
theorem oddMiddle {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B c d b : ℕ}
    (phy : v=935833603+1549681956*k) (par : 2048*(2^40*v)=81*B+509)
    (shape : 512*c=3^31*v+35) (middle : 16*d=9*c+2) (chart : 32*b+10=27*d)
    (parity : b%2=0) (below : TriplingAgreementBelowWith W P B) :
    (P B↔P (9*B-1)) ∨ (b%16=12 ∧ (P (81*b+20)↔P 1)) := by
  have eqn : 58149737003040059690390169*k+35115900835240415623304299=65536*b := by linarith only [phy,shape,middle,chart]
  have kr : k%65536=64093 := residue (r:=64093) (by decide) eqn (by decide)
  let i:=k/65536
  have kk : k=64093+65536*i := by rw [←kr];exact (Nat.mod_add_div _ _).symm
  clear_value i
  have bform : b=value c_b i := by dsimp [c_b,value];linarith only [eqn,kk]
  have Bform : B=value c_budget i := by dsimp [c_budget,value];linarith only [par,phy,kk]
  have cform : c=119824659517640232322267246+122521256566076175150122496*i := by linarith only [shape,phy,kk]
  have orig:=TriplingLowerFirstSmallGap.transfer hp hw phy par shape below
  obtain ⟨_,_,fund,_,_,orig⟩:=orig
  have vl : 18*c-5=value c_lowc i := by rw [cform];dsimp [c_lowc,value];clear * -i;omega
  have vh : 18*c-1=value c_hi i := by rw [cform];dsimp [c_hi,value];clear * -i;omega
  rw [vl] at fund orig
  rw [vh] at orig
  have bud : TriplingAgreementBelowWith W P (value c_budget i) := Bform ▸ below
  have buyG:=buy hw c_budget c_g (by decide) i bud
  have fund4 := (join hp c_L4 c_g 0 59 (by decide) i).trans (buyG.trans ((join hp c_qg c_sm 52 46 (by decide) i).trans (terminal hp hw c_budget c_sm (by decide) i bud)))
  have fund9 := (join hp c_L9 c_lowc 0 10 (by decide) i).trans fund
  have l4 : 4*b+1=value c_L4 i := by rw [bform];dsimp [c_b,c_L4,value];ring
  have l9 : 9*b+1=value c_L9 i := by rw [bform];dsimp [c_b,c_L9,value];ring
  rw [←l4] at fund4
  rw [←l9] at fund9
  have tri : b%81=52 := by rw [bform];dsimp [c_b,value];clear * -i;omega
  have cap : 19*b≤B := by rw [bform,Bform];dsimp [c_b,c_budget,value];clear * -i;omega
  rcases even hp hw tri parity cap fund4 fund9 below with head|exceptional
  · have vf : 9*b+2=value c_F i := by rw [bform];dsimp [c_b,c_F,value];ring
    rw [vf] at head
    have top:=(join hp c_hi c_F 10 0 (by decide) i).trans head
    exact .inl (orig.mpr (fund.trans top.symm))
  · exact .inr exceptional

#print axioms oddMiddle

#print axioms even
end CollatzConjecture.TriplingLowerFirstCommonAffineGap
