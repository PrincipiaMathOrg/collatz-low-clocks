import Collatz.Community.Ledger.TriplingLowerFirstHeightOneSandwich

namespace CollatzConjecture.TriplingCenteredComparison
open TriplingAffineRoute
open private label from Collatz.Community.Ledger.TriplingLowerFirstEvenFour
open private join from Collatz.Community.Ledger.TriplingLowerFirstShortTwo
open private buy terminal from Collatz.Community.Ledger.TriplingLowerFirstShortCofactor
open private residue from Collatz.Community.Ledger.TriplingLowerFirstShortCrest
open private geometry from Collatz.Community.Ledger.TriplingLowerFirstTernaryReturn

/-- A variable-length ordinary merger for z and 3z+8. -/
theorem plusEight {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n))
    {z x h u : ℕ} (scale : z=4*x) (lift : x+1=2^h*u) (up : 0<u)
    (phase : (3^h*u)%4=3) : P z↔P (3*z+8) := by
  have a:=label hp (adaptive_odd_shift h u up)
  have b:=label hp (adaptive_odd_shift h (3*u) (Nat.mul_pos (by decide) up))
  have f:=adaptive_free_phase hp phase
  have l : 2^h*u-1=x := by clear * -lift;omega
  have r : 2^h*(3*u)-1=3*x+2 := by
    rw [show 2^h*(3*u)=3*(2^h*u) by ring,←lift];omega
  rw [l] at a
  rw [r,show 3^h*(3*u)=3*(3^h*u) by ring] at b
  have h₁:=label hp (shortcutFork_halvings 2 x)
  have h₂:=label hp (shortcutFork_halvings 2 (3*x+2))
  change P (4*x)↔P x at h₁
  change P (4*(3*x+2))↔P (3*x+2) at h₂
  rw [scale,show 3*(4*x)+8=4*(3*x+2) by ring]
  exact h₁.trans (a.trans (f.trans (b.symm.trans h₂.symm)))

/-- One purchased comparison transfers between two affine sites in both charts. -/
theorem transfer {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n))
    {A g q h u : ℕ} (gate : 9*g+14=16*A) (purchased : P g↔P (9*g-1))
    (quarter : A=4*q) (lift : 9*q-1=2^h*u) (up : 0<u)
    (phase : (3^h*u)%4=3) : P A↔P (27*A-16) := by
  let n:=g/16
  have gp : g=2+16*n := by dsimp [n];clear * -gate;omega
  have ap : A=2+9*n := by clear * -gate gp;omega
  clear_value n
  have low:=join hp (2,16) (2,9) 4 0 (by decide) n
  have high:=join hp (17,144) (10,81) 4 0 (by decide) n
  have p : P A↔P (9*A-8) := by
    have l : P g↔P A := by rw [gp,ap];exact low
    have l' : 9*g-1=value (17,144) n := by dsimp [value];clear * -gp;omega
    have r' : 9*A-8=value (10,81) n := by dsimp [value];clear * -ap;omega
    rw [l'] at purchased
    rw [r']
    exact l.symm.trans (purchased.trans high)
  have zs : 9*A-8=4*(9*q-2) := by clear * -ap quarter;omega
  have ls : (9*q-2)+1=2^h*u := by clear * -ap quarter lift;omega
  have t:=plusEight hp zs ls up phase
  rw [show 3*(9*A-8)+8=27*A-16 by clear * -ap;omega] at t
  exact p.trans t

private abbrev p_b : Form := (2055384831109611128088066067, 2823366561775568012263292928)
private abbrev p_v : Form := (73934712272407, 101559956668416)
private abbrev p_qB : Form := (18498463479986500152792594602, 25410299055980112110369636352)
private abbrev p_a : Form := (169329890049980068858914056, 232598948012160238761560676)
private abbrev p_g : Form := (301030915644409011304736098, 413509240910507091131663424)
private abbrev p_q : Form := (42332472512495017214728514, 58149737003040059690390169)
private abbrev p_z : Form := (4571907031349461859190679496, 6280171596328326446562138252)
private abbrev p_big : Form := (6584658143022538384465723375, 9044974615141358265849348096)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
/-- The middle signed doubling row with 8A+2=27d. -/
theorem oddMiddle {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B A q h u : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (chart : 65536*A=150094635296999121*v+19769)
    (quarter : A=4*q) (lift : 9*q-1=2^h*u) (up : 0<u) (phase : (3^h*u)%4=3)
    (below : TriplingAgreementBelowWith W P B) : P B↔P (9*B-1) := by
  have eqn : 58149737003040059690390169*k+35115900835240415623320683=65536*q := by linarith only [physical,chart,quarter]
  have kr : k%65536=47709 := residue (r:=47709) (by decide) eqn (by decide)
  let i:=k/65536
  have kk : k=47709+65536*i := by rw [←kr];exact (Nat.mod_add_div _ _).symm
  clear_value i
  have bb : B=value p_b i := by dsimp [p_b,value];linarith only [physical,parent,kk]
  have aa : A=value p_a i := by dsimp [p_a,value];linarith only [physical,chart,kk]
  have pr : TriplingAgreementBelowWith W P (value p_b i) := bb ▸ below
  have g:=buy hw p_b p_g (by decide) i pr
  have gg : 9*(value p_g i)+14=16*A := by rw [aa];dsimp [p_a,p_g,value];clear * -i;omega
  have qg : P (value p_g i)↔P (9*(value p_g i)-1) := by
    change P (value p_g i)↔P (value (2709278240799681101742624881,3721583168194563820184970816) i) at g
    rw [show 9*(value p_g i)-1=value (2709278240799681101742624881,3721583168194563820184970816) i by dsimp [p_g,value];clear * -i;omega]
    exact g
  have tr:=transfer hp gg qg quarter lift up phase
  have zz : 27*A-16=value p_z i := by rw [aa];dsimp [p_a,p_z,value];clear * -i;omega
  have acon:=join hp p_a p_q 2 0 (by decide) i
  have fund:=terminal hp hw p_b p_q (by decide) i pr
  rw [zz,aa] at tr
  have paid:=tr.symm.trans (acon.trans fund)
  have tern : (2^40*v)%729=1 := by rw [physical,Nat.mul_add,←Nat.mul_assoc,Nat.add_mod,Nat.mul_mod (2^40*1549681956)];norm_num
  apply (geometry hp hw tern (show 16∣2^40*v from ⟨2^36*v,by ring⟩) parent (le_refl B) below).mpr
  have vv : v=value p_v i := by dsimp [p_v,value];linarith only [physical,kk]
  rw [show 81*(2^40*v)-17=value p_big i by rw [vv];dsimp [p_big,p_v,value];clear * -i;omega]
  exact (join hp p_big p_z 56 0 (by decide) i).trans paid
private abbrev j_b : Form := (114570594170746988940990365066236683135645715, 813780006114737060826476691366658485289746432)
private abbrev j_v : Form := (4121244735624476842259609008663, 29272664512489089151145821077504)
private abbrev j_qB : Form := (1031135347536722900468913285596130148220811434, 7324020055032633547438290222299926367607717888)
private abbrev j_a : Form := (14745527750242425288193070697367415571996200, 104735562817052549110696769753720728080497388)
private abbrev j_g : Form := (26214271555986533845676570128653183239104354, 186196556119204531752349812895503516587550912)
private abbrev j_q : Form := (3686381937560606322048267674341853892999050, 26183890704263137277674192438430182020124347)
private abbrev j_z : Form := (398129249256545482781212908828920220443897384, 2827860196060418825988812783350459658173429476)
private abbrev j_big : Form := (367039877126108884004803606054481874049302511, 2607036435604877859415289830105784336907239424)
private abbrev j_sm : Form := (72011808581095353305718814678716514303, 511490495895671007125736778413901873152)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
/-- The height-52 row with 64A=3^37u+11 for the physical odd cofactor u. -/
theorem heightFiftyTwo {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B A q h u : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (chart : 18889465931478580854784*A=67585198634817523235520443624317923*v+11687198772899626653851)
    (quarter : A=4*q) (lift : 9*q-1=2^h*u) (up : 0<u) (phase : (3^h*u)%4=3)
    (below : TriplingAgreementBelowWith W P B) : P B↔P (9*B-1) := by
  have eqn : 26183890704263137277674192438430182020124347*k+15812124986972991004261250383969179981305105=18889465931478580854784*q := by linarith only [physical,chart,quarter]
  have kr : k%18889465931478580854784=2659413255518654849885 := residue (r:=2659413255518654849885) (by decide) eqn (by decide)
  let i:=k/18889465931478580854784
  have kk : k=2659413255518654849885+18889465931478580854784*i := by rw [←kr];exact (Nat.mod_add_div _ _).symm
  clear_value i
  have bb : B=value j_b i := by dsimp [j_b,value];linarith only [physical,parent,kk]
  have aa : A=value j_a i := by dsimp [j_a,value];linarith only [physical,chart,kk]
  have pr : TriplingAgreementBelowWith W P (value j_b i) := bb ▸ below
  have g:=buy hw j_b j_g (by decide) i pr
  have gg : 9*(value j_g i)+14=16*A := by rw [aa];dsimp [j_a,j_g,value];clear * -i;omega
  have qg : P (value j_g i)↔P (9*(value j_g i)-1) := by
    change P (value j_g i)↔P (value (235928444003878804611089131157878649151939185,1675769005072840785771148316059531649287958208) i) at g
    rw [show 9*(value j_g i)-1=value (235928444003878804611089131157878649151939185,1675769005072840785771148316059531649287958208) i by dsimp [j_g,value];clear * -i;omega]
    exact g
  have tr:=transfer hp gg qg quarter lift up phase
  have zz : 27*A-16=value j_z i := by rw [aa];dsimp [j_a,j_z,value];clear * -i;omega
  have acon:=join hp j_a j_sm 0 41 (by decide) i
  have fund:=terminal hp hw j_b j_sm (by decide) i pr
  rw [zz,aa] at tr
  have paid:=tr.symm.trans (acon.trans fund)
  have qb : 9*B-1=value j_qB i := by rw [bb];dsimp [j_b,j_qB,value];clear * -i;omega
  rw [qb,bb]
  have left:=(join hp j_b j_z 125 0 (by decide) i).trans paid
  have right:=(join hp j_qB j_v 51 0 (by decide) i).trans
    (terminal hp hw j_b j_v (by decide) i pr)
  exact left.trans right.symm

#print axioms plusEight
#print axioms transfer
#print axioms oddMiddle
#print axioms heightFiftyTwo
end CollatzConjecture.TriplingCenteredComparison
