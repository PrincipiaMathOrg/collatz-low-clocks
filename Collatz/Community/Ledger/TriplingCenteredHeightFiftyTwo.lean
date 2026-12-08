import Collatz.Community.Ledger.TriplingLowerFirstHeightOneSandwich

namespace CollatzConjecture.TriplingCenteredHeightFiftyTwo
open TriplingAffineRoute
open private join from Collatz.Community.Ledger.TriplingLowerFirstShortTwo
open private buy terminal from Collatz.Community.Ledger.TriplingLowerFirstShortCofactor
open private residue from Collatz.Community.Ledger.TriplingLowerFirstShortCrest
open private geometry from Collatz.Community.Ledger.TriplingLowerFirstTernaryReturn
private abbrev f_b : Form := (114570594170746988940990365066236683135645715, 813780006114737060826476691366658485289746432)
private abbrev f_qB : Form := (1031135347536722900468913285596130148220811434, 7324020055032633547438290222299926367607717888)
private abbrev f_sm : Form := (72011808581095353305718814678716514303, 511490495895671007125736778413901873152)
private abbrev f_v : Form := (4121244735624476842259609008663, 29272664512489089151145821077504)
private abbrev f_g : Form := (26214271555986533845676570128653183239104354, 186196556119204531752349812895503516587550912)
private abbrev f_qgo : Form := (235928444003878804611089131157878649151939185, 1675769005072840785771148316059531649287958208)
private abbrev f_gate : Form := (113264781292095961781846117730824771554246636, 804504987336448682951814852243203355813347328)
private abbrev f_upper : Form := (1019383031628863656036615059577422943988219723, 7240544886028038146566333670188830202320125952)
private abbrev f_vgrade : Form := (72011808581095353305718814678716514303, 511490495895671007125736778413901873152)
private abbrev f_N : Form := (298596936942409112085909681621690165332923040, 2120895147045314119491609587512844743630072107)
private abbrev f_zD : Form := (33177437438045456898434409069076685036991449, 235655016338368235499067731945871638181119123)
private abbrev f_lowD : Form := (33177437438045456898434409069076685036991448, 235655016338368235499067731945871638181119123)
private abbrev f_mid : Form := (99532312314136370695303227207230055110974346, 706965049015104706497203195837614914543357369)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
/-- The two smaller comparisons prove the centered height-52 chart in both binary phases. -/
theorem agreement {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B q : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (center : 75557863725914323419136*q=67585198634817523235520443624317923*v+11687198772899626653851)
    (below : TriplingAgreementBelowWith W P B) : P B↔P (9*B-1) := by
  have eqn : 26183890704263137277674192438430182020124347*k+15812124986972991004261250383969179981305105=18889465931478580854784*q := by linarith only [physical,center]
  have kr : k%18889465931478580854784=2659413255518654849885 := residue (r:=2659413255518654849885) (by decide) eqn (by decide)
  let i:=k/18889465931478580854784
  have kk : k=2659413255518654849885+18889465931478580854784*i := by rw [←kr];exact (Nat.mod_add_div _ _).symm
  clear_value i
  have bb : B=value f_b i := by dsimp [f_b,value];linarith only [physical,parent,kk]
  have pr : TriplingAgreementBelowWith W P (value f_b i) := bb ▸ below
  have buy_g:=buy hw f_b f_g (by decide) i pr
  have fund_lowD : P (value f_lowD i)↔P 1 :=
    (join hp f_qgo f_lowD 6 0 (by decide) i).symm.trans (buy_g.symm.trans
      ((join hp f_g f_sm 4 41 (by decide) i).trans (terminal hp hw f_b f_sm (by decide) i pr)))
  have buy_gate:=buy hw f_b f_gate (by decide) i pr
  have fund_N : P (value f_N i)↔P 1 :=
    (join hp f_upper f_N 62 0 (by decide) i).symm.trans (buy_gate.symm.trans
      ((join hp f_gate f_vgrade 60 41 (by decide) i).trans (terminal hp hw f_b f_vgrade (by decide) i pr)))

  have pos : 0<value f_zD i := by dsimp [f_zD,value];clear * -i;omega
  have nb:=TriplingLowerFirstHeightOneSandwich.neighbors hp pos
  have lo : value f_zD i-1=value f_lowD i := by dsimp [f_zD,f_lowD,value];clear * -i;omega
  have mi : 3*value f_zD i-1=value f_mid i := by dsimp [f_zD,f_mid,value];clear * -i;omega
  have hi : 9*value f_zD i-1=value f_N i := by dsimp [f_zD,f_N,value];clear * -i;omega
  rw [lo,mi,hi] at nb
  have mid : P (value f_mid i)↔P 1 := nb.elim (fun e=>e.symm.trans fund_lowD) (fun e=>e.symm.trans fund_N)
  have qb : 9*B-1=value f_qB i := by rw [bb];dsimp [f_b,f_qB,value];clear * -i;omega
  rw [qb,bb]
  have left:=(join hp f_b f_mid 127 0 (by decide) i).trans mid
  have right:=(join hp f_qB f_v 51 0 (by decide) i).trans (terminal hp hw f_b f_v (by decide) i pr)
  exact left.trans right.symm

#print axioms agreement
end CollatzConjecture.TriplingCenteredHeightFiftyTwo
