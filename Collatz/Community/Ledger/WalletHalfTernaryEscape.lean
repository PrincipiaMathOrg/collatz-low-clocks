import Collatz.Community.Ledger.WalletTernaryEscape
import Collatz.Community.Ledger.WalletSoleLockPurchases
namespace CollatzConjecture.WalletHalfTernaryEscape
open private short combine from Collatz.Community.Ledger.WalletSoleLockPurchases
local notation "T" => shortcutStep
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
def B (t : ℕ) := 256978+497664*t
def O (t : ℕ) := 1156402+2239488*t
def Y (t : ℕ) := 823259+1594323*t
private theorem buyer (t : ℕ) : T^[11] (2312801+4478976*t)=Y t :=by
  have p8:=short (a:=2312801) (s:=4478976) (j:=8) (b:=2195356) (z:=4251528) (by decide +kernel)
  have p11:=short (a:=2195356) (s:=4251528) (j:=3) (b:=823259) (z:=1594323) (by decide +kernel)
  exact ((combine p8 p11) t).trans (by unfold Y;ring)
private theorem owner (t : ℕ) : T^[10] (10407617+20155392*t)=Y t :=by
  have p8:=short (a:=10407617) (s:=20155392) (j:=8) (b:=3293036) (z:=6377292) (by decide +kernel)
  have p10:=short (a:=3293036) (s:=6377292) (j:=2) (b:=823259) (z:=1594323) (by decide +kernel)
  exact ((combine p8 p10) t).trans (by unfold Y;ring)
theorem arms (t : ℕ) : T^[11] (9*B t-1)=Y t ∧ T^[10] (9*O t-1)=Y t :=by
  have a : 9*B t-1=2312801+4478976*t :=by unfold B;omega
  have b : 9*O t-1=10407617+20155392*t :=by unfold O;omega
  rw [a,b];exact ⟨buyer t,owner t⟩

theorem every (a r : ℕ) : ∃ v j : ℕ,v<3^(5*(13+r)+2) ∧ j≤9*(13+r)+2 ∧ ∀ k : ℕ,
    let t:=a+3^r*(v+3^(5*(13+r)+2)*k)
    ∃ n : ℕ,0<n ∧ n≤2*B t ∧ T^[j] n=T^[11] (9*B t-1) ∧ T^[j] n=T^[10] (9*O t-1) :=by
  obtain ⟨v,j,vr,jr,all⟩:=WalletTernaryEscape.subprogression (13+r) (Y a) (by unfold Y;omega)
  refine ⟨v,j,vr,jr,?_⟩
  intro k
  let t:=a+3^r*(v+3^(5*(13+r)+2)*k)
  have eq : Y a+3^(13+r)*(v+3^(5*(13+r)+2)*k)=Y t :=by
    unfold Y t;rw [pow_add];norm_num;ring
  obtain ⟨n,np,ns,link⟩:=all k
  rw [eq] at ns link
  have size : Y t ≤ 4*B t :=by unfold Y B;omega
  exact ⟨n,np,by change n≤2*B t;omega,link.trans (arms t).1.symm,link.trans (arms t).2.symm⟩

private theorem selected (t : ℕ) : T^[86] (6357085242693509758763007+77371252455336267181195264*t)=Y (8990236282912910889+109418989131512359209*t) :=by
  have p8:=short (a:=6357085242693509758763007) (s:=77371252455336267181195264) (j:=8) (b:=162925141708250459090797247) (z:=1982940575622895503811805184) (by decide +kernel)
  have p16:=short (a:=162925141708250459090797247) (s:=1982940575622895503811805184) (j:=8) (b:=1391864394202905289185834302) (z:=16940199370653408073579757568) (by decide +kernel)
  have p24:=short (a:=1391864394202905289185834302) (s:=16940199370653408073579757568) (j:=8) (b:=3963551341304367014908098467) (z:=48239864614087244084529856512) (by decide +kernel)
  have p32:=short (a:=3963551341304367014908098467) (s:=48239864614087244084529856512) (j:=8) (b:=1254092416584584875810765532) (z:=15263394663051042073620774912) (by decide +kernel)
  have p40:=short (a:=1254092416584584875810765532) (s:=15263394663051042073620774912) (j:=8) (b:=396802678684966308362000033) (z:=4829433467605993781106573312) (by decide +kernel)
  have p48:=short (a:=396802678684966308362000033) (s:=4829433467605993781106573312) (j:=8) (b:=376652542657995363015492221) (z:=4584188799329126909409755136) (by decide +kernel)
  have p56:=short (a:=376652542657995363015492221) (s:=4584188799329126909409755136) (j:=8) (b:=357525655726144035987361759) (z:=4351397961863194683541291008) (by decide +kernel)
  have p64:=short (a:=357525655726144035987361759) (s:=4351397961863194683541291008) (j:=8) (b:=1018110168063902352479635637) (z:=12391285602336987985553129472) (by decide +kernel)
  have p72:=short (a:=1018110168063902352479635637) (s:=12391285602336987985553129472) (j:=8) (b:=107378806787989701238086572) (z:=1306893403371479201601306624) (by decide +kernel)
  have p80:=short (a:=107378806787989701238086572) (s:=1306893403371479201601306624) (j:=8) (b:=33975325585262366407363331) (z:=413509240910507091131663424) (by decide +kernel)
  have p86:=short (a:=33975325585262366407363331) (s:=413509240910507091131663424) (j:=6) (b:=14333340481282560828106406) (z:=174449211009120179071170507) (by decide +kernel)
  exact ((combine (combine (combine (combine (combine (combine (combine (combine (combine (combine p8 p16) p24) p32) p40) p48) p56) p64) p72) p80) p86) t).trans (by unfold Y;ring)
theorem inside_thirty (k : ℕ) :
    let t:=8990236282912910889+109418989131512359209*k
    let n:=6357085242693509758763007+77371252455336267181195264*k
    t%3^30=62304 ∧ 0<n ∧ n≤2*B t ∧ T^[86] n=T^[11] (9*B t-1) ∧ T^[86] n=T^[10] (9*O t-1) :=by
  let t:=8990236282912910889+109418989131512359209*k
  refine ⟨by norm_num;omega,by omega,by unfold B;omega,(selected k).trans (arms t).1.symm,
    (selected k).trans (arms t).2.symm⟩
#print axioms every
#print axioms inside_thirty
end CollatzConjecture.WalletHalfTernaryEscape
