import Collatz.Ledger.PowerThreadProof

/-!
# Eight-step normalization of verified comparison paths

Each 26-bit record gives the output of a low residue and the
coefficient of the translated input. Check every record against
the actual shortcut map. The checks on the owner, allowance and
chain are at the original caller.
-/
namespace CollatzConjecture.PowerGate504Fast
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open PowerThreadTernary (Token Fits Route sub)
open PowerThreadNeighbours (Good Holds leaf split)
open PowerThreadProof (Book Tree unpack)
open AffineHelperChain (Hop chainOK)
open private endpoint_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 16384

def row : ℕ → ℕ
  | 0 => 8192
  | 1 => 1649401667584
  | 2 => 22285338669465547497380257792
  | 3 => 1356013361115103426523106437277748872297979147997409366253568
  | 4 => 1673499667584380022884452058142862734903504665695307957446237958962655586977247847046832734939856466279665253970766337155072
  | 5 => 849621546517176344728375991631007712497268617742109645695368589717025390939501703654406361033010792906235239038326799367798409875300739751742157360836696300403980618280766654082076588758644113428841796076771444631658917136329895402491077779339091968
  | 6 => 72996713956786876467296478398467601084719882667497753877767876862651401632727027849273674923761123364766864110353620059246417914223684348777476181493274441745512046239968114925459606908921804210911979115799629248534415754759406719189559491104624225021199906808045907040753179864113221775466642783957143118316098535657516915229645462066278598961225330690469985527904066939052055670768616084120939417790657192166142230675172812359864892284042207815558825321831227765333206704164181683005962374013263872
  | 7 => 179612847605946130198282795888550596519851701575474992690071915263353885111685904968195191295600747333560193725187089775286130742926000434830950719876326175822230779822638135058404346312008572866137099052844594019311674516594280007572008867644205319893786989328338675085655028879302040536490549617259823134469351004064915981671024034557553547584425138614539957825529937855683143742488217375740463446218422510549709643394895560711406820220463575894836693248491859266367218420146258116294365513569385523630451806148644757724029742409393178313224010183449375478586069610121650766124316459619494927394146474955608979826034876941848926551526384604510784118481515707722801357005438559136992881286414499225590206805899553058715609446350344935841684894145194975091416453279972772535218687654630517199740511865136133016331884320566169789616191942960137141484953798538585393363048120666673231868723320699023047962550430771605932510307038341803744874248209024806529253387513942513625961487565360519816283479351296
  | _ => 362480158347131104380116909694647773587681681630796605016641062943315670704048699549764404124507987198719341141104881966267053496345468365439433331029820148763399971357420595504684286644959294430231174503575906928735540828019610715594357320928853971346107846996257957804959307330034564479929268699186347714685883842971953132266648899238467204914836936109618183414383277144495862788421433084710291473977889863618756494070741892035182350375448116641399768892721295505881835736358872633500667970821911668187121408380526960563744136035815808952910238526493387883627575520753071382958793813531339265208577706816523772687813212078065440552176949878293764478049609319255223425454349947370239560434239051125654212130130709627706865146967141513174756466405677567200006428855679247276448283145972148074486638198645949500953583163024652853856953255119845491710585215638928752713326632177777522685997845314546056268605120395087793968336143235228181360846397704293430586844879753552110450059434933411478405299198796731172249569600770858865873789694807472405069051730609369289602823916781944954042575679208069373578539788152825760203436018270023767493984042755856801467116848128498695809794317827201899447036455505450954598491956675529856401373081240057973929410634394350866827333009554973836888057102150548533985663933565418096837683274252276995477223347461673038423757540170383891413978583690574042765086964058314557220861510539475081921833659054896087678679935504464767575155941170079126655104048778288836909330680269626792946350891823136664249764879108959449451608110750231345131461776043179973802423018068669036092516601685317795426211976139665438880883409883026273522457024502341223777642520886103517629153986395558539802564829795619132805163929014510572998976920010140251302314370900888971261935511984452699219080371841568575388372608190805688361248758147431086967840722633753733961506127601334949805897734571057992590235299439968357146104999747494543751742940669315027870554151326046662279949306453249553866752

def field (k r : ℕ) := row k >>> (26*r)
def base (k r : ℕ) := field k r % 8192
def mult (k r : ℕ) := (field k r >>> 13) % 8192

theorem table :
    ((List.range 9).all fun k => (List.range (2^k)).all fun r =>
      decide (base k r = shortcutStep^[k] r ∧ mult k r = shortcutSlope k r)) = true := by
  decide +kernel

def block (k : ℕ) (f : Form) : Form :=
  let r:=f.constant % 2^k
  let m:=mult k r
  ⟨base k r + m*(f.constant / 2^k), m*f.slope⟩

theorem one (k : ℕ) (hk : k ≤ 8) (f : Form) (z : ℕ) :
    value (block k f) z = shortcutStep^[k] (value f (2^k*z)) := by
  let r:=f.constant % 2^k
  have dk:=List.all_eq_true.mp table k (List.mem_range.mpr (by omega))
  obtain ⟨u,v⟩:=of_decide_eq_true (List.all_eq_true.mp dk r
    (List.mem_range.mpr (Nat.mod_lt _ (by positivity))))
  have eq : value f (2^k*z)=r+2^k*(f.constant/2^k+f.slope*z) := by
    unfold value
    rw [Nat.mul_add (2^k),←Nat.add_assoc]
    dsimp only [r]
    rw [Nat.mod_add_div]
    ring
  rw [eq,shortcutIterate_add_pow]
  change base k r + mult k r * (f.constant/2^k) + mult k r*f.slope*z = _
  rw [u,v]
  ring

theorem many (n : ℕ) (f : Form) (z : ℕ) :
    value ((block 8)^[n] f) z = shortcutStep^[8*n] (value f (2^(8*n)*z)) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply,ih,one 8 le_rfl, Nat.mul_succ,
      Function.iterate_add_apply,pow_add]
    rw [show 2^8*(2^(8*n)*z)=2^(8*n)*2^8*z by ring]

def fast (f : Form) (j : ℕ) : Form :=
  block (j%8) ((block 8)^[j/8] ⟨f.constant, f.slope / 2^j⟩)

theorem eval (f : Form) (j : ℕ) (h : 2^j ∣ f.slope) (z : ℕ) :
    value (fast f j) z = shortcutStep^[j] (value f z) := by
  let v : Form:=⟨f.constant, f.slope/2^j⟩
  change value (block (j%8) ((block 8)^[j/8] v)) z = _
  rw [one _ (by omega),many,←Function.iterate_add_apply,Nat.mod_add_div]
  rw [←Nat.mul_assoc,←pow_add, Nat.div_add_mod]
  congr 1
  change f.constant+(f.slope/2^j)*(2^j*z)=f.constant+f.slope*z
  rw [←Nat.mul_assoc,Nat.div_mul_cancel h]

theorem exact_end (f : Form) (j : ℕ) (h : 2^j ∣ f.slope) : fast f j=endpoint f j := by
  have e (z : ℕ) : value (fast f j) z = value (endpoint f j) z :=
    (eval f j h z).trans (endpoint_value f j z h)
  have a:=e 0
  have b:=e 1
  simp only [value,mul_zero,add_zero,mul_one] at a b
  exact congrArg₂ Form.mk a (show (fast f j).slope=(endpoint f j).slope by omega)

def enter (h : Hop) : Form :=
  fast (if h.backwards then upper h.form else h.form) h.inClock

def leave (h : Hop) : Form :=
  fast (if h.backwards then h.form else upper h.form) h.outClock

theorem exact_hop {h : Hop} (ok : h.Valid) : enter h=h.entry ∧ leave h=h.exit := by
  obtain ⟨_,a,b⟩:=ok
  constructor
  · apply exact_end
    split
    · exact dvd_mul_of_dvd_right a _
    exact a
  apply exact_end
  split
  · exact b
  exact dvd_mul_of_dvd_right b _

def walk : Form → List Hop → Form → Bool
  | x, [], y => decide (x=y)
  | x, h::hs, y => decide (x=enter h) && walk (leave h) hs y

theorem walk_eq {x y : Form} {hs : List Hop}
    (ok : (hs.all fun h => decide h.Valid) = true) : walk x hs y = chainOK x hs y := by
  induction hs generalizing x with
  | nil => rfl
  | cons h hs ih =>
    obtain ⟨o,w⟩:=Bool.and_eq_true_iff.mp ok
    have e:=exact_hop (h:=h) (of_decide_eq_true o)
    rw [walk,chainOK,e.1,e.2,ih w]

def route (f : Form) (k : ℕ) (rs : List Token) :=
  0<f.slope ∧ 0<f.constant ∧ 2^k ∣ f.slope ∧
  (rs.all fun r => decide (Fits f r)) = true ∧
  ((rs.map Token.hop).all fun h => decide h.Valid) = true ∧
  walk (fast f k) (rs.map Token.hop) (fast (upper f) k) = true

instance (f : Form) (k : ℕ) (rs : List Token) : Decidable (route f k rs) := by
  unfold route
  infer_instance

theorem convert {f : Form} {k : ℕ} {rs : List Token} (ok : route f k rs) :
    0<f.slope ∧ Route f k k rs := by
  obtain ⟨m,a,b,fit,g,c⟩:=ok
  rw [walk_eq g,exact_end f k b,
    exact_end (upper f) k (dvd_mul_of_dvd_right b _)] at c
  exact ⟨m,⟨a,b,b,g,c⟩,fit⟩

abbrev Decoder := Form → ℕ → List Token

def test (decode : Decoder) (b : Form) (k : ℕ) : ℕ → ℕ → Tree → Bool
  | r,m,.path y =>
      let source:=sub b ⟨r,m⟩
      decide (route source k (decode source y))
  | r,m,.three x y z =>
      test decode b k r (3*m) x &&
      test decode b k (r+m) (3*m) y &&
      test decode b k (r+2*m) (3*m) z

theorem checked {f : Form} {k r m : ℕ} (good : Good f) (decode : Decoder) (t : Tree)
    (ok : test decode f k r m t=true) : Holds f r m := by
  induction t generalizing r m with
  | path y =>
    simp only [test,decide_eq_true_eq] at ok
    obtain ⟨a,b⟩:=convert ok
    exact leaf good a b
  | three a b c ha hb hc =>
    simp only [test,Bool.and_eq_true] at ok
    exact split (ha ok.1.1) (hb ok.1.2) (hc ok.2)

/-- A packed helper addresses a receipt and records its shift from the
    affine centre. Validity of the path is checked on the resulting
    affine forms, so the packing algorithm needs no trust. -/
def pick (book : Book) (src : Form) (w : ℕ) : Token :=
  let id:=w%16384
  let k:=(w/2^14)%128
  let rev:=(w/2^21)%2
  let h:=(w/2^22)%128
  let j:=(w/2^29)%64
  let q:=2^h*3^j
  let u:=q*src.constant/src.slope+w/2^35-256
  PowerThreadProof.useAt (book id) ⟨u,q⟩ (rev==1) k

def decode (book : Book) (src : Form) : ℕ → ℕ → List Token
  | 0, _ => []
  | n+1, y => if y=0 then [] else pick book src (y%2^44) :: decode book src n (y/2^44)

def fromWords (book : Book) : Decoder := fun f => decode book f 48

theorem part {f : Form} {r m k : ℕ} (good : Good f) (book : Book) (t : Tree)
    (valid : test (fromWords book) f k r m t=true) : Holds f r m :=
  checked good (fromWords book) t valid

#print axioms table
#print axioms one
#print axioms many
#print axioms eval
#print axioms exact_end
#print axioms exact_hop
#print axioms walk_eq
#print axioms convert
#print axioms checked
#print axioms part
end CollatzConjecture.PowerGate504Fast
