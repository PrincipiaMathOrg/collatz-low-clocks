import Collatz.Community.Ledger.RayLabelDescent
import Collatz.Community.Ledger.Ray29RowsIndex

/-! At the signed address −a/D, D odd, the condition for a normalized
label (x,s) to represent −1 is D(x+1)=as. The address in the child
is still signed. The accumulated number of odd steps gains one for
each further binary digit, so exponent differences are permanent. -/
namespace CollatzConjecture.Ray29Pinned
open RayLabelDescent
def locked (D a : ℕ) (p : Label) : Prop := D*(p.1+1)=a*p.2

theorem lock_step {D a c : ℕ} {p : Label} {b : Bool}
    (odd : D%2=1) (digit : a+D*b.toNat=2*c) (hit : locked D a p) :
    locked D c (step b p) ∧ (step b p).2 = 3*p.2 := by
  have eq : D*(arg b p+1)=2*c*p.2 := by
    rw [← digit]
    unfold locked at hit
    unfold arg
    nlinarith only [hit]
  have ho : arg b p%2=1 := by
    have v:=congrArg (fun x=>x%2) eq
    change D*(arg b p+1)%2=2*c*p.2%2 at v
    rw [Nat.mul_mod D,odd,one_mul,Nat.mul_assoc] at v
    omega
  rw [step,ite_eq_left ho]
  refine ⟨?_,rfl⟩
  change D*((3*arg b p+1)/2+1)=c*(3*p.2)
  have h : 2*((3*arg b p+1)/2+1)=3*(arg b p+1) := by omega
  nlinarith only [eq,congrArg (D * ·) h]

variable {D : ℕ} {a : ℕ → ℕ} {bits : ℕ → Bool}
variable (odd : D%2=1) (addr : ∀ i, a i+D*(bits i).toNat=2*a (i+1))
include odd addr in
theorem scale {p : ℕ → Label} (move : ∀ i, p (i+1)=step (bits i) (p i))
    {d : ℕ} (hit : locked D (a d) (p d)) (n : ℕ) :
    locked D (a (d+n)) (p (d+n)) ∧ (p (d+n)).2=3^n*(p d).2 := by
  induction n with
  | zero => simpa using hit
  | succ n ih =>
    rw [Nat.add_succ,move]
    obtain ⟨l,r⟩:=lock_step odd (addr (d+n)) ih.1
    exact ⟨l,by rw [r,ih.2,pow_succ',Nat.mul_assoc]⟩

include odd addr in
theorem exponents {p q : ℕ → Label}
    (mp : ∀ i, p (i+1)=step (bits i) (p i))
    (mq : ∀ i, q (i+1)=step (bits i) (q i))
    {d u v : ℕ} (hp : locked D (a d) (p d)) (hq : locked D (a d) (q d))
    (ep : (p d).2=3^u) (eq : (q d).2=3^v) (n : ℕ) :
    (p (d+n)).2=3^(n+u) ∧ (q (d+n)).2=3^(n+v) ∧
    ((n+u:ℕ):ℤ) - (n+v:ℕ) = (u:ℤ)-v ∧
    (p (d+n)=q (d+n) ↔ u=v) := by
  obtain ⟨lp,sp⟩:=scale odd addr mp hp n
  obtain ⟨lq,sq⟩:=scale odd addr mq hq n
  rw [ep,← pow_add] at sp
  rw [eq,← pow_add] at sq
  refine ⟨sp,sq,by omega,?_⟩
  constructor
  · intro h
    rw [h,sq] at sp
    have := Nat.pow_right_injective (show 2≤(3:ℕ) by decide) sp
    omega
  · rintro rfl
    have e:=sp.trans sq.symm
    apply Prod.ext _ e
    unfold locked at lp lq
    rw [e,← lq] at lp
    exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left (by omega) lp)

#print axioms exponents
end CollatzConjecture.Ray29Pinned

namespace CollatzConjecture.Ray29Pinned
open NativeUpperPathAPI Ray29SecondPool Ray29SecondFast
noncomputable section
set_option maxRecDepth 65000
set_option maxHeartbeats 60000000
set_option Elab.async false
set_option exponentiation.threshold 4096

def point (R H : ℕ) (f : Form) := run (f.e+H) (value f R)

/-- A coincidence of affine forms once persists at every deeper intercept.
Only the intercept is needed to certify a separating cut. -/
theorem later {r h R H : ℕ} {f g : Form} (match0 : Match r h f g)
    (le : h ≤ H) (sub : R%2^h=r) : point R H f = point R H g := by
  have eq : R=r+2^h*(R/2^h) := by rw [←sub,Nat.mod_add_div]
  have val (k : Form) : value k R = value k r + k.s*2^h*(R/2^h) := by
    unfold value
    exact (congrArg (fun z => k.a+k.s*z) eq).trans (by ring)
  obtain ⟨a,b,e,s⟩:=match0
  have eqAt : shortcutStep^[f.e+h] (value f R) = shortcutStep^[g.e+h] (value g R) := by
    rw [val f,val g]
    have left : f.s*2^h*(R/2^h) =
        2^(f.e+h)*((f.s*2^h/2^(f.e+h))*(R/2^h)) := by rw [←mul_assoc,a]
    have right : g.s*2^h*(R/2^h) =
        2^(g.e+h)*((g.s*2^h/2^(g.e+h))*(R/2^h)) := by rw [←mul_assoc,b]
    rw [left,right,shortcutIterate_add_pow,shortcutIterate_add_pow,e,←mul_assoc,←mul_assoc,s]
  unfold point
  rw [run_ok,run_ok,show f.e+H=H-h+(f.e+h) by omega,
      show g.e+H=H-h+(g.e+h) by omega,Function.iterate_add_apply,eqAt,← Function.iterate_add_apply]

def path (m r h : ℕ) : Prop :=
  ∃ p : List ℕ, (∀ i ∈ p, i/2 < m) ∧ check pool r h (upper start) start p = true

theorem no_path {m r h R H : ℕ} (bound : m ≤ 1069)
    (tag : ℕ → Bool) (separate : tag (point R H start) ≠ tag (point R H (upper start)))
    (same : ∀ i, i < m → tag (point R H (get i)) = tag (point R H (upper (get i))))
    (le : h ≤ H) (sub : R%2^h=r) : ¬path m r h := by
  rintro ⟨p,small,ok⟩
  apply separate
  suffices aux : ∀ f, check pool r h (upper start) f p=true →
      tag (point R H f) = tag (point R H (upper start)) from aux _ ok
  clear ok
  induction p with
  | nil =>
    intro f good
    unfold check at good
    exact congrArg tag (later (of_decide_eq_true good) le sub)
  | cons i rest ih =>
    intro f good
    have hi := small i (by simp)
    obtain ⟨sz,defn⟩:=indexed Ray29SecondPaths.agree_bank (i/2) (by omega)
    have sz' : i/2 < pool.size := by simpa [pool] using sz
    have port : pool[i/2] = get (i/2) := by
      simp only [Nat.zero_add] at defn
      simpa only [pool,List.getElem_toArray] using defn
    simp only [check,dite_eq_left sz',port,Bool.and_eq_true,decide_eq_true_eq] at good
    have link := congrArg tag (later good.1 le sub)
    have tail := ih (fun j hj => small j (List.mem_cons_of_mem _ hj)) _ good.2
    apply link.trans
    apply Eq.trans _ tail
    cases hb : (i%2 == 1) <;> simp [side,same _ hi]

def pin : ℕ := 3624989697773955878034710331256520140283323199535758
def endR := pin%2^171

theorem address : pin<2^172 ∧ 1426592066453+1+3^25*pin=2^172*513072680463 ∧
    pin%2^24=5782158 := by decide +kernel

def near (x : ℕ) : Bool :=
  x == 16329188874876122499932377509240854460841176516151445740660480879 ||
  x == 48987566624628367499797132527722563382523529548454337221981442867 ||
  x == 16080510060238346793783616437140997256254518334480613747095391312861880009828086993880 ||
  x == 692213230100773307933247871140622546551753755733771659879979870230589060318546918789324114200

def inner (i : ℕ) : Bool := i == 46 || i == 84 || i == 158
def classify (i : ℕ) : Bool :=
  let f := get i
  near (point endR 171 f) == inner i && near (point endR 171 (upper f)) == inner i

theorem census171 : (List.range 268).all classify = true := by decide +kernel

theorem inside_iff {i : ℕ} (h : i < 268) :
    (near (point endR 171 (get i)) = inner i) ∧
    (near (point endR 171 (upper (get i))) = inner i) := by
  have v:=List.all_eq_true.mp census171 i (List.mem_range.mpr h)
  simpa [classify] using v

theorem isolated {m h : ℕ} (bound : m ≤ 268) (depth : h < 172) :
    ¬path m (pin%2^h) h := by
  apply no_path (R:=endR) (H:=171) (by omega) near
  · decide +kernel
  · intro i hi
    have v:=inside_iff (i:=i) (by omega)
    exact v.1.trans v.2.symm
  · omega
  · exact Nat.mod_mod_of_dvd pin (pow_dvd_pow 2 (show h ≤ 171 by omega))


def bridge : List ℕ := [316,332,85,153,249,323,341,83,301]
theorem joins {m : ℕ} (size : 171 ≤ m) : path m pin 172 := by
  refine ⟨bridge,?_,fast_check Ray29SecondPaths.agree_bank _ _ _ _ _ ?_⟩
  · have v : bridge.all (fun j => decide (j/2 < 171)) = true := by decide +kernel
    exact fun i hi => lt_of_lt_of_le (of_decide_eq_true (List.all_eq_true.mp v i hi)) size
  · decide +kernel

theorem first (m : ℕ) (lo : 171 ≤ m) (hi : m ≤ 268) :
    path m (pin%2^172) 172 ∧ ∀ h, h < 172 → ¬path m (pin%2^h) h := by
  rw [Nat.mod_eq_of_lt address.1]
  exact ⟨joins lo,fun _ h => isolated hi h⟩

#print axioms first
#print axioms census171
#print axioms joins
end
end CollatzConjecture.Ray29Pinned

namespace CollatzConjecture.Ray29Pinned
open NativeUpperPathAPI Ray29SecondPool Ray29SecondFast RayLabelDescent
noncomputable section
set_option maxRecDepth 65000
set_option maxHeartbeats 60000000
set_option Elab.async false
set_option exponentiation.threshold 4096

/-! Census at the pinned depth 140, on the first 261 helpers of the
published Ray29SecondPool, plus the two buyer ports. Vertices are
numbered 0,1,2,...,523 in that order. An edge either crosses one of
the 261 helpers or identifies affine labels at this common depth. -/
def r140 := pin % 2^140
def D : ℕ := 3^25
def shift140 : ℕ := 256025782854

theorem address140 : 1426592066453 + 1 + D*r140 = 2^140*shift140 ∧ D%2=1 := by
  decide +kernel

def port (i : ℕ) : Form :=
  side (i%2 == 1) (if i<2 then start else get (i/2-1))

def at140 (i : ℕ) : Label :=
  let f:=port i
  let x:=point r140 140 f
  (x, point (r140+2^140) 140 f - x)

def direct (i j : ℕ) : Prop := 2 ≤ i ∧ i/2=j/2
def adjacent (i j : ℕ) : Prop := direct i j ∨ at140 i=at140 j
instance (i j : ℕ) : Decidable (adjacent i j) := by unfold adjacent direct;infer_instance

inductive Reach (i : ℕ) : ℕ → Prop
 | root : i<524 → Reach i i
 | edge {p q : ℕ} : Reach i p → q<524 → adjacent p q → Reach i q
def xMarks : List ℕ := [6703751115722543116730605495401334546524051123100546304,1629011521120577977365537135382524294805344422913432741451,37266558475415779968511378174623989377977180540284939252689692111324773,1604203145321408439301898081608528150660747235084275040512481675892098486766053]
def otherMarks : List ℕ := [3065272572346841845784456102149672860779172895793569,9195817717040525537353368306449018582337518687380705,744861235080282568525622832822370505169339013677835876,744861235080282568525622832822370505169339013677838391,2234583705240847705576868498467111515508017041033515364,2234583705240847705576868498467111515508017041033515405,2234583705240847705576868498467111515508017041033515439,2234583705240847705576868498467111515508017041033515441,20111253347167629350191816486204003639572153369301638946,60333760041502888050575449458612010918716460107904917032,60333760041502888050575449458612010918716460107904917037,4887034563361733932096611406147572884416033268740298280401,1893337320297504443860761986212670293043600088415634773799201956577,4140728719490642218723486463847109930886353393364993250298854679036085,111799675426247339905534134523871968133931541620854817758069076333974321,244505890157202932373403152203707994308908281524809486436897069942401842213]
def xExp : List ℕ := [149,165]
def yExp : List ℕ := [115,117,129,133,135,137,139,141,143,144,145,146,148,151,154,155,156,158,159,161]
def ancestry : ℕ := 0x220a1d0b2dbc2d121a0614ec2d30320522021c161c1622011d3d1c1649fc454e39fa353239f835da61f65d7621f41de529f225691deb21f11c2221ef0000000019ea141d41e83c570000000019e4145a1deb21e30000000021de1c2f1e071c282d3031db25df24b91c161c2f34a535da1d5a21d31c3921d13c5741cf254529cd25bf29cb21c81dc019c6141d254525451dc01dc0145519c121be1dc025bf29bd29ba25aa09b8040125b1254b29b424b90db911b321b01c2f21ae1c2615b215b21c2f21ab19a814ec1c2f21a71c2f21a525a425a425a425a425a425e21d70219d499a45ce658c699924b92517499444a61dc0219331902d124d9b4d9b5d7f618d298a24b9398835914d9b4d9b5d7f5d7f2982257d3d893d79597e556e217c1d6c4d954d6a397835915575597751744d6a21721e07149419714dfd516f15b2196d44a6496b21681d2225612967196414941c261c2821601d5c1c26215f1455195d141d195b25692569195614551d341deb6d9871534950454e3c57414f5d765d76214a1ce3000000001946141d21441d571d341d34259c25e2093e0400193c141d3ca8413b2c99313921361d22145a19352c77313325452931092e04014c52512d244225e2000000002926256909240401147019231deb21211c161ce33df9411d256925e2291825e221161da924b9259c25452913243d29112492290f1ccb1c39190a145a31082c77000000001c261deb41023df925692569244228ff1ce320fd28fa254528f8243d25a42492147518f5254528f3244228f1000000000d2510ed446b444720e81c2220e61da92442251718e2141d2cfb2cfb2c9930df25a425a43509350930d82cf20d2f0d2f000000001c261d0b18d0141d2c7730cf25a425a418ca1475000000001c261d5a40c43df925a424421cd120c128be243d1d5a1d0b244228bb20b81caf243d28b70000000018b2149428b0249218ae141d28ac243d0d3f10ab34a538a93c5940a730a42c99254b2537000000001de5209f141d141d309a2cfb2898243d000000000d2510951de520931de52091208e1de5108c0d251c2f208b1de51de520861da91d5a1d0b20821de51da91da9244224921da9207d0d2f0d2f249225a42876243d10740d2f0d2f0d2f0d2510711d0b1deb1c161e07406a3df925a42492141d141d20641d5c249225690d2f1061185e14aa1d0b1d3d0d25105b38583509385634d910540d2f44a648531d5a205114ec148d149414701494184b1de51e0740463df915b218451c0820431da92041183e141d203c1d5c283a256918381460000000001d0b1c1634a534a550304d95182e141d302c2d300000000014941829149418274447482515b2182328202492201e1d22101c0d25401a3c5920181d5a14941817000000001de51de51c282011180e14ec1c221c16200a1da9141d18092806243d2492254b1dc01c3900010000

def color (i : ℕ) : ℕ :=
  let x:=(at140 i).1
  if xMarks.contains x then 0 else if otherMarks.contains x then 2 else 1

def parent (i : ℕ) := (ancestry >>> (16*i)) % 1024
def distance (i : ℕ) := (ancestry >>> (16*i+10)) % 64

def cover (i : ℕ) : Prop :=
  color i < 2 → i=color i ∨
    (parent i<524 ∧ color (parent i)=color i ∧ distance (parent i)<distance i ∧
      adjacent (parent i) i)
instance (i : ℕ) : Decidable (cover i) := by unfold cover;infer_instance

theorem rooted : color 0=0 ∧ color 1=1 := by decide +kernel
theorem tree_ok : (List.range 524).all (fun i => decide (cover i))=true := by decide +kernel
theorem pair_ok : (List.range 261).all
    (fun j => color (2*j+2)==color (2*j+3))=true := by decide +kernel

theorem same_color {i j : ℕ} (hi : i<524) (edge : adjacent i j) : color i=color j := by
  rcases edge with ⟨two,eq⟩|same
  · have e := beq_iff_eq.mp (List.all_eq_true.mp pair_ok (i/2-1) (List.mem_range.mpr (by omega)))
    have a : i=2*(i/2-1)+2 ∨ i=2*(i/2-1)+3 := by omega
    have b : j=2*(i/2-1)+2 ∨ j=2*(i/2-1)+3 := by omega
    grind
  · unfold color
    rw [same]

theorem reachable {i j : ℕ} (small : i<2) :
    Reach i j ↔ j<524 ∧ color j=i := by
  constructor
  · intro r
    induction r with
    | root h =>
      have ci : color i=i := by
        interval_cases i
        · exact rooted.1
        · exact rooted.2
      exact ⟨h,ci⟩
    | edge _ h link ih => exact ⟨h,(same_color ih.1 link).symm.trans ih.2⟩
  · suffices aux : ∀ n t, distance t < n → t<524 → color t=i → Reach i t from
      fun h => aux _ j (Nat.lt_succ_self _) h.1 h.2
    intro n
    induction n with
    | zero => intro t ht;omega
    | succ n ih =>
      intro t l ht eq
      have c : cover t := of_decide_eq_true (List.all_eq_true.mp tree_ok t (List.mem_range.mpr ht))
      rcases c (by omega) with h|⟨h,e,lt,a⟩
      · rw [h,eq]
        exact Reach.root (by omega)
      · exact Reach.edge (ih _ (by omega) h (e.trans eq)) ht a

def onSide (i : ℕ) := (List.range 524).filter fun j => color j == i
theorem member {i j : ℕ} (small : i<2) : j ∈ onSide i ↔ Reach i j := by
  simp [onSide,reachable small]

def fixed (i : ℕ) : Bool :=
  let p := at140 i
  D*(p.1+1) == shift140*p.2
theorem fixed_iff (i : ℕ) : fixed i = true ↔ locked D shift140 (at140 i) := by
  simp [fixed,locked]

def frozen (i : ℕ) := (onSide i).filter fixed

theorem census :
    onSide 0=[0,94,95,170,171,318,319] ∧ (onSide 1).length=487 ∧
    (onSide 2).length=30 ∧ ((onSide 0).map at140).eraseDups.length=4 ∧
    ((onSide 1).map at140).eraseDups.length=127 ∧
    frozen 0=[0,94,170,318] ∧ (frozen 1).length=49 := by decide +kernel

def spectrum (i : ℕ) (xs : List ℕ) : Bool :=
  let ss:=(frozen i).map fun j => (at140 j).2
  let zs:=xs.map fun k => 3^k
  ss.all zs.contains && zs.all ss.contains

theorem counts : spectrum 0 xExp=true ∧ spectrum 1 yExp=true ∧
    xExp.all (fun e=> !(yExp.contains e))=true := by decide +kernel

theorem spectrum_eq {i : ℕ} (xs : List ℕ) (ok : spectrum i xs=true)
    {j : ℕ} (hj : j ∈ frozen i) : ∃ k ∈ xs, 3^k=(at140 j).2 := by
  unfold spectrum at ok
  dsimp only at ok
  have h:=List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 _
    (List.mem_map.mpr ⟨j,hj,rfl⟩)
  exact List.mem_map.mp (by simpa using h)

theorem frozen_never {i j : ℕ} (li : i ∈ frozen 0) (rj : j ∈ frozen 1)
    {bits : ℕ → Bool} {a : ℕ → ℕ} (startAddr : a 0=shift140)
    (addr : ∀ d, a d+D*(bits d).toNat=2*a (d+1))
    {p q : ℕ → Label} (ep : p 0=at140 i) (eq : q 0=at140 j)
    (mp : ∀ d, p (d+1)=step (bits d) (p d))
    (mq : ∀ d, q (d+1)=step (bits d) (q d))
    (n : ℕ) : p n ≠ q n := by
  obtain ⟨u,hu,su⟩:=spectrum_eq _ counts.1 li
  obtain ⟨v,hv,sv⟩:=spectrum_eq _ counts.2.1 rj
  have hi : locked D (a 0) (p 0) := by
    rw [startAddr,ep]
    exact (fixed_iff _).mp (List.mem_filter.mp li).2
  have hj : locked D (a 0) (q 0) := by
    rw [startAddr,eq]
    exact (fixed_iff _).mp (List.mem_filter.mp rj).2
  have contra := (exponents address140.2 addr mp mq hi hj
    (show (p 0).2=3^u by rw [ep,su]) (show (q 0).2=3^v by rw [eq,sv]) n).2.2.2
  rw [Nat.zero_add] at contra
  intro h
  have hne:=List.all_eq_true.mp counts.2.2 u hu
  rw [contra.mp h] at hne
  simp [hv] at hne


theorem multiples : (List.range 524).all (fun i =>
    let f := port i
    decide (2^(f.e+140)*(f.s*2^140/2^(f.e+140))=f.s*2^140))=true := by decide +kernel

theorem evaluate {i : ℕ} (hi : i<524) (z : ℕ) :
    atNat (at140 i) z =
      shortcutStep^[((port i).e+140)] (value (port i) (r140+2^140*z)) := by
  let f := port i
  let j := f.e+140
  let k := f.s*2^140/2^j
  have eq : 2^j*k=f.s*2^140 :=
    of_decide_eq_true (List.all_eq_true.mp multiples i (List.mem_range.mpr hi))
  have atZ (t : ℕ) :
      point (r140+2^140*t) 140 f =
      point r140 140 f + (shortcutSlope j (value f r140)*k)*t := by
    have e : value f (r140+2^140*t) = value f r140+2^j*(k*t) := by
      rw [←Nat.mul_assoc,eq]
      unfold value
      ring
    unfold point
    rw [e,run_ok,run_ok]
    change shortcutStep^[j] _ = shortcutStep^[j] _ + _
    rw [shortcutIterate_add_pow,Nat.mul_assoc]
  have atOne := atZ 1
  rw [Nat.mul_one,Nat.mul_one] at atOne
  change point r140 140 f + (point (r140+2^140) 140 f - point r140 140 f)*z =
    shortcutStep^[j] _
  rw [atOne,Nat.add_sub_cancel_left,←atZ]
  exact run_ok _ _

theorem funded {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ)
    (fund : Wallet pool P (pin+2^172*z)) : Q P (buyer (pin+2^172*z)) := by
  obtain ⟨p,_,proof⟩:=joins (m:=261) (by decide)
  have q:=NativeUpperPathAPI.chain inv proof z fund
  rw [upper_value (show 0<start.a by decide +kernel)] at q
  exact q

#print axioms evaluate
#print axioms funded

/-! Exact minimum depth per ordered stock prefix from size 171 to the full stock. -/

def mark39 (x : ℕ) : Bool := [235891421705757276932830,19107205158166339431559256,376087119128188059031380151679,3384784072153692531282451614623].contains x
theorem closed39 : (List.range 1069).all (fun i =>
    mark39 (point (pin%2^39) 39 (get i)) ==
    mark39 (point (pin%2^39) 39 (upper (get i)))) = true := by decide +kernel
theorem limit39 {m h : ℕ} (bound : m ≤ 1069) (le : h < 40) :
    ¬path m (pin%2^h) h := by
  apply no_path (R:=pin%2^39) (H:=39) (by omega) mark39
  · decide +kernel
  · exact fun i hi => beq_iff_eq.mp (List.all_eq_true.mp closed39 i (List.mem_range.mpr (by omega)))
  · omega
  · exact Nat.mod_mod_of_dvd pin (pow_dvd_pow 2 (show h ≤ 39 by omega))

def bridge40 : List ℕ := [316, 169, 694, 713, 532, 458, 323, 341, 83, 301]
theorem at40 {m : ℕ} (size : 357 ≤ m) : path m (pin%2^40) 40 := by
  refine ⟨bridge40,?_,fast_check Ray29SecondPaths.agree_bank _ _ _ _ _ ?_⟩
  · have v : bridge40.all (fun j => decide (j/2 < 357)) = true := by decide +kernel
    exact fun i hi => lt_of_lt_of_le (of_decide_eq_true (List.all_eq_true.mp v i hi)) size
  · decide +kernel


def mark45 (x : ℕ) : Bool := [1110019212715151000223967,1110019212715151000224052,3330057638145453000671897,3330057638145453000672098,9990172914436359002015693,9990172914436359002016467,29970518743309077006049403,29970518743309077006049421,29970518743309077006049426,29970518743309077006049430,89911556229927231018141182,89911556229927231018141284,89911556229927231018146278,89911556229927231018148286,269734668689781693054444743,269734668689781693054444824,809204006069345079163334126,2427612018208035237489997957,2427612018208035237490002250,7282836054624105712469435444,7282836054624105712470006751,65545524491616951412230060581,65545524491616951412230105596,589909720424552562710070384254,5309187483820973064390635192180,15927562451462919193170655292213,15927562451462919193171915660070,47782687354388757579515734218703,143348062063166272738547240940638,1290132558568496454646923113501501,1290132558568496454646925168465750].contains x
theorem closed45 : (List.range 356).all (fun i =>
    mark45 (point (pin%2^45) 45 (get i)) ==
    mark45 (point (pin%2^45) 45 (upper (get i)))) = true := by decide +kernel
theorem limit45 {m h : ℕ} (bound : m ≤ 356) (le : h < 46) :
    ¬path m (pin%2^h) h := by
  apply no_path (R:=pin%2^45) (H:=45) (by omega) mark45
  · decide +kernel
  · exact fun i hi => beq_iff_eq.mp (List.all_eq_true.mp closed45 i (List.mem_range.mpr (by omega)))
  · omega
  · exact Nat.mod_mod_of_dvd pin (pow_dvd_pow 2 (show h ≤ 45 by omega))

def bridge46 : List ℕ := [316, 169, 537, 582, 560, 503, 703, 506, 365, 380, 386, 395, 407, 592, 600, 270, 150, 356, 351, 346, 83, 301]
theorem at46 {m : ℕ} (size : 352 ≤ m) : path m (pin%2^46) 46 := by
  refine ⟨bridge46,?_,fast_check Ray29SecondPaths.agree_bank _ _ _ _ _ ?_⟩
  · have v : bridge46.all (fun j => decide (j/2 < 352)) = true := by decide +kernel
    exact fun i hi => lt_of_lt_of_le (of_decide_eq_true (List.all_eq_true.mp v i hi)) size
  · decide +kernel


def mark47 (x : ℕ) : Bool := [2447784881843031574901036,7343354645529094724703104,7343354645529094724703299,22030063936587284174109764,22030063936587284174109893,66090191809761852522329686,66090191809761852522329693,198270575429285557566983767,198270575429285557566987589,198270575429285557566989066,198270575429285557566989090,198270575429285557566989095,198270575429285557566989099,594811726287856672700951531,594811726287856672700967259,1784435178863570018102901517,5353305536590710054308701235,16059916609772130162926113364,16059916609772130162926113697,48179749829316390488777054651,48179749829316390488778340046,433617748463847514399005161699,1300853245391542543197015060511,35123037625571648666318472821807,35123037625571648666319410535053,105369112876714945998958244721968,105369112876714945998958254293099,948322015890434513990624288637899,2844966047671303541971871324690513,8534898143013910625915618597741099].contains x
theorem closed47 : (List.range 351).all (fun i =>
    mark47 (point (pin%2^47) 47 (get i)) ==
    mark47 (point (pin%2^47) 47 (upper (get i)))) = true := by decide +kernel
theorem limit47 {m h : ℕ} (bound : m ≤ 351) (le : h < 48) :
    ¬path m (pin%2^h) h := by
  apply no_path (R:=pin%2^47) (H:=47) (by omega) mark47
  · decide +kernel
  · exact fun i hi => beq_iff_eq.mp (List.all_eq_true.mp closed47 i (List.mem_range.mpr (by omega)))
  · omega
  · exact Nat.mod_mod_of_dvd pin (pow_dvd_pow 2 (show h ≤ 47 by omega))

def bridge48 : List ℕ := [316, 169, 537, 582, 560, 503, 472, 302, 241, 214, 84, 461, 630, 570, 506, 365, 380, 386, 395, 407, 592, 83, 301]
theorem at48 {m : ℕ} (size : 316 ≤ m) : path m (pin%2^48) 48 := by
  refine ⟨bridge48,?_,fast_check Ray29SecondPaths.agree_bank _ _ _ _ _ ?_⟩
  · have v : bridge48.all (fun j => decide (j/2 < 316)) = true := by decide +kernel
    exact fun i hi => lt_of_lt_of_le (of_decide_eq_true (List.all_eq_true.mp v i hi)) size
  · decide +kernel


def mark56 (x : ℕ) : Bool := [115974261591622310032656839,347922784774866930097970512,1043768354324600790293911559,3131305062973802370881734589,3131305062973802370881734612,9393915188921407112645203817,28181745566764221337935612110,28181745566764221337935612113,28181745566764221337935612115,28181745566764221337935612119,84545236700292664013806833830,84545236700292664013806836335,84545236700292664013806836353,84545236700292664013806836355,84545236700292664013806836359,253635710100877992041420508944,253635710100877992041420509031,253635710100877992041420509039,253635710100877992041420509046,253635710100877992041420509070,253635710100877992041420509075,253635710100877992041420509079,760907130302633976124261527061,760907130302633976124261527088,760907130302633976124261527185,760907130302633976124261527206,2282721390907901928372784564406,2282721390907901928372784581719,6848164172723705785118353738805,6848164172723705785118353743103,6848164172723705785118353745159,20544492518171117355355060620079,20544492518171117355355061223725,61633477554513352066065183614549,61633477554513352066065183697277,61633477554513352066065183706439,184900432663540056198195550995071,184900432663540056198195551052149,184900432663540056198195551074958,4992311681915581517351279730676040,4992311681915581517351279872777229,4992311681915581517351279877082727,4992311681915581517351279879716913,4992311681915581517351279880221639,14976935045746744552053839640664919,404377246235162102905453670054126516,1213131738705486308716361010893858519,3639395216116458926149083032681575559,294791012505433173018075725647207620359].contains x
theorem closed56 : (List.range 315).all (fun i =>
    mark56 (point (pin%2^56) 56 (get i)) ==
    mark56 (point (pin%2^56) 56 (upper (get i)))) = true := by decide +kernel
theorem limit56 {m h : ℕ} (bound : m ≤ 315) (le : h < 57) :
    ¬path m (pin%2^h) h := by
  apply no_path (R:=pin%2^56) (H:=56) (by omega) mark56
  · decide +kernel
  · exact fun i hi => beq_iff_eq.mp (List.all_eq_true.mp closed56 i (List.mem_range.mpr (by omega)))
  · omega
  · exact Nat.mod_mod_of_dvd pin (pow_dvd_pow 2 (show h ≤ 56 by omega))

def bridge57 : List ℕ := [316, 169, 537, 582, 560, 503, 472, 302, 241, 214, 153, 249, 273, 518, 442, 445, 446, 83, 301]
theorem at57 {m : ℕ} (size : 292 ≤ m) : path m (pin%2^57) 57 := by
  refine ⟨bridge57,?_,fast_check Ray29SecondPaths.agree_bank _ _ _ _ _ ?_⟩
  · have v : bridge57.all (fun j => decide (j/2 < 292)) = true := by decide +kernel
    exact fun i hi => lt_of_lt_of_le (of_decide_eq_true (List.all_eq_true.mp v i hi)) size
  · decide +kernel


def mark171 (x : ℕ) : Bool := [16329188874876122499932377509240854460841176516151445740660480879,48987566624628367499797132527722563382523529548454337221981442867,146962699873885102499391397583167690147570588645363011665944329004,440888099621655307498174192749503070442711765936089034997832987020,16080510060238346793783616437140997256254518334480613747095391312861880009828086993880,692213230100773307933247871140622546551753755733771659879979870230589060318546918789324114200].contains x
theorem closed171 : (List.range 291).all (fun i =>
    mark171 (point (pin%2^171) 171 (get i)) ==
    mark171 (point (pin%2^171) 171 (upper (get i)))) = true := by decide +kernel
theorem limit171 {m h : ℕ} (bound : m ≤ 291) (le : h < 172) :
    ¬path m (pin%2^h) h := by
  apply no_path (R:=pin%2^171) (H:=171) (by omega) mark171
  · decide +kernel
  · exact fun i hi => beq_iff_eq.mp (List.all_eq_true.mp closed171 i (List.mem_range.mpr (by omega)))
  · omega
  · exact Nat.mod_mod_of_dvd pin (pow_dvd_pow 2 (show h ≤ 171 by omega))


def minimum (m : ℕ) : ℕ :=
  if 357 ≤ m then 40 else if 352 ≤ m then 46 else if 316 ≤ m then 48
  else if 292 ≤ m then 57 else 172

theorem frontier (m : ℕ) (lo : 171 ≤ m) (hi : m ≤ 1069) :
    path m (pin%2^(minimum m)) (minimum m) ∧
    ∀ h, h < minimum m → ¬path m (pin%2^h) h := by
  unfold minimum
  split_ifs
  · exact ⟨at40 (by omega),fun _ h => limit39 hi h⟩
  · exact ⟨at46 (by omega),fun _ h => limit45 (by omega) h⟩
  · exact ⟨at48 (by omega),fun _ h => limit47 (by omega) h⟩
  · exact ⟨at57 (by omega),fun _ h => limit56 (by omega) h⟩
  · exact ⟨by rw [Nat.mod_eq_of_lt address.1]; exact joins lo,fun _ h => limit171 (by omega) h⟩

#print axioms frontier
#print axioms census
#print axioms reachable
#print axioms counts
#print axioms frozen_never
end
end CollatzConjecture.Ray29Pinned
