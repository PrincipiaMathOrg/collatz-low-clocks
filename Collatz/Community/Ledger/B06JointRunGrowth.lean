import Collatz.Community.Ledger.RunGrowth14409

/-!
# B06: new complete shared-cofactor two-run compatibility certificate

Source mathematical certificate SHA256:
f1da3dbe0f4934b4d887b3762905ed6e06507c83ca59353f67fe436d7f9b7b85.

The finite theorem new_joint_checks checks all six joint domain trees using
integer interval arithmetic, inherited N05 data, and unchanged published
Padé rate constants. Numerical matrix linkage and generic path consumers
are kernel checked. Analytic validity of the Padé/Chebyshev inputs, interval
soundness, and interpretation of the coordinates as actual Collatz runs
remain the explicit written proof, independently replayed as recorded with
part m-51b3a420aeb5. No unconditional actual-Collatz or central theorem is
asserted by this module. The new pair rate is below the TRUE frozen N05
max-times square by more than1e-5; odd lengths retain their leftover factor.
-/


/-! Finite integer-interval replay for the six B06 joint covers.
This proves only evaluation of the concrete checker. Interval soundness,
the published Padé/Chebyshev theory, and the actual-run coordinate bridge
are the separate written mathematical inputs; no Collatz axiom is added.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace CollatzConjecture.RunGrowthB06.Joint

def unit : Int := 1208925819614629174706176
def rateUnit : Int := 1099511627776
def target40 : Int := 2279275062000
def ceilDiv (a b : Int) : Int := -((-a) / b)

structure IV where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

def iadd (x y : IV) : IV := ⟨x.lo + y.lo, x.hi + y.hi⟩
def ineg (x : IV) : IV := ⟨-x.hi, -x.lo⟩
def isub (x y : IV) : IV := iadd x (ineg y)
def imul (x y : IV) : IV :=
  let a := x.lo*y.lo
  let b := x.lo*y.hi
  let c := x.hi*y.lo
  let d := x.hi*y.hi
  ⟨min (min a b) (min c d) / unit, ceilDiv (max (max a b) (max c d)) unit⟩
def idiv (x y : IV) : IV :=
  let a := x.lo*unit
  let b := x.hi*unit
  ⟨min (min (a/y.lo) (a/y.hi)) (min (b/y.lo) (b/y.hi)),
    max (max (ceilDiv a y.lo) (ceilDiv a y.hi)) (max (ceilDiv b y.lo) (ceilDiv b y.hi))⟩
instance : Add IV := ⟨iadd⟩
instance : Sub IV := ⟨isub⟩
instance : Mul IV := ⟨imul⟩
instance : Div IV := ⟨idiv⟩
instance (n : Nat) : OfNat IV n := ⟨⟨(n : Int)*unit, (n : Int)*unit⟩⟩

def theta : IV := ⟨1916102090242776021049355,1916102090242776021049356⟩
def thetaGeom : IV := ⟨1742684699132*rateUnit,1742684699132*rateUnit⟩
abbrev Box := List IV

structure Equation where
  m : IV
  ell : IV
  h0 : IV
  h1 : IV
  caps : List IV
  guards : List IV

structure Evaluation where
  g1 : IV
  G2 : IV
  t : IV
  equations : List Equation

def evaluate (box : Box) : Evaluation :=
  let a0 := box.getD 0 0
  let a1 := box.getD 1 0
  let a2 := box.getD 2 0
  let r1 := box.getD 3 0
  let r2 := box.getD 4 0
  let l1 := box.getD 5 0
  let l2 := box.getD 6 0
  let t := box.getD 7 0
  let e1 := box.getD 8 0
  let e2 := box.getD 9 0
  let u0 := 1-a0-t
  let A0 := 1+(theta-1)*u0
  let g1 := r1*A0
  let u1 := (1-a1)*g1-t
  let B := g1+(theta-1)*u1
  let G2 := r2*B
  let u2 := (1-a2)*G2-t
  let d1 := A0*(1-r1+e1)
  let v1 := d1*l1/(2-theta)
  let s1 := d1+theta*v1
  let d2 := B*(1-r2+e2)
  let v2 := d2*l2/(2-theta)
  let s2 := d2+theta*v2
  let Ac := s1+theta*(u1+v2)
  let Bc := s1+s2+u1
  ⟨g1,G2,t,
    [⟨u0+v1,u1+s1,a0,a1*g1,[s1],[u0,u1,v1]⟩,
     ⟨u1+v2,u2+s2,a1*g1,a2*G2,[s2],[u1,u2,v2]⟩,
     ⟨u0+v1+u1+v2,u1+s1+u2+s2,a0,a2*G2,[Ac+t,Bc+t],[u0,u1,u2,v1,v2]⟩]⟩

structure Rate where
  d : Int
  p : Int
  q : Int
  deriving Repr

def padeOk (ev : Evaluation) (equation place : Nat) (r : Rate) : Bool :=
  match ev.equations[equation]? with
  | none => false
  | some eq =>
    let degree := if place=0 then eq.m/2 else eq.ell/3
    let modulus := if place=0 then eq.ell else theta*eq.m
    let active := if place=0 then eq.h0 else eq.h1
    let right := eq.caps.foldl
      (fun acc cap => max acc (cap.hi*rateUnit+r.q*degree.hi))
      (active.hi*rateUnit+r.p*degree.hi)
    decide (place<2 ∧ 0<r.d ∧ 0<r.p ∧ 0<r.q) &&
      eq.guards.all (fun guard => decide (0≤guard.lo)) &&
      decide (0≤degree.lo ∧ 0≤active.lo ∧ 625000001*ev.t.hi≤degree.lo) &&
      decide (right < min (modulus.lo*rateUnit) (r.d*(degree.lo-ev.t.hi)))

def oldW (i j : Nat) : Int :=
  (RunGrowth14424.W ⟨i%31,Nat.mod_lt i (by decide)⟩
    ⟨j%31,Nat.mod_lt j (by decide)⟩ : Nat)

/-- Conservative geometry from outward dyadic endpoints, retaining the
published 40-bit upper theta endpoint used in the original KEEP rule. -/
def geometryUpper (box : Box) (source ratio : Nat) : Int :=
  let a := (box.getD source 0).lo
  let r := (box.getD ratio 0).hi
  (⟨r,r⟩ * (1+(thetaGeom-1)*(1-(⟨a,a⟩ : IV))) : IV).hi

def keepOk (box : Box) (wij wjk : Int) : Bool :=
  let first := min (wij*rateUnit) (geometryUpper box 0 3)
  let second := min (wjk*rateUnit) (geometryUpper box 1 4)
  decide (0 ≤ first ∧ 0 ≤ second ∧ first*second ≤ target40*rateUnit*unit)

inductive Tree where
  | keep
  | old (which : Nat)
  | pade (equation place row : Nat)
  | split (axis : Nat) (cutLo cutHi : Int) (left right : Tree)
  deriving Repr

def checkTree (rates : List (List Rate)) (wij wjk : Int) : Tree → Box → Bool
  | .keep, box => keepOk box wij wjk
  | .old which, box =>
    let ev := evaluate box
    if which=0 then decide (wij*rateUnit < ev.g1.lo)
    else if which=1 then
      decide (0 < (ev.G2-ev.g1*(⟨wjk*rateUnit,wjk*rateUnit⟩ : IV)).lo)
    else false
  | .pade equation place row, box =>
    match (rates.getD place [])[row]? with
    | none => false
    | some r => padeOk (evaluate box) equation place r
  | .split axis cutLo cutHi left right, box =>
    let ab := box.getD axis 0
    decide (box.length=10 ∧ axis<10 ∧ ab.lo<cutLo ∧ cutLo≤cutHi ∧
      cutHi≤cutLo+1 ∧ cutHi<ab.hi) &&
      checkTree rates wij wjk left (box.set axis ⟨ab.lo,cutHi⟩) &&
      checkTree rates wij wjk right (box.set axis ⟨cutLo,ab.hi⟩)

def fixedBounds (lo hi den : Int) : IV :=
  ⟨lo*unit/den,ceilDiv (hi*unit) den⟩

-- Source pair certificate SHA256 f1da3dbe0f4934b4d887b3762905ed6e06507c83ca59353f67fe436d7f9b7b85
def partition : List Nat := [0, 2, 4, 6, 8, 10, 12, 13, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 35, 36, 38, 40, 42, 44, 48, 52, 58, 66, 76, 88, 100]

def rates : List (List Rate) := [[⟨3430476273383,2799575398161,2350666299102⟩,⟨3298534878050,3183483695967,1887723729808⟩,⟨3298534878050,3008305111549,2054878401238⟩,⟨3298534878050,2788853652429,2191968624055⟩,⟨3166593482717,2872729067830,2126137671473⟩,⟨3166593482717,3076859079095,1977401398901⟩,⟨3034652087384,2877470233591,1979144020772⟩,⟨3166593482717,2608423586241,2228743809162⟩,⟨2902710692050,2475061183877,2158118879691⟩,⟨2902710692050,2702775053695,2010955143232⟩,⟨2770769296717,2552430334898,2073049310085⟩,⟨2770769296717,2698665213944,1846995906598⟩,⟨2638827901384,2577394408957,1932694762158⟩,⟨2638827901384,2308275340110,2047863233868⟩,⟨2506886506051,2372150882344,1941173190338⟩,⟨2374945110718,2158931388038,1949078871535⟩,⟨2243003715385,2200839384448,1811530118596⟩,⟨2111062320052,1983776306049,1818710051314⟩,⟨1847179529386,1770435543011,1644546543453⟩,⟨1583296738719,1559993911570,1467809428946⟩,⟨3430476273383,3263597016400,2107900969723⟩,⟨1979120924719,1834664163717,1903122901787⟩,⟨2770769296717,2373674630844,2280737676976⟩,⟨2506886506051,2221248042014,2187002788570⟩,⟨2243003715385,2070062675971,2089500388553⟩,⟨3694359064049,3049589234098,2524615005560⟩,⟨3298534878050,2616471190733,2389795307485⟩,⟨3034652087384,2695097700757,2160475410093⟩,⟨2374945110718,2073255890018,2273152366223⟩,⟨2638827901384,2256603005287,2394679778479⟩,⟨3034652087384,2545313173729,2388345142479⟩,⟨3430476273383,3086958852080,2277780745909⟩,⟨2902710692050,2414424385818,2486304290170⟩,⟨2770769296717,2265762048001,2573322619210⟩,⟨3958241854715,3279225848930,2670931566985⟩,⟨3430476273383,2730534799302,2655180733553⟩,⟨3298534878050,2492230217212,2649087277915⟩,⟨3826300459382,3321437623309,2577809824795⟩,⟨3694359064049,2957144664641,2799913524756⟩,⟨3562417668716,3101917691858,2435483028771⟩,⟨3166593482717,2552244803431,2553119540012⟩,⟨3034652087384,2422791708675,2657177818299⟩,⟨2902710692050,2263671240840,2738238188969⟩,⟨3826300459382,2989905618682,2976735421777⟩,⟨3562417668716,2769022993452,2843519448037⟩,⟨3166593482717,2391274903538,2786140656830⟩,⟨4222124645382,3326358074118,3357562589589⟩,⟨3826300459382,3153997449848,2769381106621⟩,⟨3562417668716,2916199653942,2613776369217⟩,⟨3298534878050,2336761014254,2890315130615⟩,⟨3034652087384,2232715426079,2872107146958⟩,⟨3958241854715,3030849060295,3160744352055⟩,⟨3958241854715,3224500199827,2979287506841⟩,⟨3694359064049,2799422574209,3022473461184⟩,⟨3562417668716,2652679847439,3116777932024⟩,⟨3430476273383,2589264392772,2900466999552⟩,⟨4090183250049,3046234246373,3318314023127⟩,⟨4090183250049,3301335197299,3194695065629⟩,⟨4222124645382,3432588349591,3092778793165⟩,⟨4090183250049,3371395671533,2897671083509⟩,⟨3826300459382,2838092674755,3208549039456⟩,⟨3166593482717,2205202729244,3007483395547⟩,⟨3298534878050,2125919209605,3089359548203⟩,⟨3958241854715,2851286016485,3368123576935⟩,⟨3826300459382,2741136880298,3507282018927⟩,⟨3430476273383,2417108141480,3127756456208⟩,⟨3562417668716,2466920162746,3333235322884⟩,⟨4222124645382,3085448484230,3498929016480⟩,⟨4090183250049,2888384072915,3550685037644⟩,⟨3958241854715,2774019733316,3689565302292⟩,⟨4354066040715,3116124909453,3670305742260⟩,⟨4222124645382,2917014789983,3723952983834⟩,⟨4090183250049,2776773558157,3840775031572⟩,⟨3826300459382,2535338814410,3709255447506⟩,⟨3694359064049,2501110210652,3521807287999⟩,⟨3562417668716,2226011036878,3507259054018⟩,⟨3430476273383,2204076191425,3327122263644⟩,⟨4749890226714,3385056158627,3961921343674⟩,⟨4617948831381,3187320543646,4021078080984⟩,⟨4354066040715,2952605625099,3903434206219⟩,⟨4222124645382,2770483923403,3982083052527⟩,⟨4749890226714,3227803809406,4200554157564⟩,⟨4617948831381,3374136493927,3815316148239⟩,⟨4486007436048,2984312180402,4078353410734⟩,⟨4486007436048,3153695660810,3847948095610⟩,⟨4354066040715,2775647001088,4134060984102⟩,⟨4881831622047,3221755337961,4333033683953⟩,⟨4617948831381,3022934892787,4259571553081⟩,⟨4486007436048,2843695113532,4348207478364⟩,⟨4749890226714,3015080196811,4393748331192⟩,⟨5013773017380,3053211878972,4714434182546⟩,⟨4881831622047,3092424279746,4612607024504⟩],
[⟨3345954616756,3237744738502,1855201450624⟩,⟨3485369392687,3183483696697,1955781925970⟩,⟨3485369392687,3008305112279,2130806156877⟩,⟨3624784168617,3258284294685,2183063233538⟩,⟨3624784168617,3082428423878,2360868763295⟩,⟨3903613720478,3037080956464,2622091666750⟩,⟨3624784168617,2795703062635,2441685093352⟩,⟨3764198944548,3093232847634,2525754835750⟩,⟨3485369392687,2788853653159,2275780360718⟩,⟨4182443272339,3205191292815,3091228769321⟩,⟨3903613720478,2946385423807,2905400372782⟩,⟨4043028496409,2976070633226,3089479845714⟩,⟨4043028496409,3137958632356,2874081543477⟩,⟨4182443272339,3014149728077,3280760111213⟩,⟨4182443272339,3256892708819,2774779096220⟩,⟨4321858048270,3026860878927,3445613633904⟩,⟨4461272824200,3063573026169,3633523894012⟩,⟨4461272824200,2898040908822,3866653864844⟩,⟨4740102376062,3127269506641,3997163943535⟩,⟨4600687600131,3091903231872,3812206322962⟩,⟨5018931927923,2988479552574,4565799423758⟩,⟨5158346703853,3189448433460,4504245314837⟩,⟨5576591031645,3079267707507,5255534234824⟩,⟨5716005807575,3091371432629,5416189354854⟩,⟨5297761479784,3023383054010,4901200068791⟩,⟨3206539840825,3102963151273,1906616032626⟩,⟨3345954616756,3081819168156,2046195262281⟩,⟨4879517151992,2998082478870,4424274402568⟩,⟨3067125064895,2884094190123,1880131173996⟩,⟨3485369392687,2616471191463,2481502173469⟩,⟨4740102376062,2961307615954,4235714767015⟩,⟨4461272824200,2754081401541,4132872519179⟩,⟨4600687600131,2757420820163,4292195385147⟩,⟨2927710288964,2880696103698,1707072887947⟩,⟨3764198944548,2908751886713,2712020807863⟩,⟨3206539840825,2886267510723,2048606045385⟩,⟨4043028496409,2826169322773,3329325729136⟩,⟨4321858048270,2871613907289,3686068226068⟩,⟨4321858048270,2762301695952,3984226629015⟩,⟨3345954616756,2876937010967,2202763021024⟩,⟨3624784168617,2727223704006,2754134218445⟩,⟨3764198944548,2462260727759,3455386141141⟩,⟨4043028496409,2730887390800,3636081488587⟩,⟨4182443272339,2761595240812,3825686683107⟩,⟨4182443272339,2836861313092,3496198419479⟩,⟨3485369392687,2125919210336,3204798039794⟩,⟨3903613720478,2494332468813,3651285960532⟩,⟨3485369392687,2492230217942,2748698066237⟩,⟨3903613720478,2790172556199,3135963139786⟩,⟨3764198944548,2762636686304,2949734324064⟩,⟨3764198944548,2647214244726,3230961491334⟩,⟨4182443272339,2548115223681,4029004761710⟩,⟨4043028496409,2526567130051,3846069910636⟩,⟨3345954616756,2611998868237,2313220372822⟩,⟨3624784168617,2586437566157,3007358283335⟩,⟨3485369392687,2336761014984,2997836897104⟩,⟨3624784168617,2414703407755,3242588048260⟩,⟨3903613720478,2714757514386,3459879566537⟩,⟨3624784168617,2202042611533,3449896218901⟩,⟨2927710288964,2714912233837,1909898346583⟩,⟨2788295513034,2714274104565,1734080102782⟩,⟨3206539840825,2702545495576,2237739746566⟩,⟨3764198944548,2222063328327,3637375958824⟩,⟨3067125064895,2714431433929,2081027337067⟩,⟨3067125064895,2484895774016,2235971172495⟩,⟨3345954616756,2555280580830,2645462766282⟩,⟨2788295513034,2595208901604,1996125955907⟩,⟨2648880737103,2390781972830,2005090335582⟩,⟨2788295513034,2323180485487,2119011260277⟩,⟨2927710288964,2566088713261,2143681393098⟩,⟨3206539840825,2551617807817,2473435043976⟩,⟨2927710288964,2385140491202,2359133151752⟩,⟨3067125064895,2422705625576,2571962185209⟩,⟨3206539840825,2428115616089,2750111703032⟩,⟨3345954616756,2393845199164,2886362863621⟩,⟨2927710288964,2275347148963,2659508317531⟩,⟨3345954616756,2207367329539,3115594559272⟩,⟨2509465961173,2415880925595,1844723173822⟩,⟨2788295513034,2269027857624,2473578883918⟩,⟨2509465961173,2177717545235,2013444429738⟩,⟨2370051185242,2223204284143,1868651534444⟩,⟨2648880737103,2236731125109,2258628075414⟩,⟨2648880737103,2085265014339,2528738854374⟩,⟨2230636409312,2005252896534,1876216505310⟩,⟨2509465961173,2088721840400,2345220647616⟩,⟨2370051185242,2088418146192,2154281219231⟩,⟨2230636409312,1843289220913,2148871129497⟩,⟨1951806857451,1793410801942,1695118614390⟩,⟨2091221633381,1854746198541,1960986310244⟩,⟨1672977305589,1583274821178,1511373002475⟩]]


structure Root where
  first : Nat
  middle : Nat
  last : Nat
  tree : Tree
  deriving Repr

def rootBox (i j k : Nat) : Box :=
  [fixedBounds (partition.getD i 0) (partition.getD (i+1) 0) 100,
   fixedBounds (partition.getD j 0) (partition.getD (j+1) 0) 100,
   fixedBounds (partition.getD k 0) (partition.getD (k+1) 0) 100,
   fixedBounds 7 10 10,fixedBounds 7 10 10,
   fixedBounds 0 1 1,fixedBounds 0 1 1,
   fixedBounds 0 1 50000000000,
   fixedBounds 0 1 rateUnit,fixedBounds 0 1 rateUnit]

def checkRoot (r : Root) : Bool :=
  decide (r.first<31 ∧ r.middle<31 ∧ r.last<31) &&
    checkTree rates (oldW r.first r.middle) (oldW r.middle r.last)
      r.tree (rootBox r.first r.middle r.last)

def roots : List Root := [
  ⟨6,20,6,(Tree.split 3 1208919987514690189812111 1208919987514690189812112 Tree.keep (Tree.split 0 145086200375986708873854 145086200375986708873855 (Tree.split 4 1203774577146737264837182 1203774577146737264837183 Tree.keep (Tree.split 1 447316197315105547307613 447316197315105547307614 (Tree.pade 0 0 28) Tree.keep)) Tree.keep))⟩,
  ⟨6,20,7,(Tree.split 3 1208919987514690189812111 1208919987514690189812112 Tree.keep (Tree.split 0 145086200375986708873854 145086200375986708873855 (Tree.split 4 1203774577146737264837182 1203774577146737264837183 Tree.keep (Tree.split 1 447316197315105547307613 447316197315105547307614 (Tree.pade 0 0 28) Tree.keep)) Tree.keep))⟩,
  ⟨7,20,6,Tree.keep⟩,
  ⟨7,20,7,Tree.keep⟩,
  ⟨20,6,20,(Tree.split 4 1208919987514690189812111 1208919987514690189812112 Tree.keep (Tree.split 1 145086200375986708873854 145086200375986708873855 (Tree.split 3 1203774577146737264837182 1203774577146737264837183 Tree.keep (Tree.split 0 447316197315105547307613 447316197315105547307614 (Tree.split 0 441264746188186025100918 441264746188186025100919 (Tree.split 2 447302553257412794641285 447302553257412794641286 (Tree.split 0 438239020624726263997570 438239020624726263997571 (Tree.split 2 441257924159339648767754 441257924159339648767755 (Tree.split 3 1206350198380683219771679 1206350198380683219771680 (Tree.split 0 436726157842996383445897 436726157842996383445898 (Tree.pade 0 0 72) (Tree.split 3 1204416080334731752047819 1204416080334731752047820 Tree.keep (Tree.pade 0 0 72))) (Tree.old 0)) (Tree.split 3 1206350198380683219771679 1206350198380683219771680 (Tree.split 0 436726157842996383445897 436726157842996383445898 (Tree.pade 0 0 72) (Tree.split 3 1204416080334731752047819 1204416080334731752047820 Tree.keep (Tree.pade 0 0 72))) (Tree.old 0))) (Tree.split 3 1205058267774740141138569 1205058267774740141138570 Tree.keep (Tree.pade 0 0 80))) (Tree.split 0 438239020624726263997570 438239020624726263997571 (Tree.split 2 453347182355485940514816 453347182355485940514816 (Tree.split 3 1206350198380683219771679 1206350198380683219771680 (Tree.split 0 436726157842996383445897 436726157842996383445898 (Tree.pade 0 0 72) (Tree.split 3 1204416080334731752047819 1204416080334731752047820 Tree.keep (Tree.pade 0 0 72))) (Tree.old 0)) (Tree.split 3 1206350198380683219771679 1206350198380683219771680 (Tree.split 0 436726157842996383445897 436726157842996383445898 (Tree.pade 0 0 72) (Tree.split 3 1204416080334731752047819 1204416080334731752047820 Tree.keep (Tree.pade 0 0 72))) (Tree.old 0))) (Tree.split 3 1205058267774740141138569 1205058267774740141138570 Tree.keep (Tree.pade 0 0 80)))) (Tree.split 3 1206344699158468665765757 1206344699158468665765758 Tree.keep (Tree.pade 0 0 80))) Tree.keep)) Tree.keep))⟩,
  ⟨20,7,20,Tree.keep⟩]


def checker : Bool := roots.all checkRoot

theorem new_joint_checks : checker = true := by
  decide

theorem root_checked (r : Root) (hr : r ∈ roots) : checkRoot r = true :=
  (List.all_eq_true.mp new_joint_checks) r hr

theorem root_labels : roots.map (fun r => (r.first,r.middle,r.last)) =
    [(6,20,6),(6,20,7),(7,20,6),(7,20,7),(20,6,20),(20,7,20)] := by
  decide

theorem roots_count : roots.length = 6 := by decide

theorem rate_rows_count : rates.map List.length = [92,90] := by decide

theorem target_below_lambda : target40*1000000000 < 2072988593*rateUnit := by
  decide

#print axioms new_joint_checks

end CollatzConjecture.RunGrowthB06.Joint


/-!
Supporting arithmetic for the single B06 joint-run certificate. This file
does not assert actual Collatz pair bounds: those are supplied by the new
complete-domain certificate and the written actual-run adapter. The general
weighted path induction below is elementary, not a separate new criterion.
-/

namespace CollatzConjecture.B06JointRuns

private theorem eliminate_middle {a0 a1 a2 A1 A2 B1 B2 c1 c2 : ℕ}
    (h1 : a1 * A1 = a0 * B1 + c1)
    (h2 : a2 * A2 = a1 * B2 + c2) :
    a2 * (A1 * A2) = a0 * (B1 * B2) + (c1 * B2 + c2 * A1) := by
  calc
    a2 * (A1 * A2) = (a2 * A2) * A1 := by ring
    _ = (a1 * B2 + c2) * A1 := by rw [h2]
    _ = (a1 * A1) * B2 + c2 * A1 := by ring
    _ = (a0 * B1 + c1) * B2 + c2 * A1 := by rw [h1]
    _ = _ := by ring

/-- Elimination uses the same middle integral cofactor on both actual runs. -/
theorem cofactor_two_run_elimination
    {a0 a1 a2 u0 u1 u2 v1 v2 S1 S2 c1 c2 : ℕ}
    (h1 : a1 * 2 ^ (u1 + S1) = a0 * 3 ^ (u0 + v1) + c1)
    (h2 : a2 * 2 ^ (u2 + S2) = a1 * 3 ^ (u1 + v2) + c2) :
    a2 * 2 ^ (u1 + S1 + u2 + S2) =
      a0 * 3 ^ (u0 + v1 + u1 + v2) +
        (c1 * 3 ^ (u1 + v2) + c2 * 2 ^ (u1 + S1)) := by
  convert eliminate_middle h1 h2 using 1 <;> simp only [pow_add] <;> ring

variable {ι : Type*}

/-- Weighted height after an even number of runs, from actual pair estimates. -/
theorem weighted_even_bound (height : ℕ → ℝ) (state : ℕ → ι) (V : ι → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hpair : ∀ n, V (state (n + 2)) * height (n + 2) ≤
      lam * (V (state n) * height n)) (k : ℕ) :
    V (state (2 * k)) * height (2 * k) ≤
      lam ^ k * (V (state 0) * height 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        _ ≤ lam * (V (state (2 * k)) * height (2 * k)) := by
          simpa only [Nat.mul_add, Nat.mul_one] using hpair (2 * k)
        _ ≤ lam * (lam ^ k * (V (state 0) * height 0)) :=
          mul_le_mul_of_nonneg_left ih hlam
        _ = _ := by rw [pow_succ]; ring

/-- A weighted one-run estimate pays for the odd leftover. -/
theorem weighted_odd_bound (height : ℕ → ℝ) (state : ℕ → ι) (V : ι → ℝ)
    {lam gamma : ℝ} (hlam : 0 ≤ lam) (hgamma : 0 ≤ gamma)
    (hpair : ∀ n, V (state (n + 2)) * height (n + 2) ≤
      lam * (V (state n) * height n))
    (hone : ∀ n, V (state (n + 1)) * height (n + 1) ≤
      gamma * (V (state n) * height n)) (k : ℕ) :
    V (state (2 * k + 1)) * height (2 * k + 1) ≤
      gamma * lam ^ k * (V (state 0) * height 0) := by
  calc
    _ ≤ gamma * (V (state (2 * k)) * height (2 * k)) := hone (2 * k)
    _ ≤ gamma * (lam ^ k * (V (state 0) * height 0)) :=
      mul_le_mul_of_nonneg_left (weighted_even_bound height state V hlam hpair k) hgamma
    _ = _ := by ring

private theorem remove_weights {x y w0 wk C A : ℝ}
    (hwk : 0 < wk) (hAy : 0 ≤ A * y) (hosc : w0 ≤ C * wk)
    (h : wk * x ≤ A * (w0 * y)) : x ≤ C * A * y := by
  apply le_of_mul_le_mul_left (a := wk) (a0 := hwk)
  calc
    wk * x ≤ A * (w0 * y) := h
    _ = w0 * (A * y) := by ring
    _ ≤ (C * wk) * (A * y) := mul_le_mul_of_nonneg_right hosc hAy
    _ = wk * (C * A * y) := by ring

theorem height_even_bound (height : ℕ → ℝ) (state : ℕ → ι) (V : ι → ℝ)
    {lam C : ℝ} (hlam : 0 ≤ lam) (h0 : 0 ≤ height 0)
    (hV : ∀ i, 0 < V i) (hosc : ∀ i j, V i ≤ C * V j)
    (hpair : ∀ n, V (state (n + 2)) * height (n + 2) ≤
      lam * (V (state n) * height n)) (k : ℕ) :
    height (2 * k) ≤ C * lam ^ k * height 0 := by
  exact remove_weights (hV (state (2 * k)))
    (mul_nonneg (pow_nonneg hlam _) h0) (hosc (state 0) (state (2 * k)))
    (weighted_even_bound height state V hlam hpair k)

theorem height_odd_bound (height : ℕ → ℝ) (state : ℕ → ι) (V : ι → ℝ)
    {lam gamma C : ℝ} (hlam : 0 ≤ lam) (hgamma : 0 ≤ gamma)
    (h0 : 0 ≤ height 0) (hV : ∀ i, 0 < V i)
    (hosc : ∀ i j, V i ≤ C * V j)
    (hpair : ∀ n, V (state (n + 2)) * height (n + 2) ≤
      lam * (V (state n) * height n))
    (hone : ∀ n, V (state (n + 1)) * height (n + 1) ≤
      gamma * (V (state n) * height n)) (k : ℕ) :
    height (2 * k + 1) ≤ C * gamma * lam ^ k * height 0 := by
  have hw := weighted_odd_bound height state V hlam hgamma hpair hone k
  have h := remove_weights (hV (state (2 * k + 1)))
    (mul_nonneg (mul_nonneg hgamma (pow_nonneg hlam _)) h0)
    (hosc (state 0) (state (2 * k + 1))) hw
  simpa only [mul_assoc] using h

/-- Uniform finite-horizon form, with one explicit odd leftover. -/
theorem height_bound (height : ℕ → ℝ) (state : ℕ → ι) (V : ι → ℝ)
    {lam gamma C : ℝ} (hlam : 0 ≤ lam) (hgamma : 0 ≤ gamma)
    (h0 : 0 ≤ height 0) (hV : ∀ i, 0 < V i)
    (hosc : ∀ i j, V i ≤ C * V j)
    (hpair : ∀ n, V (state (n + 2)) * height (n + 2) ≤
      lam * (V (state n) * height n))
    (hone : ∀ n, V (state (n + 1)) * height (n + 1) ≤
      gamma * (V (state n) * height n)) (n : ℕ) :
    height n ≤ C * gamma ^ (n % 2) * lam ^ (n / 2) * height 0 := by
  by_cases heven : n % 2 = 0
  · have hn : 2 * (n / 2) = n := by omega
    simpa only [heven, pow_zero, mul_one, hn] using
      height_even_bound height state V hlam h0 hV hosc hpair (n / 2)
  · have hodd : n % 2 = 1 := by omega
    have hn : 2 * (n / 2) + 1 = n := by omega
    simpa only [hodd, pow_one, hn] using
      height_odd_bound height state V hlam hgamma h0 hV hosc hpair hone (n / 2)

#print axioms cofactor_two_run_elimination
#print axioms weighted_even_bound
#print axioms weighted_odd_bound
#print axioms height_bound

end CollatzConjecture.B06JointRuns


/-!
Finite endpoint weights and elementary consumer for the same single B06
certificate. The pair matrix is DEFINED by the max of inherited one-run
products with the six certified joint bounds clamped in; no new literal
matrix or new actual-edge hypothesis is hidden in the finite arithmetic.
Actual joint bounds come from the separate complete-domain certificate and
written Padé adapter. This file alone is not a formal analytic bridge.

Source certificate SHA256:
f1da3dbe0f4934b4d887b3762905ed6e06507c83ca59353f67fe436d7f9b7b85.
-/

namespace CollatzConjecture.B06JointRuns.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev W : Matrix (Fin 31) (Fin 31) ℕ := RunGrowth14409.W

def pairBound : ℕ := 2279275062000

def isFreshTriple (i j k : Fin 31) : Bool :=
  (((i.val == 6 || i.val == 7) && j.val == 20) && (k.val == 6 || k.val == 7)) ||
    ((i.val == 20 && (j.val == 6 || j.val == 7)) && k.val == 20)

def tripleBound (i j k : Fin 31) : ℕ :=
  if isFreshTriple i j k then min (W i j * W j k) (pairBound * 2 ^ 40)
  else W i j * W j k

/-- The pair matrix uses scale `2^80`. -/
def P (i k : Fin 31) : ℕ :=
  (Finset.univ : Finset (Fin 31)).sup (fun j => tripleBound i j k)

theorem tripleBound_le_P (i j k : Fin 31) : tripleBound i j k ≤ P i k := by
  unfold P
  exact Finset.le_sup (f := fun j => tripleBound i j k) (Finset.mem_univ j)

def V : Fin 31 → ℕ :=
  ![1353005980634816722326980250139, 1357109708387574858759879984550, 1352044942611590319960394298487, 1346677790698558561891687929408,
    1344561088686746382247143999656, 1334334389200067275647486907649, 1324101302279652366051619998342, 1324101302279652366051619998342,
    1318459296440501558484618480423, 1313308081438391632040910106660, 1304508939133412139095248920312, 1294194623133462250256292023810,
    1287162576237380015309045417850, 1281971381582158903853358511890, 1286533934688043533416014128228, 1294596086377916666621909173982,
    1296648705782270571993976362227, 1291244902472911054167197139844, 1280437295853310519523602597458, 1280437295853310519523602597458,
    1281077831300564020903692718109, 1273409074564157997614384629866, 1268905801777136095704704345706, 1267650600228229401496703205376,
    1267650600228229401496703205376, 1267650600228229401496703205376, 1267650600228229401496703205376, 1267650600228229401496703205376,
    1267650600228229401496703205376, 1267650600228229401496703205376, 1267650600228229401496703205376]

noncomputable def lam : ℝ := 2072988593 / 1000000000

noncomputable def gamma : ℝ := 2009178665378595874317724024832 / 1353005980634816722326980250139

noncomputable def C : ℝ := 678554854193787429379939992275 / 633825300114114700748351602688

private theorem finite_checks :
    (∀ i : Fin 31, 0 < V i) ∧
    (∀ i k : Fin 31, 1000000000 * P i k * V k < 2072988593 * 2 ^ 80 * V i) ∧
    (∀ i j : Fin 31,
      1353005980634816722326980250139 * W i j * V j ≤
        2009178665378595874317724024832 * 2 ^ 40 * V i) ∧
    (∀ i j : Fin 31,
      633825300114114700748351602688 * V i ≤ 678554854193787429379939992275 * V j) := by
  decide

theorem V_pos (i : Fin 31) : 0 < V i := finite_checks.1 i

theorem weighted_pair (i k : Fin 31) :
    1000000000 * P i k * V k < 2072988593 * 2 ^ 80 * V i :=
  finite_checks.2.1 i k

theorem weighted_one (i j : Fin 31) :
    1353005980634816722326980250139 * W i j * V j ≤
      2009178665378595874317724024832 * 2 ^ 40 * V i :=
  finite_checks.2.2.1 i j

theorem weight_oscillation_exact (i j : Fin 31) :
    633825300114114700748351602688 * V i ≤ 678554854193787429379939992275 * V j :=
  finite_checks.2.2.2 i j

theorem C_le : C ≤ (11 / 10 : ℝ) := by norm_num [C]

/-- This uses the published upper dyadic enclosure of theta as a NUMBER.
The analytic assertion log_2(3) is below it remains a separate input. -/
theorem low_rho_lt_pairBound :
    (7 / 10 : ℝ) * (1742684699132 / (2 : ℝ) ^ 40) ^ 2 <
      (pairBound : ℝ) / (2 : ℝ) ^ 40 := by
  norm_num [pairBound]

/-- Strict improvement over a lower bound for the OLD true one-run optimum. -/
theorem strict_pair_gain :
    lam ≤ (287958232599 / 200000000000 : ℝ) ^ 2 - 1 / 100000 := by
  norm_num [lam]

theorem weighted_pair_real (i k : Fin 31) :
    (V k : ℝ) * ((P i k : ℝ) / (2 : ℝ) ^ 80) ≤ lam * (V i : ℝ) := by
  have h : (1000000000 : ℝ) * (P i k : ℝ) * (V k : ℝ) ≤
      2072988593 * (2 : ℝ) ^ 80 * (V i : ℝ) := by
    exact_mod_cast (Nat.le_of_lt (weighted_pair i k))
  norm_num [lam] at h ⊢
  nlinarith only [h]

theorem weighted_one_real (i j : Fin 31) :
    (V j : ℝ) * ((W i j : ℝ) / (2 : ℝ) ^ 40) ≤ gamma * (V i : ℝ) := by
  have h : (1353005980634816722326980250139 : ℝ) * (W i j : ℝ) * (V j : ℝ) ≤
      2009178665378595874317724024832 * (2 : ℝ) ^ 40 * (V i : ℝ) := by
    exact_mod_cast weighted_one i j
  norm_num [gamma] at h ⊢
  nlinarith only [h]

theorem weight_oscillation_real (i j : Fin 31) :
    (V i : ℝ) ≤ C * (V j : ℝ) := by
  have h : (633825300114114700748351602688 : ℝ) * (V i : ℝ) ≤
      678554854193787429379939992275 * (V j : ℝ) := by
    exact_mod_cast weight_oscillation_exact i j
  norm_num [C] at h ⊢
  nlinarith only [h]

private theorem weighted_step {a b c vi vj rate : ℝ}
    (ha : 0 ≤ a) (hvj : 0 ≤ vj) (hedge : b ≤ c * a)
    (hcoef : vj * c ≤ rate * vi) : vj * b ≤ rate * (vi * a) := by
  calc
    vj * b ≤ vj * (c * a) := mul_le_mul_of_nonneg_left hedge hvj
    _ = (vj * c) * a := by ring
    _ ≤ (rate * vi) * a := mul_le_mul_of_nonneg_right hcoef ha
    _ = _ := by ring

/-- Concrete parity envelope from the certified pair and one-run matrices.
The displayed hypotheses are actual-edge estimates; their analytic
instantiation is explicitly outside this elementary matrix consumer. -/
theorem height_bound (height : ℕ → ℝ) (state : ℕ → Fin 31)
    (hheight : ∀ n, 0 ≤ height n)
    (hpair : ∀ n, height (n + 2) ≤
      ((P (state n) (state (n + 2)) : ℝ) / (2 : ℝ) ^ 80) * height n)
    (hone : ∀ n, height (n + 1) ≤
      ((W (state n) (state (n + 1)) : ℝ) / (2 : ℝ) ^ 40) * height n)
    (n : ℕ) :
    height n ≤ C * gamma ^ (n % 2) * lam ^ (n / 2) * height 0 := by
  apply B06JointRuns.height_bound height state (fun i => (V i : ℝ))
      (by norm_num [lam]) (by norm_num [gamma]) (hheight 0)
  · intro i
    exact_mod_cast V_pos i
  · exact weight_oscillation_real
  · intro t
    exact weighted_step (hheight t) (by positivity) (hpair t)
      (weighted_pair_real (state t) (state (t + 2)))
  · intro t
    exact weighted_step (hheight t) (by positivity) (hone t)
      (weighted_one_real (state t) (state (t + 1)))

noncomputable def nu : ℝ := 359947 / 250000

/-- The scalar envelope uses 1.105, distinct from the parity weight
oscillation, which is still at most 1.1. -/
noncomputable def Cbar : ℝ := 221 / 200

theorem scalar_comparisons :
    C ≤ (1070571 / 1000000 : ℝ) ∧
    gamma ≤ (742487 / 500000 : ℝ) ∧
    lam ≤ nu ^ 2 ∧
    (1070571 / 1000000 : ℝ) ≤ Cbar ∧
    (1070571 / 1000000 : ℝ) * (742487 / 500000 : ℝ) ≤ Cbar * nu := by
  norm_num [C, gamma, lam, nu, Cbar]

/-- A rational all-horizon scalar corollary of the parity envelope, with
prefactor 1.105 (not 1.1). Actual edge estimates are the same hypotheses. -/
theorem height_scalar_bound (height : ℕ → ℝ) (state : ℕ → Fin 31)
    (hheight : ∀ n, 0 ≤ height n)
    (hpair : ∀ n, height (n + 2) ≤
      ((P (state n) (state (n + 2)) : ℝ) / (2 : ℝ) ^ 80) * height n)
    (hone : ∀ n, height (n + 1) ≤
      ((W (state n) (state (n + 1)) : ℝ) / (2 : ℝ) ^ 40) * height n)
    (n : ℕ) :
    height n ≤ Cbar * nu ^ n * height 0 := by
  have hparity := height_bound height state hheight hpair hone n
  have hlam : 0 ≤ lam := by norm_num [lam]
  have hpow := pow_le_pow_left₀ hlam scalar_comparisons.2.2.1 (n / 2)
  by_cases heven : n % 2 = 0
  · have hn : 2 * (n / 2) = n := by omega
    have hC : C ≤ Cbar := scalar_comparisons.1.trans scalar_comparisons.2.2.2.1
    calc
      height n ≤ C * lam ^ (n / 2) * height 0 := by
        simpa only [heven, pow_zero, mul_one] using hparity
      _ ≤ Cbar * (nu ^ 2) ^ (n / 2) * height 0 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hC hpow (pow_nonneg hlam _) (by norm_num [Cbar])) (hheight 0)
      _ = _ := by rw [← pow_mul, hn]
  · have hodd : n % 2 = 1 := by omega
    have hn : 2 * (n / 2) + 1 = n := by omega
    have hCgamma : C * gamma ≤ Cbar * nu := by
      calc
        C * gamma ≤ (1070571 / 1000000 : ℝ) * (742487 / 500000 : ℝ) :=
          mul_le_mul scalar_comparisons.1 scalar_comparisons.2.1
            (by norm_num [gamma]) (by norm_num)
        _ ≤ Cbar * nu := scalar_comparisons.2.2.2.2
    calc
      height n ≤ (C * gamma) * lam ^ (n / 2) * height 0 := by
        simpa only [hodd, pow_one] using hparity
      _ ≤ (Cbar * nu) * (nu ^ 2) ^ (n / 2) * height 0 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hCgamma hpow (pow_nonneg hlam _) (by norm_num [Cbar, nu])) (hheight 0)
      _ = Cbar * nu ^ (2 * (n / 2) + 1) * height 0 := by
        rw [← pow_mul, pow_succ]
        ring
      _ = _ := by rw [hn]

#print axioms weighted_pair
#print axioms weighted_one
#print axioms weight_oscillation_exact
#print axioms low_rho_lt_pairBound
#print axioms strict_pair_gain
#print axioms height_bound
#print axioms scalar_comparisons
#print axioms height_scalar_bound

end CollatzConjecture.B06JointRuns.Certificate

namespace CollatzConjecture.B06JointRuns.Certificate

/-- The displayed lower enclosure is supported by an actual frozen-W cycle. -/
theorem baseline_cycle_lower_certificate :
    (287958232599 : Nat)^2 * (2^40)^2 ≤
      200000000000^2 * W 6 20 * W 20 6 := by
  decide

/-- Every clamped triple has exactly one of the six checked joint root labels. -/
theorem fresh_labels_match (i j k : Fin 31) :
    isFreshTriple i j k = true ↔
      (i.val,j.val,k.val) ∈ RunGrowthB06.Joint.roots.map
        (fun r => (r.first,r.middle,r.last)) := by
  rw [RunGrowthB06.Joint.root_labels]
  simp [isFreshTriple]
  tauto

#print axioms baseline_cycle_lower_certificate
#print axioms fresh_labels_match

end CollatzConjecture.B06JointRuns.Certificate
