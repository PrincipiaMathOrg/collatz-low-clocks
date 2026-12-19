import Collatz.Community.Ledger.PairedWalkDensity
import Collatz.Community.Ledger.WalletParentLiteral
import Collatz.Ledger.ShortcutBlockTransport
namespace CollatzConjecture.WalletMergerEnvelopes
open PairedWalk (State lo hi)
abbrev Band := ℤ × ℤ
abbrev Table := Array (Array Band)
def atBand (b:Table) (n k:ℕ) : Band := ((b[n]?).getD #[])[k]?.getD (1,0)
def Inside (b:Band) (x:ℤ) : Prop := b.1≤x ∧ x≤b.2
instance (b:Band) (x:ℤ):Decidable (Inside b x):=inferInstanceAs (Decidable (_ ∧ _))
inductive Form | one (z:ℤ) | three (z:ℤ) | neg
def image (f:Form) (x:ℤ) : ℤ := match f with
  | .one z=>(x+z)/2 | .three z=>(3*x+z)/2 | .neg=>(1-3*x)/2
def back (f:Form) (b:Band) : Band := match f with
  | .one z=>(2*b.1-z,2*b.2+1-z)
  | .three z=>((2*b.1-z+2)/3,(2*b.2+1-z)/3)
  | .neg=>((-2*b.2+2)/3,(1-2*b.1)/3)
theorem back_sound {f:Form} {b:Band} {x:ℤ} (hit:Inside b (image f x)) : Inside (back f b) x :=by
  cases f <;> simp only [Inside,back,image] at * <;> omega

def contains (big little:Band) : Bool :=
  decide (little.2<little.1 ∨ big.1≤little.1 ∧ little.2≤big.2)
def covers (cur prev:Band) (f:Form) : Bool :=
  decide (prev.2<prev.1) || contains cur (back f prev)
theorem cover_sound {cur prev:Band} {f:Form} {x:ℤ} (ok:covers cur prev f=true)
    (hit:Inside prev (image f x)) : Inside cur x :=by
  have b:=back_sound hit
  simp only [covers,Bool.or_eq_true,decide_eq_true_eq,contains] at ok
  unfold Inside at *;omega
def cell (b:Table) (n k:ℕ) : Bool :=
  let prev:=atBand b n
  let cur:=atBand b (n+1) k
  covers cur (prev k) (.one 0) && covers cur (prev (k+1)) (.three 1) &&
    covers cur (prev k) (.three (1-3^k)) &&
    (if k=0 then covers cur (prev 1) .neg else covers cur (prev (k-1)) (.one (-(3:ℤ)^(k-1))))
def valid (b:Table) (N:ℕ) : Bool := decide (Inside (atBand b 0 0) 0) &&
  (List.range N).all (fun n=>(List.range (n+2)).all (cell b n))

def Reach : ℕ → State → Prop
  | 0,s=>s=(0,0)
  | n+1,s=>Reach n (lo s) ∨ Reach n (hi s)

theorem grade {n:ℕ} {s:State} (hit:Reach n s) : s.1≤n :=by
  induction n generalizing s with
  | zero => change s=(0,0) at hit;rw [hit]
  | succ n ih =>
    have b:=PairedWalk.grades s
    rcases hit with h|h
    · have:=ih h;omega
    · have:=ih h;omega

theorem constrain {b:Table} {n k:ℕ} {x:ℤ} (ok:cell b n k=true)
    (hlt:Inside (atBand b n (lo (k,x)).1) (lo (k,x)).2 ∨
         Inside (atBand b n (hi (k,x)).1) (hi (k,x)).2) :
    Inside (atBand b (n+1) k) x :=by
  simp only [cell,Bool.and_eq_true] at ok
  rcases ok with ⟨⟨⟨one,three⟩,same⟩,other⟩
  by_cases even:x%2=0
  · simp only [lo,hi,even,if_true] at hlt
    rcases hlt with h|h
    · apply cover_sound one;simpa [image] using h
    · apply cover_sound same;convert h using 2 <;> simp [image] <;> ring
  · simp only [lo,hi,if_neg even] at hlt
    rcases hlt with h|h
    · exact cover_sound three h
    · by_cases z:k=0
      · subst k;simp only [if_true] at h other;exact cover_sound other h
      · simp only [if_neg z] at h other;apply cover_sound other;simpa [image,sub_eq_add_neg] using h

theorem necessary {b:Table} {N:ℕ} (checked:valid b N=true) {n:ℕ} {s:State} (cap:n≤N) (hit:Reach n s) :
    Inside (atBand b n s.1) s.2 :=by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at checked
  induction n generalizing s with
  | zero => change s=(0,0) at hit;rw [hit];exact checked.1
  | succ n ih =>
    obtain ⟨k,x⟩:=s
    have g:=grade hit
    apply constrain (checked.2 n (by omega) k (by change k≤n+1 at g;omega))
    rcases hit with h|h
    · exact Or.inl (ih (by omega) h)
    · exact Or.inr (ih (by omega) h)

def test (b:Table) : ℕ → State → Bool
  | n,s=> decide (Inside (atBand b n s.1) s.2) && match n with
    | 0=>decide (s=(0,0))
    | d+1=>test b d (lo s) || test b d (hi s)
theorem test_sound {b:Table} {N n:ℕ} (valid:valid b N=true) {s:State} (cap:n≤N) (hit:Reach n s) :
    test b n s=true :=by
  have fine:=necessary valid cap hit
  induction n generalizing s with
  | zero => simp only [test,decide_eq_true fine,Bool.true_and,decide_eq_true_eq];exact hit
  | succ n ih =>
    simp only [test,decide_eq_true fine,Bool.true_and,Bool.or_eq_true]
    rcases hit with h|h
    · exact Or.inl (ih (by omega) h (necessary valid (by omega) h))
    · exact Or.inr (ih (by omega) h (necessary valid (by omega) h))
theorem extend {n:ℕ} {s:State} (hit:Reach n s) : Reach (n+1) s :=by
  induction n generalizing s with
  | zero => change s=(0,0) at hit;subst s;exact Or.inl rfl
  | succ n ih =>
    rcases hit with h|h
    · exact Or.inl (ih h)
    · exact Or.inr (ih h)

theorem realize_word {p q:WalletPairedWords.Arm} {s:State} {d r:ℕ} (small:r<2^d)
    (rel:PairedWalk.Holds s p q) (w:PairedWalk.Win p q d r) : Reach d s :=by
  induction d generalizing p q s r with
  | zero =>
    have z:r=0:=by rw [pow_zero] at small;omega
    subst r;apply (PairedWalk.same_iff rel).mp
    simpa [PairedWalk.Win] using w
  | succ d ih =>
    let b:=r%2
    let t:=r/2
    have split:r=b+2*t:=by dsimp [b,t];omega
    have lt:t<2^d:=by dsimp [t];rw [pow_succ] at small;omega
    have next:= (PairedWalk.next_win p q d b t).mp (split ▸ w)
    by_cases ev:WalletPairedWords.val p b%2=0
    · exact Or.inl (ih lt (PairedWalk.move_lo rel ev) next)
    · have od:WalletPairedWords.val p b%2=1:=by omega
      rcases PairedWalk.move_hi rel od with h|h
      · exact Or.inr (ih lt h next)
      · exact Or.inr (ih lt h (fun n=>(next n).symm))

#print axioms test_sound
end CollatzConjecture.WalletMergerEnvelopes

namespace CollatzConjecture.WalletParentDistance
open WalletMergerEnvelopes (Table Reach)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
def deck:Table := #[
#[(0,0)],
#[(0,1),(1,2)],
#[(-1,3),(1,5),(5,8)],
#[(-3,7),(-1,11),(5,17),(19,26)],
#[(-7,15),(-5,23),(1,35),(19,53),(65,80)],
#[(-15,31),(-13,47),(-7,71),(11,107),(65,161),(211,242)],
#[(-31,63),(-29,95),(-23,143),(-5,215),(49,323),(211,485),(665,728)],
#[(-63,127),(-61,191),(-55,287),(-37,431),(17,647),(179,971),(665,1457),(2059,2186)],
#[(-127,255),(-125,383),(-119,575),(-101,863),(-47,1295),(115,1943),(601,2915),(2059,4373),(6305,6560)],
#[(-255,511),(-253,767),(-247,1151),(-229,1727),(-175,2591),(-13,3887),(473,5831),(1931,8747),(6305,13121),(19171,19682)],
#[(-511,1023),(-509,1535),(-503,2303),(-485,3455),(-431,5183),(-269,7775),(217,11663),(1675,17495),(6049,26243),(19171,39365),(58025,59048)],
#[(-1023,2047),(-1021,3071),(-1015,4607),(-997,6911),(-943,10367),(-781,15551),(-295,23327),(1163,34991),(5537,52487),(18659,78731),(58025,118097),(175099,177146)],
#[(-2047,4095),(-2045,6143),(-2039,9215),(-2021,13823),(-1967,20735),(-1805,31103),(-1319,46655),(139,69983),(4513,104975),(17635,157463),(57001,236195),(175099,354293),(527345,531440)],
#[(-4095,8191),(-4093,12287),(-4087,18431),(-4069,27647),(-4015,41471),(-3853,62207),(-3367,93311),(-1909,139967),(2465,209951),(15587,314927),(54953,472391),(173051,708587),(527345,1062881),(1586131,1594322)],
#[(-8191,16383),(-8189,24575),(-8183,36863),(-8165,55295),(-8111,82943),(-7949,124415),(-7463,186623),(-6005,279935),(-1631,419903),(11491,629855),(50857,944783),(168955,1417175),(523249,2125763),(1586131,3188645),(4766585,4782968)],
#[(-16383,32767),(-16381,49151),(-16375,73727),(-16357,110591),(-16303,165887),(-16141,248831),(-15655,373247),(-14197,559871),(-9823,839807),(3299,1259711),(42665,1889567),(160763,2834351),(515057,4251527),(1577939,6377291),(4766585,9565937),(14316139,14348906)],
#[(-32767,65535),(-32765,98303),(-32759,147455),(-32741,221183),(-32687,331775),(-32525,497663),(-32039,746495),(-30581,1119743),(-26207,1679615),(-13085,2519423),(26281,3779135),(144379,5668703),(498673,8503055),(1561555,12754583),(4750201,19131875),(14316139,28697813),(42981185,43046720)],
#[(-65535,131071),(-65533,196607),(-65527,294911),(-65509,442367),(-65455,663551),(-65293,995327),(-64807,1492991),(-63349,2239487),(-58975,3359231),(-45853,5038847),(-6487,7558271),(111611,11337407),(465905,17006111),(1528787,25509167),(4717433,38263751),(14283371,57395627),(42981185,86093441),(129009091,129140162)],
#[(-131071,262143),(-131069,393215),(-131063,589823),(-131045,884735),(-130991,1327103),(-130829,1990655),(-130343,2985983),(-128885,4478975),(-124511,6718463),(-111389,10077695),(-72023,15116543),(46075,22674815),(400369,34012223),(1463251,51018335),(4651897,76527503),(14217835,114791255),(42915649,172186883),(129009091,258280325),(387158345,387420488)],
#[(-262143,524287),(-262141,786431),(-262135,1179647),(-262117,1769471),(-262063,2654207),(-261901,3981311),(-261415,5971967),(-259957,8957951),(-255583,13436927),(-242461,20155391),(-203095,30233087),(-84997,45349631),(269297,68024447),(1332179,102036671),(4520825,153055007),(14086763,229582511),(42784577,344373767),(128878019,516560651),(387158345,774840977),(1161737179,1162261466)],
#[(-524287,1048575),(-524285,1572863),(-524279,2359295),(-524261,3538943),(-524207,5308415),(-524045,7962623),(-523559,11943935),(-522101,17915903),(-517727,26873855),(-504605,40310783),(-465239,60466175),(-347141,90699263),(7153,136048895),(1070035,204073343),(4258681,306110015),(13824619,459165023),(42522433,688747535),(128615875,1033121303),(386896201,1549681955),(1161737179,2324522933),(3485735825,3486784400)],
#[(-1048575,2097151),(-1048573,3145727),(-1048567,4718591),(-1048549,7077887),(-1048495,10616831),(-1048333,15925247),(-1047847,23887871),(-1046389,35831807),(-1042015,53747711),(-1028893,80621567),(-989527,120932351),(-871429,181398527),(-517135,272097791),(545747,408146687),(3734393,612220031),(13300331,918330047),(41998145,1377495071),(128091587,2066242607),(386371913,3099363911),(1161212891,4649045867),(3485735825,6973568801),(10458256051,10460353202)],
#[(-2097151,4194303),(-2097149,6291455),(-2097143,9437183),(-2097125,14155775),(-2097071,21233663),(-2096909,31850495),(-2096423,47775743),(-2094965,71663615),(-2090591,107495423),(-2077469,161243135),(-2038103,241864703),(-1920005,362797055),(-1565711,544195583),(-502829,816293375),(2685817,1224440063),(12251755,1836660095),(40949569,2754990143),(127043011,4132485215),(385323337,6198727823),(1160164315,9298091735),(3484687249,13947137603),(10458256051,20920706405),(31376865305,31381059608)],
#[(-4194303,8388607),(-4194301,12582911),(-4194295,18874367),(-4194277,28311551),(-4194223,42467327),(-4194061,63700991),(-4193575,95551487),(-4192117,143327231),(-4187743,214990847),(-4174621,322486271),(-4135255,483729407),(-4017157,725594111),(-3662863,1088391167),(-2599981,1632586751),(588665,2448880127),(10154603,3673320191),(38852417,5509980287),(124945859,8264970431),(383226185,12397455647),(1158067163,18596183471),(3482590097,27894275207),(10456158899,41841412811),(31376865305,62762119217),(94134790219,94143178826)],
#[(-8388607,16777215),(-8388605,25165823),(-8388599,37748735),(-8388581,56623103),(-8388527,84934655),(-8388365,127401983),(-8387879,191102975),(-8386421,286654463),(-8382047,429981695),(-8368925,644972543),(-8329559,967458815),(-8211461,1451188223),(-7857167,2176782335),(-6794285,3265173503),(-3605639,4897760255),(5960299,7346640383),(34658113,11019960575),(120751555,16529940863),(379031881,24794911295),(1153872859,37192366943),(3478395793,55788550415),(10451964595,83682825623),(31372671001,125524238435),(94134790219,188286357653),(282412759265,282429536480)],
#[(-16777215,33554431),(-16777213,50331647),(-16777207,75497471),(-16777189,113246207),(-16777135,169869311),(-16776973,254803967),(-16776487,382205951),(-16775029,573308927),(-16770655,859963391),(-16757533,1289945087),(-16718167,1934917631),(-16600069,2902376447),(-16245775,4353564671),(-15182893,6530347007),(-11994247,9795520511),(-2428309,14693280767),(26269505,22039921151),(112362947,33059881727),(370643273,49589822591),(1145484251,74384733887),(3470007185,111577100831),(10443575987,167365651247),(31364282393,251048476871),(94126401611,376572715307),(282412759265,564859072961),(847255055011,847288609442)],
#[(-33554431,67108863),(-33554429,100663295),(-33554423,150994943),(-33554405,226492415),(-33554351,339738623),(-33554189,509607935),(-33553703,764411903),(-33552245,1146617855),(-33547871,1719926783),(-33534749,2579890175),(-33495383,3869835263),(-33377285,5804752895),(-33022991,8707129343),(-31960109,13060694015),(-28771463,19591041023),(-19205525,29386561535),(9492289,44079842303),(95585731,66119763455),(353866057,99179645183),(1128707035,148769467775),(3453229969,223154201663),(10426798771,334731302495),(31347505177,502096953743),(94109624395,753145430615),(282395982049,1129718145923),(847255055011,1694577218885),(2541798719465,2541865828328)],
#[(-67108863,134217727),(-67108861,201326591),(-67108855,301989887),(-67108837,452984831),(-67108783,679477247),(-67108621,1019215871),(-67108135,1528823807),(-67106677,2293235711),(-67102303,3439853567),(-67089181,5159780351),(-67049815,7739670527),(-66931717,11609505791),(-66577423,17414258687),(-65514541,26121388031),(-62325895,39182082047),(-52759957,58773123071),(-24062143,88159684607),(62031299,132239526911),(320311625,198359290367),(1095152603,297538935551),(3419675537,446308403327),(10393244339,669462604991),(31313950745,1004193907487),(94076069963,1506290861231),(282362427617,2259436291847),(847221500579,3389154437771),(2541798719465,5083731656657),(7625463267259,7625597484986)],
#[(-134217727,268435455),(-134217725,402653183),(-134217719,603979775),(-134217701,905969663),(-134217647,1358954495),(-134217485,2038431743),(-134216999,3057647615),(-134215541,4586471423),(-134211167,6879707135),(-134198045,10319560703),(-134158679,15479341055),(-134040581,23219011583),(-133686287,34828517375),(-132623405,52242776063),(-129434759,78364164095),(-119868821,117546246143),(-91171007,176319369215),(-5077565,264479053823),(253202761,396718580735),(1028043739,595077871103),(3352566673,892616806655),(10326135475,1338925209983),(31246841881,2008387814975),(94008961099,3012581722463),(282295318753,4518872583695),(847154391715,6778308875543),(2541731610601,10167463313315),(7625463267259,15251194969973),(22876524019505,22876792454960)],
#[(-268435455,536870911),(-268435453,805306367),(-268435447,1207959551),(-268435429,1811939327),(-268435375,2717908991),(-268435213,4076863487),(-268434727,6115295231),(-268433269,9172942847),(-268428895,13759414271),(-268415773,20639121407),(-268376407,30958682111),(-268258309,46438023167),(-267904015,69657034751),(-266841133,104485552127),(-263652487,156728328191),(-254086549,235092492287),(-225388735,352638738431),(-139295293,528958107647),(118985033,793437161471),(893826011,1190155742207),(3218348945,1785233613311),(10191917747,2677850419967),(31112624153,4016775629951),(93874743371,6025163444927),(282161101025,9037745167391),(847020173987,13556617751087),(2541597392873,20334926626631),(7625329049531,30502389939947),(22876524019505,45753584909921),(68629840493971,68630377364882)],
#[(-536870911,1073741823),(-536870909,1610612735),(-536870903,2415919103),(-536870885,3623878655),(-536870831,5435817983),(-536870669,8153726975),(-536870183,12230590463),(-536868725,18345885695),(-536864351,27518828543),(-536851229,41278242815),(-536811863,61917364223),(-536693765,92876046335),(-536339471,139314069503),(-535276589,208971104255),(-532087943,313456656383),(-522522005,470184984575),(-493824191,705277476863),(-407730749,1057916215295),(-149450423,1586874322943),(625390555,2380311484415),(2949913489,3570467226623),(9923482291,5355700839935),(30844188697,8033551259903),(93606307915,12050326889855),(281892665569,18075490334783),(846751738531,27113235502175),(2541328957417,40669853253263),(7625060614075,61004779879895),(22876255584049,91507169819843),(68629840493971,137260754729765),(205890058352825,205891132094648)]]
theorem checked : WalletMergerEnvelopes.valid deck 30=true:=by decide +kernel
theorem cutoff:¬Reach 30 (15,-5791591):=by
  intro h
  have accept:=WalletMergerEnvelopes.test_sound checked (Nat.le_refl _) h
  have reject:WalletMergerEnvelopes.test deck 30 (15,-5791591)=false:=by decide +kernel
  rw [reject] at accept;contradiction
theorem necessary {d r:ℕ} {p q:WalletPairedWords.Arm} (cap:r<2^d)
    (rel:PairedWalk.Holds (15,-5791591) p q) (hit:PairedWalk.Win p q d r) :31≤d:=by
  by_contra! denied
  have init:=WalletMergerEnvelopes.realize_word cap rel hit
  have grows (k:ℕ) : Reach (d+k) (15,-5791591):=by
    induction k with
    | zero=>exact init
    | succ k ih=>exact WalletMergerEnvelopes.extend ih
  exact cutoff (by simpa only [Nat.add_sub_of_le (by omega: d≤30)] using grows (30-d))
#print axioms cutoff
#print axioms necessary
end CollatzConjecture.WalletParentDistance
namespace CollatzConjecture.WalletScalarCylinder
open WalletPairedWords (Arm val)
open PairedWalk (Holds Win)
local notation "T" => shortcutStep
theorem integer_slope {a b x y u c B:ℤ} (line:y=u*x+c) (cost:|a*x-b*y|≤B)
    (nonneg:0≤b) (bound:b≤B) (size:B*(1+|c|)<x) : a=b*u :=by
  have xp:0≤x:=le_of_lt ((mul_nonneg (nonneg.trans bound) (by positivity)).trans_lt size)
  have loss:|a-b*u| *x≤B*(1+|c|):=by
    calc
      _=|(a-b*u)*x|:=by rw [abs_mul,abs_of_nonneg xp]
      _=|(a*x-b*y)+b*c|:=by rw [line];congr 1;ring
      _≤|a*x-b*y|+|b*c|:=abs_add_le .. 
      _≤B+B*|c|:=by rw [abs_mul,abs_of_nonneg nonneg];exact add_le_add cost (mul_le_mul_of_nonneg_right bound (abs_nonneg _))
      _=_:=by ring
  by_contra ne
  have big:1≤|a-b*u|:=by
    have z:a-b*u≠0:=sub_ne_zero.mpr ne
    have p:=abs_pos.mpr z
    omega
  have lower:x≤|a-b*u| *x:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right big xp
  linarith

theorem slope {d x y u:ℕ} {c:ℤ} (line:(y:ℤ)=u*x+c)
    (size:3^d*(1+c.natAbs)<x) (hit:T^[d] x=T^[d] y) :
    shortcutSlope d x=shortcutSlope d y*u :=by
  let a:=shortcutSlope d x
  let b:=shortcutSlope d y
  let B:ℕ:=3^d
  have bx:=shortcutIterate_add_one_bounds d x
  have byy:=shortcutIterate_add_one_bounds d y
  rw [hit] at bx
  have lb:a*x≤2^d*(T^[d] y+1):=by
    exact (Nat.mul_le_mul_left a (Nat.le_succ _)).trans bx.1
  have rb:b*y≤2^d*(T^[d] y+1):=by
    exact (Nat.mul_le_mul_left b (Nat.le_succ _)).trans byy.1
  have l1:a*x≤b*y+B:=lb.trans byy.2
  have l2:b*y≤a*x+B:=rb.trans bx.2
  have cost:|(a:ℤ)*x-(b:ℤ)*y|≤B:=by
    have h1:(a:ℤ)*x≤b*y+B:=by exact_mod_cast l1
    have h2:(b:ℤ)*y≤a*x+B:=by exact_mod_cast l2
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have cash:(B:ℤ)*(1+|c|)<x:=by
    rw [←Int.natCast_natAbs];exact_mod_cast size
  have result:=integer_slope line cost (show 0≤(b:ℤ) by positivity)
    (show (b:ℤ)≤B by exact_mod_cast shortcutSlope_le_three_pow d y) cash
  exact_mod_cast result

theorem word_of_slope {p q:Arm} {k d t:ℕ} {c:ℤ} (rel:Holds (k,c) p q)
    (same:shortcutSlope d (val p t)=shortcutSlope d (val q t)*3^k) (hit:T^[d] (val p t)=T^[d] (val q t)) :
    Win p q d (t%2^d) :=by
  have scale:q.slope=3^k*p.slope:=by
    have a:=rel 0;have b:=rel 1
    simp only [val,mul_zero,add_zero,mul_one,Nat.cast_add,mul_add] at a b
    have val:(q.slope:ℤ)=3^k*p.slope:=by linarith
    exact_mod_cast val
  have line:(val q t:ℤ)=(3^k:ℕ)* (val p t:ℤ)+c:=by exact_mod_cast rel t
  let r:=t%2^d
  let L:=t/2^d
  have split : r+2^d*L=t :=Nat.mod_add_div .. 
  have shift (p:Arm) (n:ℕ):val p (r+2^d*n)=val p r+2^d*(p.slope*n):=by unfold val;ring
  have st (p:Arm):shortcutSlope d (val p t)=shortcutSlope d (val p r):=by
    rw [←split,shift,shortcutSlope_add_pow]
  rw [st,st] at same
  have multiples (n:ℕ) : shortcutSlope d (val p r)*(p.slope*n)=shortcutSlope d (val q r)*(q.slope*n):=by
    rw [same,scale];ring
  have atBase:T^[d] (val p r)=T^[d] (val q r):=by
    rw [←split,shift,shift,shortcutIterate_add_pow,shortcutIterate_add_pow,multiples] at hit
    exact Nat.add_right_cancel hit
  intro n
  change T^[d] (val p (r+2^d*n))=T^[d] (val q (r+2^d*n))
  rw [shift,shift,shortcutIterate_add_pow,shortcutIterate_add_pow,atBase,multiples]
theorem word {p q:Arm} {k d t:ℕ} {c:ℤ} (rel:Holds (k,c) p q)
    (size:3^d*(1+c.natAbs)<val p t) (hit:T^[d] (val p t)=T^[d] (val q t)) :
    Win p q d (t%2^d) :=by
  apply word_of_slope rel _ hit
  exact slope (by exact_mod_cast rel t) size hit

theorem gap (i j:ℕ) (ne:i≠j) : 2*(3:ℤ)^j≤3*|3^i-3^j| :=by
  rcases lt_or_gt_of_ne ne with h|h
  · have op:(3:ℤ)^i*3≤3^j:=by
      rw [←pow_succ];exact pow_le_pow_right₀ (by decide) h
    have nonneg:(0:ℤ)≤3^i:=by positivity
    rw [abs_of_nonpos (by linarith)];linarith
  · have op:(3:ℤ)^j*3≤3^i:=by
      rw [←pow_succ];exact pow_le_pow_right₀ (by decide) h
    have nonneg:(0:ℤ)≤3^j:=by positivity
    rw [abs_of_nonneg (by linarith)];linarith

theorem robust_slope {d k x y:ℕ} {c:ℤ} (line:(y:ℤ)=(3:ℤ)^k*x+c)
    (size:3*(3^d+c.natAbs)<2*3^k*x) (hit:T^[d] x=T^[d] y) :
    shortcutSlope d x=shortcutSlope d y*3^k :=by
  let a:=shortcutSlope d x
  let b:=shortcutSlope d y
  let B:ℕ:=3^d
  have bx:=shortcutIterate_add_one_bounds d x
  have byy:=shortcutIterate_add_one_bounds d y
  rw [hit] at bx
  have l1:a*x≤b*y+B:=((Nat.mul_le_mul_left a (Nat.le_succ _)).trans bx.1).trans byy.2
  have l2:b*y≤a*x+B:=((Nat.mul_le_mul_left b (Nat.le_succ _)).trans byy.1).trans bx.2
  have cost:|(a:ℤ)*x-(b:ℤ)*y|≤B:=by
    have h1:(a:ℤ)*x≤b*y+B:=by exact_mod_cast l1
    have h2:(b:ℤ)*y≤a*x+B:=by exact_mod_cast l2
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have pb:1≤(b:ℤ):=by dsimp [b];rw [shortcutSlope_eq_three_pow];push_cast;exact one_le_pow₀ (by decide)
  have cp:0≤(b:ℤ):=by omega
  have ab:|(a:ℤ)-b*3^k| *(x:ℤ)≤B+b*|c|:=by
    calc
      _=|((a:ℤ)-b*3^k)*x|:=by rw [abs_mul,abs_of_nonneg (by positivity : 0≤(x:ℤ))]
      _=|((a:ℤ)*x-b*y)+b*c|:=by rw [line];congr 1;ring
      _≤|(a:ℤ)*x-b*y|+|b*c|:=abs_add_le ..
      _≤B+b*|c|:=by rw [abs_mul,abs_of_nonneg cp];linarith
  let i:=shortcutOddCount d x
  let j:=shortcutOddCount d y+k
  have az:(a:ℤ)=3^i:=by dsimp [a,i];rw [shortcutSlope_eq_three_pow];push_cast;rfl
  have bz:(b:ℤ)*3^k=3^j:=by dsimp [b,j];rw [shortcutSlope_eq_three_pow,pow_add];push_cast;rfl
  by_contra neq
  have ne:i≠j:=by
    intro eq;rw [eq,←bz] at az;exact neq (by exact_mod_cast az)
  have lim:=gap i j ne
  rw [←az,←bz] at lim
  have cx:0≤(x:ℤ):=by positivity
  have force:=mul_le_mul_of_nonneg_right lim cx
  have bb:(B:ℤ)≤b*B:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right pb (by positivity : 0≤(B:ℤ))
  have threshold:(3:ℤ)*(B+|c|)<2*3^k*x:=by rw [←Int.natCast_natAbs];exact_mod_cast size
  have costly:=mul_lt_mul_of_pos_left threshold (by omega:0<(b:ℤ))
  nlinarith [force,ab,bb,costly]

theorem scaled_word {p q:Arm} {k d t:ℕ} {c:ℤ} (rel:Holds (k,c) p q)
    (size:3*(3^d+c.natAbs)<2*3^k*val p t) (hit:T^[d] (val p t)=T^[d] (val q t)) :
    Win p q d (t%2^d) :=
  word_of_slope rel (robust_slope (rel t) size hit) hit
theorem physical_iff {p q:Arm} {k d:ℕ} {c:ℤ} (rel:Holds (k,c) p q) :
    (∃ t,T^[d] (val p t)=T^[d] (val q t)) ↔
    (∃ r<2^d,Win p q d r) ∨ (∃ t,2*3^k*val p t≤3*(3^d+c.natAbs) ∧ T^[d] (val p t)=T^[d] (val q t)) :=by
  constructor
  · rintro ⟨t,hit⟩
    by_cases big:3*(3^d+c.natAbs)<2*3^k*val p t
    · exact Or.inl ⟨_,Nat.mod_lt _ (by positivity),scaled_word rel big hit⟩
    · exact Or.inr ⟨t,by omega,hit⟩
  · rintro (⟨r,_,win⟩|⟨t,_,hit⟩)
    · exact ⟨r,by simpa using win 0⟩
    · exact ⟨t,hit⟩
#print axioms physical_iff
#print axioms scaled_word
#print axioms word
end CollatzConjecture.WalletScalarCylinder
namespace CollatzConjecture.WalletLiteralEarliest
open WalletPairedWords (Arm val)
open WalletDenseTritUpper (C)
local notation "T" => shortcutStep
def h (u:ℕ) := 98136644743129816110631314193+3^61*u
def n (u:ℕ) := 455516768052065945954+2^69*u
def O (u:ℕ) := 82+288*h u
def p:Arm := ⟨1661952695949631934675123,2153693963075557766310747,by decide +kernel⟩
def q:Arm := ⟨23847204672580545314883409348970,30903154382632612361920641803529,by decide +kernel⟩
theorem aligned (u:ℕ) : T^[5] (O u)=val q u ∧ T^[89] (C (n u))=val p u :=by
  have a:O u=28263353686021387039861818487666+2^5*(3^63*u):=by unfold O h;ring
  have b:C (n u)=28204397637619094171471339626546+2^89*(3^10*u):=by unfold C n;ring
  rw [a,b,shortcutIterate_add_pow,shortcutIterate_add_pow,shortcutSlope_eq_three_pow,shortcutSlope_eq_three_pow]
  have left:T^[5] 28263353686021387039861818487666=23847204672580545314883409348970:=by decide +kernel
  have right:T^[89] 28204397637619094171471339626546=1661952695949631934675123:=by decide +kernel
  have so:shortcutOddCount 5 28263353686021387039861818487666=3:=by decide +kernel
  have sc:shortcutOddCount 89 28204397637619094171471339626546=41:=by decide +kernel
  rw [left,right,so,sc];unfold val q p;constructor <;> ring
theorem rel:PairedWalk.Holds (15,-5791591) p q :=by
  intro u;change ((q.base+q.slope*u:ℕ):ℤ)=3^15*((p.base+p.slope*u:ℕ):ℤ)-5791591
  unfold q p;push_cast;ring
theorem no_earlier (u j:ℕ) (early:j<36) : T^[j] (O u)≠T^[j+84] (C (n u)) :=by
  intro hit
  have extend:=congrArg (T^[35-j]) hit
  rw [←Function.iterate_add_apply,←Function.iterate_add_apply] at extend
  rw [show 35-j+j=30+5 by omega,show 35-j+(j+84)=30+89 by omega,Function.iterate_add_apply _ 30 5,
    Function.iterate_add_apply _ 30 89,(aligned u).1,(aligned u).2] at extend
  have big:3^30*(1+(-5791591:ℤ).natAbs)<val p u:=by unfold val p;norm_num;omega
  have word:=WalletScalarCylinder.word rel big extend.symm
  have need:=WalletParentDistance.necessary (Nat.mod_lt u (by positivity)) rel word
  omega
theorem sharp (v:ℕ) : T^[36] (O (176638392+2^31*v))=T^[120] (C (n (176638392+2^31*v))) :=by
  have l:O (176638392+2^31*v)=WalletParentLiteral.O v:=by unfold O h WalletParentLiteral.O WalletParentLiteral.h;ring
  have r:n (176638392+2^31*v)=WalletParentLiteral.n v:=by unfold n WalletParentLiteral.n;ring
  rw [l,r];exact WalletParentLiteral.lower v
#print axioms no_earlier
#print axioms sharp
end CollatzConjecture.WalletLiteralEarliest
