import Collatz.Community.Ledger.SparseMixedGate
import Collatz.Community.Ledger.SparseGate881Paid
namespace CollatzConjecture.SparseMixedPhase
open Function SparseMixedGate SparseReverseBlocks
open SparseGate881Paid (Small)
set_option maxRecDepth 75000
set_option maxHeartbeats 16000000

def D (q : ℕ) := 19683*3^q*27
def E (q : ℕ) := 19683*3^q*2+31547*2^(q+4)

theorem identity {l q w v : ℕ} (h : Link l q w v) :
    D q*buyer v+E q=2^(q+4+16)*tower (81*l) := by
  have a : 27*buyer v+2=16*(2^q*w) := by rw [h.bin];unfold tower buyer;omega
  have b : 19683*(3^q*w)+31547=65536*tower (81*l) := by rw [h.tern];unfold tower;omega
  unfold D E
  rw [pow_add,pow_add]
  linear_combination 19683*3^q*a + 16*2^q*b

structure Test where
  j : ℕ
  x : ℕ
  deriving Inhabited

def accepts (q : ℕ) (t : Test) : Bool := decide (
  t.j≤q+4+16+77 ∧ t.x<2^t.j ∧ 2^t.j ∣ D q*t.x+E q ∧
  0<shortcutStep^[t.j] t.x ∧ 196609*shortcutStep^[t.j] t.x ≤ t.x ∧
  196609*shortcutSlope t.j t.x ≤ 2^t.j)

def tests : Array Test := #[
  ⟨78,156688046753661852914522⟩,
  ⟨81,850709203770730849292506⟩,
  ⟨78,3720337199595240946138⟩,
  ⟨81,2159144186951753811804122⟩,
  ⟨86,23946344716966117299930074⟩,
  ⟨89,149692320474854910364982234⟩,
  ⟨70,767810589432513113050⟩,
  ⟨75,10860269414058243623898⟩,
  ⟨78,23098002860489983380442⟩,
  ⟨97,118242370775859146744952343514⟩,
  ⟨70,753028459128505650138⟩,
  ⟨48,70864567290842⟩,
  ⟨78,237696754301875412552666⟩,
  ⟨89,535854390188276283029867482⟩,
  ⟨50,668119077506010⟩,
  ⟨55,30163610259442650⟩,
  ⟨58,200697858564312026⟩,
  ⟨59,290368159421582298⟩,
  ⟨48,87313957276634⟩,
  ⟨116,45789615301469469868939723946871770⟩,
  ⟨108,246024663320520640687060365626330⟩,
  ⟨113,4282597592347787527533156159212506⟩,
  ⟨59,386785230014925786⟩,
  ⟨75,8861000496478876617690⟩,
  ⟨62,2610594478228523994⟩,
  ⟨105,3358078538671855142670275464154⟩,
  ⟨105,23773129222250911532884672662490⟩,
  ⟨121,2539570846423432088504329764791143386⟩,
  ⟨113,10102024480147755799927860140461018⟩,
  ⟨116,23401314878358444402642388804717530⟩,
  ⟨58,7263928659233754⟩,
  ⟨97,83744946666006242975113825242⟩,
  ⟨64,12049597549349719002⟩,
  ⟨66,1656412760506387418⟩,
  ⟨75,26828591335457438583770⟩,
  ⟨80,1141925552121499523501018⟩,
  ⟨81,1507534207349289296350170⟩,
  ⟨113,3196090765017139955501953465207770⟩,
  ⟨61,1921240031660887002⟩,
  ⟨75,26807246685552213773274⟩,
  ⟨66,8672874744903125978⟩,
  ⟨78,113901901004689453370330⟩,
  ⟨61,2194024468465601498⟩,
  ⟨80,85448090723493272374234⟩,
  ⟨72,3561841984691872746458⟩,
  ⟨75,30825361861898123365338⟩,
  ⟨64,12638434954291203034⟩,
  ⟨75,2350934383082816949210⟩,
  ⟨78,17425112839839698930650⟩,
  ⟨81,354891974623306355067866⟩,
  ⟨70,592927246940979612634⟩,
  ⟨85,3819332248953432752802778⟩,
  ⟨124,20848311178765511345771827639282584538⟩,
  ⟨127,72713110377116988903196582673654500314⟩,
  ⟨72,4129081616758255143898⟩,
  ⟨70,114608937717213973466⟩,
  ⟨75,7276557324334947388378⟩,
  ⟨139,115087372593325514217464526561349988797402⟩,
  ⟨74,2378946772765061434330⟩,
  ⟨81,458197992834128081865690⟩,
  ⟨83,5081468566539805584280538⟩,
  ⟨85,21058857691566301782756314⟩,
  ⟨72,4481875597167950318554⟩,
  ⟨81,931836593670694529158106⟩,
  ⟨78,158549082100790125415386⟩,
  ⟨80,448974620797273306057690⟩,
  ⟨75,349804924657010756570⟩,
  ⟨115,506675538503520023120453969660890⟩,
  ⟨81,992046766327282505632730⟩,
  ⟨96,5410141731972670738919869402⟩,
  ⟨78,274247060931096433150938⟩,
  ⟨83,8585612070781672009255898⟩,
  ⟨80,425362788382925079989210⟩,
  ⟨89,523285779771710043140410330⟩]

theorem verified : ∀ n : Fin 74, accepts (n.val+3) tests[n.val]! = true := by decide +kernel

theorem short {l q w v : ℕ} (h : Link l q w v) (p : 2^77∣tower (81*l))
    (lo : q<77) : Small (buyer v) := by
  have lt:=h.depth
  let n : Fin 74 := ⟨q-3,by omega⟩
  let t:=tests[n.val]!
  have chk : accepts q t=true := by
    have f:=verified n
    rw [show n.val+3=q by unfold n;simp;omega] at f
    exact f
  obtain ⟨jle,xle,div,pos,small,slope⟩:=of_decide_eq_true chk
  have dv : 2^t.j ∣ D q*buyer v+E q := by
    rw [identity h]
    apply dvd_trans (pow_dvd_pow 2 jle)
    rw [pow_add]
    exact Nat.mul_dvd_mul_left _ p
  have odd : Odd (D q) := ((by decide : Odd (19683:ℕ)).mul
    ((by decide : Odd (3:ℕ)).pow)).mul (by decide)
  have cp : Nat.Coprime (2^t.j) (D q) := (Nat.coprime_two_left.mpr odd).pow_left _
  have eq : D q*buyer v+E q ≡ D q*t.x+E q [MOD 2^t.j] :=
    (Nat.modEq_zero_iff_dvd.mpr dv).trans (Nat.modEq_zero_iff_dvd.mpr div).symm
  have r : buyer v % 2^t.j=t.x := Eq.trans
    (Nat.ModEq.cancel_left_of_coprime cp (Nat.ModEq.add_right_cancel' _ eq)) (Nat.mod_eq_of_lt xle)
  let z:=buyer v/2^t.j
  have e : buyer v=t.x+2^t.j*z := by
    have f:=Nat.mod_add_div (buyer v) (2^t.j);rw [r] at f;exact f.symm
  refine ⟨t.j,?_⟩
  rw [e,shortcutIterate_add_pow,mul_add,←mul_assoc]
  exact ⟨by omega,Nat.add_le_add small (Nat.mul_le_mul_right z slope)⟩

theorem deep {k : ℕ} (dt : 2^77∣tower k) : Small (buyer k) := by
  refine ⟨81,?_⟩
  unfold tower at dt
  have ct : 17+243*k ≡ 17+243*133081340225067203388437 [MOD 2^77] :=
    (Nat.modEq_zero_iff_dvd.mpr dt).trans (by decide +kernel)
  have cop : Nat.Coprime (2^77) 243 := by decide +kernel
  have km : k%2^77=133081340225067203388437 :=
    Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_left_cancel' 17 ct)
  let j:=k/2^77
  have ks : k=133081340225067203388437+2^77*j := by
    have h:=Nat.mod_add_div k (2^77);rw [km] at h;exact h.symm
  have form : buyer k=19163712992409677287934938+2^81*(9*j) := by
    unfold buyer;rw [ks];ring
  rw [form,shortcutIterate_add_pow,
    show shortcutStep^[81] 19163712992409677287934938=96360755860673435683 by decide +kernel,
    show shortcutSlope 81 19163712992409677287934938=3^40 by decide +kernel]
  clear ct km dt ks;omega


theorem both {l q w v : ℕ} (h : Link l q w v) (p : 2^77∣tower (81*l)) :
    Small (B l) ∧ Small (buyer v) := by
  refine ⟨deep p,?_⟩
  by_cases e : q<77
  · exact short h p e
  apply deep
  rw [← h.bin]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

#print axioms verified
#print axioms both
end CollatzConjecture.SparseMixedPhase
