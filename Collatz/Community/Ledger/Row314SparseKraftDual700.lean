import Collatz.Ledger.MixedResiduesMore
import Collatz.Community.Ledger.Row314CriticalOriginal
import Collatz.Community.Ledger.Row314H1TernaryDonor858
import Collatz.Community.Ledger.OneFamilySourceArmPayment
import Mathlib.Tactic.Positivity

namespace CollatzConjecture.Row314SparseKraftDual700
open Function
open Row314CommonRank (Below)
open Row314CriticalTransfer (Active Inv Link)
open Row314CriticalOriginal (old L)
open ThreeLowPairRank (Q)
open OneFamilyChainEndToEnd (V label_iterate)
open TriplingOneFamilySparseRequests (RequestRay parent source)

private abbrev Form := ℕ × ℕ
private def eval (f : Form) (j : ℕ) := f.1+f.2*j

/-- A short fixed parity word, or a consecutive block of odd steps. -/
private inductive Segment where
  | word (clock residue endpoint slope : ℕ)
  | odds (clock : ℕ)

private def clock : Segment → ℕ
  | .word h _ _ _ => h
  | .odds h => h

private def out (f : Form) : Segment → Form
  | .word h _ a m => (a+m*(f.1/2^h), m*(f.2/2^h))
  | .odds h => (3^h*((f.1+1)/2^h)-1, 3^h*(f.2/2^h))

private def valid (f : Form) : Segment → Bool
  | .word h r a m => decide (f.1 % 2^h=r ∧ f.2 % 2^h=0 ∧
      shortcutStep^[h] r=a ∧ shortcutSlope h r=m)
  | .odds h => decide ((f.1+1) % 2^h=0 ∧ f.2 % 2^h=0 ∧ 0<(f.1+1)/2^h)

private theorem odd_run (k z : ℕ) (pos : 0<z) :
    shortcutStep^[k] (2^k*z-1)=3^k*z-1 := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have positive : 0<2^k*z := by positivity
    have num : 2^(k+1)*z=2*(2^k*z) := by rw [pow_succ]; ring
    have odd : ¬Even (2*(2^k*z)-1) := by rw [Nat.even_iff]; omega
    have move : shortcutStep (2^(k+1)*z-1)=2^k*(3*z)-1 := by
      rw [num,shortcutStep,ite_eq_right odd]
      have three : 2^k*(3*z)=3*(2^k*z) := by ring
      omega
    rw [iterate_succ_apply,move,ih _ (by omega),pow_succ,Nat.mul_assoc]

private theorem combine {u v r m p q : ℕ} (base : u=r+m*p) (stride : v=m*q) (j : ℕ) :
    u+v*j=r+m*(p+q*j) := by rw [base,stride]; ring

private theorem decompose {u m r : ℕ} (h : u%m=r) : u=r+m*(u/m) := by
  rw [← h, Nat.mod_add_div]

private theorem segment_sound {f : Form} {s : Segment} (ok : valid f s=true) (j : ℕ) :
    shortcutStep^[clock s] (eval f j)=eval (out f s) j := by
  cases s with
  | word h r a m =>
    obtain ⟨hr,hs,ha,hm⟩ := of_decide_eq_true ok
    have stride := decompose hs
    rw [Nat.zero_add] at stride
    change shortcutStep^[h] (f.1+f.2*j)=(a+m*(f.1/2^h))+(m*(f.2/2^h))*j
    rw [combine (decompose hr) stride j,shortcutIterate_add_pow,ha,hm]
    ring
  | odds h =>
    obtain ⟨hr,hs,hp⟩ := of_decide_eq_true ok
    have stride := decompose hs
    rw [Nat.zero_add] at stride
    have total := combine (decompose hr) stride j
    rw [Nat.zero_add] at total
    have shape : f.1+f.2*j=2^h*((f.1+1)/2^h+f.2/2^h*j)-1 := by omega
    change shortcutStep^[h] (f.1+f.2*j)=3^h*((f.1+1)/2^h)-1+(3^h*(f.2/2^h))*j
    have pos : 0<3^h*((f.1+1)/2^h) := Nat.mul_pos (by positivity) hp
    rw [shape,odd_run h _ (by omega),Nat.mul_add,←Nat.mul_assoc]
    omega

private def length : List Segment → ℕ
  | [] => 0
  | p::ps => length ps+clock p

private def result (f : Form) : List Segment → Form
  | [] => f
  | p::ps => result (out f p) ps

private def valid_path (f : Form) : List Segment → Bool
  | [] => true
  | p::ps => valid f p && valid_path (out f p) ps

private theorem run {ps : List Segment} {f : Form} (ok : valid_path f ps=true) (j : ℕ) :
    shortcutStep^[length ps] (eval f j)=eval (result f ps) j := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    rw [length,iterate_add_apply,segment_sound first j,ih rest,result]

private theorem meeting (f g : Form) (ps qs : List Segment) (h k : ℕ) (j : ℕ)
    (hp : valid_path f ps=true) (hq : valid_path g qs=true)
    (clocks : length ps=h ∧ length qs=k) (same : result f ps=result g qs) :
    shortcutStep^[h] (eval f j)=shortcutStep^[k] (eval g j) := by
  rw [← clocks.1,← clocks.2,run hp,run hq,same]

def buyer (j : ℕ) : ℕ := 10130061200802258560012537576787824120050166014691944590346016796609414209416330245657028498754733570210930244801419715456167652740830287347259193246192901246611261430338732977184662506524560305055962577577628362432138591903361075869563736056554838484623055122636598530483947541505675970309611717283246995415802393967344045986010561569753293331993089101421530 + 2662393621346645568477415693460973049778473530086343498874072740168367627944656288952526261951859075497065144306820697291154994748752864012533813863119967200848909286372830229019096577154882149620528728699275881328985437668170094180896714902057492972436022022156274248634425168290148287881450286532871512999374560944469112258564512809939155081857640607596639616 * j
private def buyerLow : Form := (10130061200802258560012537576787824120050166014691944590346016796609414209416330245657028498754733570210930244801419715456167652740830287347259193246192901246611261430338732977184662506524560305055962577577628362432138591903361075869563736056554838484623055122636598530483947541505675970309611717283246995415802393967344045986010561569753293331993089101421530, 2662393621346645568477415693460973049778473530086343498874072740168367627944656288952526261951859075497065144306820697291154994748752864012533813863119967200848909286372830229019096577154882149620528728699275881328985437668170094180896714902057492972436022022156274248634425168290148287881450286532871512999374560944469112258564512809939155081857640607596639616)
private def buyerHigh : Form := (91170550807220327040112838191090417080451494132227501313114151169484727884746972210913256488792602131898372203212777439105508874667472586125332739215736111219501352873048596794661962558721042745503663198198655261889247327130249682826073624508993546361607496103729386774355527873551083732786505455549222958742221545706096413874095054127779639987937801912793769, 23961542592119810116296741241148757448006261770777091489866654661515308651501906600572736357566731679473586298761386275620394952738775776112804324768079704807640183577355472061171869194393939346584758558293482931960868939013530847628070434118517436751924198199406468237709826514611334590933052578795843616994371048500222010327080615289452395736718765468369756544)
private theorem buyer_upper (j : ℕ) :
    9*buyer j-1=eval buyerHigh j := by
  unfold buyer eval buyerHigh
  dsimp only
  omega

def donor (j : ℕ) : ℕ := 975343665499602249034529457407507995208991112645843843077780420839421425579118351503951237763748924494972532216706231737318645464421415212104666200791751257182234441357356495739904907148128954140937268029594448681048182755441243639847874322 + 256340875160887054056081489837434603947656793082312539689608481462795986234305570437024121112802349813853690293379973577532088443277405200931234252300835405854083958276512399519978066214066866110820739087114562474229724596917283569519489449984 * j
private def donorLow : Form := (975343665499602249034529457407507995208991112645843843077780420839421425579118351503951237763748924494972532216706231737318645464421415212104666200791751257182234441357356495739904907148128954140937268029594448681048182755441243639847874322, 256340875160887054056081489837434603947656793082312539689608481462795986234305570437024121112802349813853690293379973577532088443277405200931234252300835405854083958276512399519978066214066866110820739087114562474229724596917283569519489449984)
private def donorHigh : Form := (8778092989496420241310765116667571956880920013812594587700023787554792830212065163535561139873740320454752789950356085635867809179792736908941995807125761314640109972216208461659144164333160587268435412266350038129433644798971192758630868897, 2307067876447983486504733408536911435528911137740812857206476333165163876108750133933217090015221148324683212640419762197788795989496646808381108270707518652686755624488611595679802595926601794997386651784031062268067521372255552125675405049856)
private theorem donor_upper (j : ℕ) :
    9*donor j-1=eval donorHigh j := by
  unfold donor eval donorHigh
  dsimp only
  omega

private def buyerLowPath : List Segment :=
  [.word 7 90 20 27]
private def donorLowPath : List Segment :=
  [.word 16 28434 949 2187,
   .word 16 20977 2105 6561,
   .word 16 22334 6709 19683,
   .word 12 3318 197 243,
   .odds 700,
   .word 16 22620 6803 19683,
   .word 15 31442 2099 2187]
private theorem hitLow (j : ℕ) :
    shortcutStep^[7] (eval buyerLow j)=shortcutStep^[791] (eval donorLow j) :=
  meeting buyerLow donorLow buyerLowPath donorLowPath 7 791 j
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def buyerHighPath : List Segment :=
  [.word 3 1 2 9]
private def donorHighPath : List Segment :=
  [.word 16 59297 5939 6561,
   .word 16 42090 157 243,
   .word 16 22330 20128 59049,
   .word 9 227 4 9,
   .odds 703,
   .word 16 2326 2105 59049,
   .word 11 281 101 729]
private theorem hitHigh (j : ℕ) :
    shortcutStep^[3] (eval buyerHigh j)=shortcutStep^[787] (eval donorHigh j) :=
  meeting buyerHigh donorHigh buyerHighPath donorHighPath 3 787 j
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def rayParameter (j : ℕ) : ℕ := 46149447426103116090685805284523065225785040521973311995241156256974593688920838249888421831248770329299552977021626299208755529568181814974231827858565721902459474191491875198673228614153064328844663716130548031034001850671732 + 12129047596099288555851402253613301212944422008724192274523844047078523067862319424459987568973800608988185396071336509423215469094646987433158494336259227650034804500162889887111447543996862850197367181200909912116350366045437952 * j

theorem contacts (j : ℕ) :
    shortcutStep^[7] (buyer j)=shortcutStep^[791] (donor j) ∧
    shortcutStep^[3] (9*buyer j-1)=shortcutStep^[787] (9*donor j-1) := by
  constructor
  · exact hitLow j
  · rw [buyer_upper,donor_upper]
    exact hitHigh j

theorem ray_address (j : ℕ) : donor j=Row314Ray40Price.buyer (rayParameter j) := by
  unfold donor Row314Ray40Price.buyer rayParameter
  omega

theorem original_tariff (j : ℕ) : old (donor j)=L*donor j := by
  rw [ray_address,Row314CriticalOriginal.original_buyer]

private theorem physical (j : ℕ) : 0<donor j ∧ donor j%9=1 := by
  unfold donor
  omega

theorem margin (j : ℕ) : 1769481*(L*donor j)<buyer j := by
  have rate : 1769481*L ≤ 2^392 := by decide +kernel
  have ratio : 2^392*donor j<buyer j := by
    unfold donor buyer
    omega
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ rate).trans_lt ratio

theorem sparse_price (j : ℕ) : V (donor j)<V (buyer j) := by
  have sparse_bound (x : ℕ) : x ≤ V x ∧ V x ≤ 1769481*x := by
    unfold OneFamilyChainEndToEnd.V TriplingOneFamilySparseRequests.rank
    split <;> constructor <;> omega
  have small : 1769481*donor j<buyer j := by unfold donor buyer; omega
  exact (sparse_bound _).2.trans_lt (small.trans_le (sparse_bound _).1)

theorem dual_price (j : ℕ) :
    1769481*old (donor j)<buyer j ∧ V (donor j)<V (buyer j) :=
  ⟨by rw [original_tariff]; exact margin j, sparse_price j⟩

private theorem transfer {P : ℕ → Prop} (inv : Inv P) (j : ℕ)
    (paid : Q P (donor j)) : Q P (buyer j) := by
  obtain ⟨lo,hi⟩ := contacts j
  have left := label_iterate inv 7 (buyer j)
  have right := label_iterate inv 3 (9*buyer j-1)
  rw [lo] at left
  rw [hi] at right
  exact (left.trans (label_iterate inv 791 (donor j)).symm).trans
    (paid.trans ((label_iterate inv 787 (9*donor j-1)).trans right.symm))

theorem from_three {P : ℕ → Prop} (inv : Inv P) (b j : ℕ)
    (near : buyer j ≤ 1769481*b) (floor : b ≤ old b)
    (below : Below old P b) : Q P (buyer j) := by
  have strict : 1769481*old (donor j)<1769481*b := (dual_price j).1.trans_le near
  have cheaper : old (donor j)<b := Nat.lt_of_mul_lt_mul_left strict
  exact transfer inv j (below _ (physical j).1 (physical j).2 (cheaper.trans_le floor))

theorem from_height_one {P : ℕ → Prop} (inv : Inv P) (h j : ℕ)
    (near : buyer j ≤ 1769481*(82+576*h))
    (below : Below old P (82+576*h)) : Q P (buyer j) :=
  from_three inv _ j near (Row314H1TernaryDonor858.height_one_floor h) below

theorem from_active_three {P : ℕ → Prop} (inv : Inv P) (b j : ℕ)
    (active : Active old b) (near : buyer j ≤ 1769481*b)
    (below : Below old P b) : Q P (buyer j) := by
  apply from_three inv b j near _ below
  rcases (Row314CriticalOriginal.two_original active).2 with h|h
  · exact h.ge
  · rw [h]
    exact Nat.le_mul_of_pos_left _ Row314CriticalOriginal.lp

theorem from_sparse {P : ℕ → Prop} (inv : Inv P) (j : ℕ)
    (below : Below V P (buyer j)) : Q P (buyer j) :=
  transfer inv j (below _ (physical j).1 (physical j).2 (sparse_price j))

theorem inactive (j : ℕ) : ¬Active V (buyer j) := by
  rintro ⟨_,P,inv,below,failed⟩
  exact failed (from_sparse inv j below)

theorem no_link {U : ℕ → ℕ} (b j : ℕ) : ¬Link U b V (buyer j) :=
  fun edge => inactive j edge.flip.active

theorem arms {q : RequestRay} (mem : q ∈ TriplingMersenneSupport.paperRequests)
    (t j : ℕ) (addr : parent q t=buyer j) :
    OneFamilySourceArmPayment.ArmPaid (source q t) (buyer j) := by
  obtain ⟨_,bound⟩ := OneFamilyPaperRequestBounds.paper_ray_bounds q mem
  obtain ⟨_,_,room⟩ := bound t
  rw [addr] at room
  have small : 1769481*donor j<buyer j := by unfold donor buyer; omega
  obtain ⟨positive,res⟩ := physical j
  obtain ⟨lo,hi⟩ := contacts j
  exact ⟨⟨donor j, ⟨positive, by omega, Or.inr (Or.inl (by omega))⟩, 7, 791, lo⟩,
    ⟨9*donor j-1, ⟨by omega, by omega, Or.inr (Or.inl (by omega))⟩, 3, 787, hi⟩⟩

end CollatzConjecture.Row314SparseKraftDual700
