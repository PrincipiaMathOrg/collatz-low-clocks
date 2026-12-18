import Collatz.Community.Ledger.Row314ThirtySevenRelativeMergers
import Collatz.Community.Ledger.Row314Exact29Crest1865

namespace CollatzConjecture.Row314ThirtySevenMergerClients
open Row314ThirtySevenRelativeMergers (issuer raw Sync)
open Row314CommonRank (Below)
set_option maxRecDepth 8192

structure Ray where
  run : ℕ
  first : ℕ
  stride : ℕ
  index : ℕ
  clock : ℕ
  result : ℕ
  resultStep : ℕ

def rayChecked (r : Ray) : Bool := decide (
  r.first<r.stride ∧ Nat.Coprime 1162261467 r.stride ∧
  Nat.ModEq r.stride (321148848+1162261467*r.first) r.index ∧
  Row314AffineWordReplay.run r.clock (issuer r.first) (990677827584*r.stride) =
    some (r.result,r.resultStep) ∧
  Row314AffineWordReplay.run r.clock (9*issuer r.first-1) (9*990677827584*r.stride) =
    some (r.result,r.resultStep))

def firstRays : List Ray := [
  ⟨29,297704808,536870912,464828328,53,9247804396764347,16677181699666569⟩,
  ⟨30,1071619432,17179869184,9209624488,58,28087116288607457,450283905890997363⟩,
  ⟨31,1174773096,4294967296,4184979368,56,41054361370000931,150094635296999121⟩,
  ⟨32,4398882152,68719476736,13473527720,60,86470936530437420,1350851717672992089⟩,
  ⟨33,9977830760,17179869184,11600246696,58,261518673916379825,450283905890997363⟩,
  ⟨34,466256239976,1099511627776,1031796537256,64,1718516730709880882,4052555153018976267⟩,
  ⟨35,16654114152,68719476736,25497024424,60,327377910564603299,1350851717672992089⟩,
  ⟨36,3350517620072,4398046511104,2338995419048,66,9261946693076047217,12157665459056928801⟩,
  ⟨37,62845984104,274877906944,38679721896,62,926545241703328964,4052555153018976267⟩,
  ⟨38,11594245971304,17592186044416,11412004779944,68,24037768259143368569,36472996377170786403⟩,
  ⟨39,247110147432,1099511627776,281831913384,64,2732379020035160435,12157665459056928801⟩,
  ⟨40,46042131832168,70368744177664,5917164550056,70,71592630810864645986,109418989131512359209⟩,
  ⟨41,1592307326312,4398046511104,2805058090920,66,13205003448076730639,36472996377170786403⟩,
  ⟨42,21603902135656,281474976710656,115871951206312,72,25194535876021334642,328256967394537077627⟩,
  ⟨43,9249965579624,17592186044416,6169359660968,68,57532468146278694695,109418989131512359209⟩,
  ⟨44,1114919502716264,1125899906842624,731603294599080,74,975166866858500084015,984770902183611232881⟩,
  ⟨45,18979140246888,70368744177664,16725315532712,70,88534122556881574433,328256967394537077627⟩,
  ⟨46,4449173481561448,4503599627370496,4179678201755560,76,2918609742824873187146,2954312706550833698643⟩,
  ⟨47,79344905592168,281474976710656,224107811420072,72,277596805146888718028,984770902183611232881⟩,
  ⟨48,10396045329145192,18014398509481984,2772311908136872,78,5114770076437361439155,8862938119652501095929⟩,
  ⟨49,317062755491176,1125899906842624,594076294297512,74,831958970445614016062,2954312706550833698643⟩,
  ⟨50,310809283108200,72057594037927936,895823516645288,80,114686736907351806215,26588814358957503287787⟩,
  ⟨51,2049824361389416,4503599627370496,869297798625192,76,4033987915075388111135,8862938119652501095929⟩,
  ⟨52,82940619938962792,288230376151711744,118489829057869736,82,22953438591217347869297,79766443076872509863361⟩,
  ⟨53,10979233168465256,18014398509481984,8532618966316968,78,16205081305733031780125,26588814358957503287787⟩,
  ⟨54,385267284914576744,1152921504606846976,851742588749592488,84,79965724020386099848289,239299329230617529590083⟩,
  ⟨55,49126789094153576,72057594037927936,32595430940194728,80,54382460005058009456879,79766443076872509863361⟩,
  ⟨56,3862826850500320616,4611686018427387904,1829412935005222824,86,601323596553497723012699,717897987691852588770249⟩,
  ⟨57,109278871226522984,288230376151711744,153343797902555048,82,90727288819210315445375,239299329230617529590083⟩,
  ⟨58,17722944974802754920,18446744073709551616,1595744723870267304,88,2069188982491110323541380,2153693963075557766310747⟩,
  ⟨59,36077785095708008,1152921504606846976,898214547209172904,84,22464815876099041792268,717897987691852588770249⟩,
  ⟨60,30054187782636150120,73786976294838206464,1284187109023659944,90,2631664531175430332360204,6461081889226673298932241⟩,
  ⟨61,3397240850741828968,4611686018427387904,3428604219093792680,86,1586538433475433911285498,2153693963075557766310747⟩,
  ⟨62,46495844859747343720,295147905179352825856,25464435720840918952,92,3053521192688670338974322,19383245667680019896796723⟩,
  ⟨63,4804334259318398312,18446744073709551616,9876914460558210984,88,1682746665137156180250047,6461081889226673298932241⟩,
  ⟨64,265183324415464152424,1180591620717411303424,451235307442401032104,94,13061536522663610292333272,58149737003040059690390169⟩,
  ⟨65,22364995106342804840,73786976294838206464,53038287389370202024,90,5875104473321941694671460,19383245667680019896796723⟩]

theorem first_all : firstRays.all rayChecked = true := by decide +kernel
theorem first_roster : firstRays.map Ray.run = (List.range 37).map (29+·) := by decide +kernel

/-- One full binary progression of original raw buyers on each of the 37 rows,
    with unrestricted ternary cofactor. -/
theorem first_original {r : Ray} (listed : r∈firstRays) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (n : ℕ)
    (prior : Below Row314CriticalOriginal.old P (82+576*(14923+16384*(r.index+r.stride*n)))) :
    ThreeLowPairRank.Q P (82+576*(14923+16384*(r.index+r.stride*n))) := by
  have ok := List.all_eq_true.mp first_all r listed
  simp only [rayChecked,decide_eq_true_eq] at ok
  obtain ⟨small,unit,phase,low,high⟩ := ok
  refine Row314RunOneSourceOriginalClient.subray small unit phase ?_ inv n prior
  intro h t src
  apply Or.inl
  apply Or.inl
  rw [src]
  refine ⟨r.clock,?_⟩
  have l : issuer (r.first+r.stride*t)=issuer r.first + (990677827584*r.stride)*t := by
    simp [issuer,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  have u : 9*issuer (r.first+r.stride*t)-1 =
      (9*issuer r.first-1)+(9*990677827584*r.stride)*t := by
    rw [l,Nat.mul_add]
    have p : 1≤9*issuer r.first := by dsimp [issuer]; omega
    have a : 9*((990677827584*r.stride)*t)=(9*990677827584*r.stride)*t := by ac_rfl
    rw [a]
    omega
  have lo := Row314AffineWordReplay.sound _ _ _ _ _ low t
  have hi := Row314AffineWordReplay.sound _ _ _ _ _ high t
  change shortcutStep^[r.clock] (issuer (r.first+r.stride*t)) =
    shortcutStep^[r.clock] (9*issuer (r.first+r.stride*t)-1)
  rw [u,l]
  exact lo.trans hi.symm

structure Exception where
  run : ℕ
  sourceIndex : ℕ
  clock : ℕ

abbrev A (e : Exception) := issuer e.sourceIndex
def opposite (e : Exception) : Bool := decide (
  (shortcutStep^[e.clock] (A e)=1 ∧ shortcutStep^[e.clock] (9*A e-1)=2) ∨
  (shortcutStep^[e.clock] (A e)=2 ∧ shortcutStep^[e.clock] (9*A e-1)=1))

def exceptions : List Exception := [
  ⟨29,171368,337⟩,
  ⟨30,499048,283⟩,
  ⟨31,892264,504⟩,
  ⟨32,105832,276⟩,
  ⟨33,1678696,437⟩,
  ⟨34,630120,350⟩,
  ⟨35,44670312,456⟩,
  ⟨36,57253224,385⟩,
  ⟨37,166305128,461⟩,
  ⟨38,48864616,342⟩,
  ⟨39,149527912,342⟩,
  ⟨40,82419048,403⟩,
  ⟨41,1558814056,561⟩,
  ⟨42,1290378600,342⟩,
  ⟨43,753507688,376⟩,
  ⟨44,6122216808,395⟩,
  ⟨45,3974733160,372⟩,
  ⟨46,51219373416,409⟩,
  ⟨47,8269700456,519⟩,
  ⟨48,231607999848,443⟩,
  ⟨49,1640357272936,422⟩,
  ⟨50,197248261480,522⟩,
  ⟨51,884443028840,380⟩,
  ⟨52,1159320935784,431⟩,
  ⟨53,1709076749672,449⟩,
  ⟨54,11604681399656,417⟩,
  ⟨55,26997844188520,537⟩,
  ⟨56,40191983721832,463⟩,
  ⟨57,31395890699624,599⟩,
  ⟨58,365647425543528,593⟩,
  ⟨59,48988076744040,400⟩,
  ⟨60,260094309277032,526⟩,
  ⟨61,1526731704474984,443⟩,
  ⟨62,682306774343016,456⟩,
  ⟨63,3497056541449576,395⟩,
  ⟨64,2371156634606952,499⟩,
  ⟨65,27140954585144680,425⟩]

set_option maxHeartbeats 5000000 in
theorem all_opposite : exceptions.all opposite=true := by decide +kernel
theorem exception_roster : exceptions.map Exception.run = (List.range 37).map (29+·) := by decide +kernel

private theorem apart (n : ℕ) :
    (shortcutStep^[n] 1=1 ∧ shortcutStep^[n] 2=2) ∨
    (shortcutStep^[n] 1=2 ∧ shortcutStep^[n] 2=1) := by
  induction n with
  | zero => exact Or.inl ⟨rfl,rfl⟩
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    rcases ih with ⟨a,b⟩ | ⟨a,b⟩
    · rw [a,b]; exact Or.inr ⟨rfl,rfl⟩
    · rw [a,b]; exact Or.inl ⟨rfl,rfl⟩

theorem unmerged {e : Exception} (listed : e∈exceptions) :
    ¬OriginalPaidRayResidual.Merged (A e) := by
  have cert := List.all_eq_true.mp all_opposite e listed
  simp only [opposite,decide_eq_true_eq] at cert
  rintro ⟨d,eqn⟩
  have endEq : shortcutStep^[e.clock+d] (A e) = shortcutStep^[e.clock+d] (9*A e-1) := by
    simp only [Function.iterate_add_apply,eqn]
  rw [Nat.add_comm] at endEq
  simp only [Function.iterate_add_apply] at endEq
  rcases cert with ⟨l,u⟩ | ⟨l,u⟩ <;> rw [l,u] at endEq <;>
    rcases apart d with ⟨a,b⟩ | ⟨a,b⟩ <;> omega

private abbrev anchor := Row314Exact29Crest1865.donor 0

private theorem anchor_lower : shortcutStep^[429] anchor=1 := by decide +kernel
private theorem anchor_upper : shortcutStep^[429] (9*anchor-1)=1 := by decide +kernel

/-- A concrete registered fee-one donor pays on every phase where the two
    issuer rails reach one, allowing a separate clock on each rail. -/
theorem anchor_witness (z : ℕ) (affordable : anchor<2^65*issuer z)
    (low : ∃ a : ℕ, shortcutStep^[a] (issuer z)=1)
    (high : ∃ b : ℕ, shortcutStep^[b] (9*issuer z-1)=1) :
    Row314RunOneSourceOriginalClient.Witness (issuer z) := by
  obtain ⟨a,lo⟩ := low
  obtain ⟨b,hi⟩ := high
  refine ⟨anchor,by decide +kernel,by decide +kernel,?_,Or.inl ⟨?_,?_⟩⟩
  · rw [Row314Exact29Crest1865.wallet 0]
    exact affordable
  · exact ⟨a,429,lo.trans anchor_lower.symm⟩
  · exact ⟨b,429,hi.trans anchor_upper.symm⟩

theorem exception_original {e : Exception} (listed : e∈exceptions)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Below Row314CriticalOriginal.old P
      (82+576*(14923+16384*(321148848+1162261467*e.sourceIndex)))) :
    ThreeLowPairRank.Q P (82+576*(14923+16384*(321148848+1162261467*e.sourceIndex))) := by
  have cert := List.all_eq_true.mp all_opposite e listed
  simp only [opposite,decide_eq_true_eq] at cert
  have unit {x : ℕ} (h : shortcutStep^[e.clock] x=2) :
      shortcutStep^[e.clock+1] x=1 := by
    rw [Function.iterate_succ_apply',h]; rfl
  have cheap : ∀ d∈exceptions, anchor<2^65*A d := by decide +kernel
  have afford := cheap e listed
  have witness : Row314RunOneSourceOriginalClient.Witness (A e) := by
    apply anchor_witness _ afford
    · rcases cert with ⟨l,_⟩ | ⟨l,_⟩
      · exact ⟨_,l⟩
      · exact ⟨_,unit l⟩
    · rcases cert with ⟨_,u⟩ | ⟨_,u⟩
      · exact ⟨_,unit u⟩
      · exact ⟨_,u⟩
  apply Row314RunOneSourceOriginalClient.consume _ _ inv prior
  intro h v hs hv
  have eqn : v=e.sourceIndex := by omega
  subst v
  exact Row314RunOneSourceOriginalClient.funded_of_witness hs
    (Row314RunOneSourceOriginalClient.selected_stock _) witness

#print axioms first_original
#print axioms unmerged
#print axioms anchor_witness
#print axioms exception_original
end CollatzConjecture.Row314ThirtySevenMergerClients
