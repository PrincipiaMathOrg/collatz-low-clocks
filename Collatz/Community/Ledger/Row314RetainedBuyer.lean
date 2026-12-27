import Collatz.Community.Ledger.Row314P2ShieldFree
import Collatz.Community.Ledger.Row314MiddleFootprints
import Collatz.Community.Ledger.Row314MiddleOwnOne

/-!
Buyer side of the retained-emptiness check on the 25 Floor Kept classes
(`Row314MiddleFloorFive.FloorClass`; cells 18, 20, 28, 31, 34, five classes each).
Each class `q = r+m*s` gives a clause-2 caller `B = 36658+82944*t`, listed as the affine
progression `(c,s)` in `buyers`, and its partner `A = 65170+147456*t` in `partners`.

For every point of every buyer progression: not `LowDonors` (FootCallerCheap.Called,
JointInterior.Donors, DirectSupport.Donors, VirtualLocalRays.Donors), not `SixDonor` (no
`Row314CarrySix.Edge` lands on it), and not `FiveDonor` (no Used ticket gate lands on it).
For every point of every partner progression: `Row314FootRank.Foot`, through one of the
CompanionBook books b729_54, b6561_858, b2187_674, b243_203, b19683_12894.
Every catalogue is checked by `decide +kernel` using gcd-residue avoidance
(`Row314P2ShieldFree.avoids_sound`), with the cheap common filter `B ≡ 36658 (mod 82944)` first.
-/

namespace CollatzConjecture.Row314RetainedBuyer
open ThreeHeightSixGateCertificates
open Row314JointOwnOne Row314IndependentOwnOne Row314FootOne
open Row314P2ShieldFree (avoids avoids_sound)
set_option maxRecDepth 400000
set_option maxHeartbeats 0

/-- The 25 buyer progressions `B v (r+m*s)`, in the order of `FloorClass`. -/
def buyers : List (ℕ × ℕ) := [(1802491417838386,246512345193381888),(3619363886180582194,6655833320221310976),(5600805644705448754,19967499960663932928),(15573835670134440754,19967499960663932928),(41826563404233163570,179707499645975396352),(97123925103448504114,252428641478023053312),(5941851505855395084082,6815573319906622439424),(1374592653327086991154,20446719959719867318272),(5717534614726395377458,20446719959719867318272),(76997800232134835779378,184020479637478805864448),(103218134757869785906,126214320739011526656),(1278015848166389879602,3407786659953311219712),(3526330315544704226098,10223359979859933659136),(7869272276944012612402,10223359979859933659136),(28032737995052784718642,92010239818739402932224),(13232515046834368306,15776790092376440832),(304529983282273775410,425973332494163902464),(506186424647437971250,1277919997482491707392),(1274924453178096414514,1277919997482491707392),(7890452167931293003570,11501279977342425366528),(27732309595112917810,63107160369505763328),(823887060786598431538,1703893329976655609856),(4007356829610909944626,5111679989929966829568),(4776094858141568387890,5111679989929966829568),(39505862517509582539570,46005119909369701466112)]
/-- The matching partner progressions `65170+147456*t`. -/
def partners : List (ℕ × ℕ) := [(3204429187268242,438244169232678912),(6434424686543257234,11832592569282330624),(9956987812809686674,35497777707846991872),(27686818969127894674,35497777707846991872),(74358334940858957458,319479999370622926848),(172664755739464007314,448762029294263205888),(10563291565965146816146,12116574790945106558976),(2443720272581487984274,36349724372835319676928),(10164505981735814004370,36349724372835319676928),(136884978190461930274450,327147519355517877092352),(183498906236212952722,224381014647131602944),(2272028174518026452626,6058287395472553279488),(6269031672079474179730,18174862186417659838464),(13989817381233800199826,18174862186417659838464),(49835978657871617277586,163573759677758938546176),(23524471194372210322,28047626830891450368),(541386636946264489618,757285924434069159936),(899886977151000837778,2271857773302207479808),(2266532361205504736914,2271857773302207479808),(14027470520766743117458,20446719959719867318272),(49301883724645187218,112190507323565801472),(1464688108065063878290,3029143697736276639744),(7124189919308284346002,9087431093208829919232),(8490835303362788245138,9087431093208829919232),(70232644475572591181458,81786879838879469273088)]
def supportRays : List (ℕ × ℕ) := [(31129325362,19327352832),(102956847922,57982058496),(64302142258,57982058496),(132185465650,77309411328),(810292663090,463856467968),(14296163122,9663676416),(655673840434,463856467968),(83629495090,57982058496),(501055017778,463856467968),(678889313074,463856467968),(833508135730,463856467968),(524270490418,463856467968),(136054711090,77309411328)]

theorem avoids_mod_sound {c s a s' : ℕ} (h : avoids c s a s' = true) (k : ℕ) :
    (c+s*k) % s' ≠ a % s' := by
  intro e
  have hd : Nat.gcd s' s ∣ s' := Nat.gcd_dvd_left s' s
  have e2 : (c+s*k) % Nat.gcd s' s = a % Nat.gcd s' s := by
    rw [← Nat.mod_mod_of_dvd (c+s*k) hd,e,Nat.mod_mod_of_dvd a hd]
  have hs : s % Nat.gcd s' s = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right s' s)
  have h1 : (c+s*k) % Nat.gcd s' s = c % Nat.gcd s' s := by
    rw [Nat.add_mod,Nat.mul_mod,hs]; simp
  unfold avoids at h
  rw [bne_iff_ne,ne_eq] at h
  exact h (by rw [← e2,h1])

/-- Buyer-side avoidance: either the whole clause-2 line, or each of the 25 progressions. -/
def bAvoid (a s' : ℕ) : Bool := avoids 36658 82944 a s' || buyers.all (fun p => avoids p.1 p.2 a s')

private theorem buyers_shape : buyers.all (fun p => p.1 % 82944 == 36658 && p.2 % 82944 == 0) = true := by
  decide +kernel

theorem buyer_form {c s : ℕ} (mem : (c,s) ∈ buyers) (k : ℕ) : ∃ K, c+s*k = 36658+82944*K := by
  have sh := List.all_eq_true.1 buyers_shape (c,s) mem
  simp only [Bool.and_eq_true,beq_iff_eq] at sh
  obtain ⟨c',rfl⟩ : ∃ c', c = 36658+82944*c' := ⟨c/82944,by omega⟩
  obtain ⟨s',rfl⟩ : ∃ s', s = 82944*s' := ⟨s/82944,by omega⟩
  exact ⟨c'+s'*k,by ring⟩

theorem bAvoid_sound {a s' : ℕ} (h : bAvoid a s' = true) {c s : ℕ} (mem : (c,s) ∈ buyers) (k t : ℕ) :
    c+s*k ≠ a+s'*t := by
  unfold bAvoid at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨K,e⟩ := buyer_form mem k
    rw [e]
    exact avoids_sound h K t
  · exact avoids_sound (List.all_eq_true.1 h (c,s) mem) k t

theorem bAvoid_mod {a s' : ℕ} (h : bAvoid a s' = true) {c s : ℕ} (mem : (c,s) ∈ buyers) (k : ℕ) :
    (c+s*k) % s' ≠ a % s' := by
  unfold bAvoid at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨K,e⟩ := buyer_form mem k
    rw [e]
    exact avoids_mod_sound h K
  · exact avoids_mod_sound (List.all_eq_true.1 h (c,s) mem) k

private theorem paired_ok {f : Form} {gs : List Gate} (h : Row314FootCallerCheap.Paired f gs) :
    gs.all (fun g => bAvoid g.form.constant g.form.slope) = true := by
  cases h <;> decide +kernel

private theorem path_ok {rs : List Row314FootInterior.Receipt} (h : Row314JointInterior.PathData rs) :
    rs.all (fun r => bAvoid r.gate.form.constant r.gate.form.slope) = true := by
  cases h <;> decide +kernel

private theorem virtual_ok {gs : List Gate} {a d : ℕ} (h : Row314VirtualLocalRays.Used gs a d) :
    gs.all (fun g => bAvoid (g.form.constant+g.form.slope*a) (g.form.slope*d)) = true := by
  cases h <;> decide +kernel

private theorem used_ok {rs : List Ticket} (h : Row314TwoFamilyIndependentOne.Used rs) :
    rs.all (fun r => bAvoid r.gate.form.constant r.gate.form.slope) = true := by
  cases h <;> decide +kernel

private theorem book_ok {f : Form} {gs : List Gate} (h : Row314CarrySix.Book f gs) :
    gs.all (fun g => bAvoid g.form.constant g.form.slope) = true := by
  cases h <;> decide +kernel

private theorem support_ok : supportRays.all (fun p => bAvoid p.1 p.2) = true := by
  decide +kernel

private theorem support_mem {x : ℕ} (h : Row314DirectSupport.Donors x) :
    ∃ a s, (a,s) ∈ supportRays ∧ ∃ t, x = a+s*t := by
  cases h <;> exact ⟨_,_,by decide +kernel,_,rfl⟩

theorem not_low {c s : ℕ} (mem : (c,s) ∈ buyers) (k : ℕ) :
    ¬Row314LocalizedFootprints.LowDonors (c+s*k) := by
  rintro (⟨f,gs,pr,g,mg,t,_,e⟩ | ⟨rs,tag,r,mr,e⟩ | ds | ⟨gs,a,d,u,g,mg,t,e⟩)
  · exact bAvoid_sound (List.all_eq_true.1 (paired_ok pr) g mg) mem k t e
  · exact bAvoid_mod (List.all_eq_true.1 (path_ok tag) r mr) mem k e
  · obtain ⟨a,s',ms,t,e⟩ := support_mem ds
    exact bAvoid_sound (List.all_eq_true.1 support_ok (a,s') ms) mem k t e
  · refine bAvoid_sound (List.all_eq_true.1 (virtual_ok u) g mg) mem k t ?_
    rw [e]
    simp only [value]
    ring

theorem not_five {c s : ℕ} (mem : (c,s) ∈ buyers) (k : ℕ) :
    ¬Row314MiddleOwnOne.FiveDonor (c+s*k) := by
  rintro ⟨_,rs,used,r,mr,t,e⟩
  exact bAvoid_sound (List.all_eq_true.1 (used_ok used) r mr) mem k t e

theorem no_edge {c s : ℕ} (mem : (c,s) ∈ buyers) (k b : ℕ) :
    ¬Row314CarrySix.Edge b (c+s*k) := by
  rintro ⟨f,gs,book,g,mg,t,_,e⟩
  exact bAvoid_sound (List.all_eq_true.1 (book_ok book) g mg) mem k t e

theorem not_six {c s : ℕ} (mem : (c,s) ∈ buyers) (k : ℕ) :
    ¬Row314MiddleFootprints.SixDonor (c+s*k) := by
  rintro ⟨b,_,edge⟩
  exact no_edge mem k b edge

/-- The five CompanionBook books that carry the Foot gates of the partners. -/
def footBooks : List (List Gate) :=
  [Row314FootRank.b729_54,Row314FootRank.b6561_858,Row314FootRank.b2187_674,
    Row314FootRank.b243_203,Row314FootRank.b19683_12894]

private theorem footBooks_companion {gs : List Gate} (h : gs ∈ footBooks) : Row314FootRank.CompanionBook gs := by
  simp only [footBooks,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact .of729_54
  · exact .of6561_858
  · exact .of2187_674
  · exact .of243_203
  · exact .of19683_12894

def footGate (a0 a1 : ℕ) (g : Gate) : Bool :=
  a1 % g.form.slope == 0 && a0 % g.form.slope == g.form.constant % g.form.slope

private theorem partners_foot :
    partners.all (fun p => footBooks.any (fun gs => gs.any (footGate p.1 p.2))) = true := by
  decide +kernel

/-- Every point of every partner progression is `Foot`. -/
theorem foot {a0 a1 : ℕ} (mem : (a0,a1) ∈ partners) (s : ℕ) : Row314FootRank.Foot (a0+a1*s) := by
  obtain ⟨gs,mgs,hgs⟩ := List.any_eq_true.1 (List.all_eq_true.1 partners_foot (a0,a1) mem)
  obtain ⟨g,mg,hg⟩ := List.any_eq_true.1 hgs
  simp only [footGate,Bool.and_eq_true,beq_iff_eq] at hg
  refine ⟨gs,footBooks_companion mgs,g,mg,?_⟩
  rw [Nat.add_mod,Nat.mul_mod,hg.1,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod,hg.2]

#print axioms not_low
#print axioms not_five
#print axioms not_six
#print axioms foot
end CollatzConjecture.Row314RetainedBuyer
