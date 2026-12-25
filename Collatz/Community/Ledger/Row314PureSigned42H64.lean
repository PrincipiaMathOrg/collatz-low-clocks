import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314VolunteerAffineByteReplay
import Collatz.Community.Ledger.Row314Shared54Floor003
import Collatz.Community.Ledger.Row314OriginalRetainedWallet

namespace CollatzConjecture.Row314PureSigned42H64
open Row314CommonRank (Below)
open Row314CriticalOriginal (old)
open Row314CostedPointed (K)
open ThreeLowPairRank (Q)
open Row314SmallerTransfers (Meets)
open private stock Extra Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2048

def common (k : ℕ) : ℕ := 7253406765017244338737185 + 77371252455336267181195264 * k
def buyer (k : ℕ) : ℕ := 82 + 576 * (77 + 128 * common k)
def Unmarked (b : ℕ) : Prop := ¬ Discounted b

open Row314OriginalRetainedWallet (cheaper)

theorem buyer_form (k : ℕ) : buyer k = 534779173971191390606415220114 + 5704427701027032306735164424192 * k := by
  unfold buyer common
  omega

def donor7 (k : ℕ) : ℕ := 1203253141435180628864423203378 + 12834962327310822690154119954432 * k

theorem stock7 (k : ℕ) : stock (donor7 k) = donor7 k := by
  have eqn : donor7 k = 372019762 + 1207959552 * (996103834307177719858 + 10625324586456701730816 * k) := by
    unfold donor7
    omega
  rw [eqn]
  exact Row314Shared54Coupons.wallet7 _

theorem price7 (k : ℕ) (unmarked : Unmarked (buyer k)) : old (donor7 k) < old (buyer k) := by
  apply cheaper (fee := 1) (by unfold buyer; omega) unmarked
  · simpa only [one_mul] using (stock7 k).le
  · rw [buyer_form]
    unfold donor7
    omega

def donor10 (k : ℕ) : ℕ := 624470754626419754476892764341298 + 6661157435730850509060737951858688 * k

theorem stock10 (k : ℕ) : stock (donor10 k) = donor10 k := by
  have eqn : donor10 k = 3999368242 + 4831838208 * (129240824660166219389457 + 1378596953991976568487936 * k) := by
    unfold donor10
    omega
  rw [eqn]
  exact Row314Shared54Coupons.wallet10 _

theorem price10 (k : ℕ) (unmarked : Unmarked (buyer k)) : old (donor10 k) < old (buyer k) := by
  apply cheaper (fee := 1) (by unfold buyer; omega) unmarked
  · simpa only [one_mul] using (stock10 k).le
  · rw [buyer_form]
    unfold donor10
    omega

def donor74 (k : ℕ) : ℕ := 54823221256640417402635303400242 + 584792971038099358820147090423808 * k

theorem stock74 (k : ℕ) : stock (donor74 k) = donor74 k := by
  have eqn : donor74 k = 5042746162 + 19327352832 * (2836561309413799053815 + 30257271966902092038144 * k) := by
    unfold donor74
    omega
  rw [eqn]
  exact Row314Shared54Coupons.wallet74 _

theorem price74 (k : ℕ) (unmarked : Unmarked (buyer k)) : old (donor74 k) < old (buyer k) := by
  apply cheaper (fee := 1) (by unfold buyer; omega) unmarked
  · simpa only [one_mul] using (stock74 k).le
  · rw [buyer_form]
    unfold donor74
    omega

def donor36 (k : ℕ) : ℕ := 99802628563199622080531634697766194 + 1064583115276468877212143325500407808 * k

theorem stock36 (k : ℕ) : stock (donor36 k) = donor36 k := by
  have eqn : donor36 k = 363824434 + 603979776 * (165241672865549097591856510 + 1762613844998129336721604608 * k) := by
    unfold donor36
    omega
  rw [eqn]
  exact Row314Shared54Coupons.wallet36 _

theorem price36 (k : ℕ) (unmarked : Unmarked (buyer k)) : old (donor36 k) < old (buyer k) := by
  apply cheaper (fee := 1) (by unfold buyer; omega) unmarked
  · simpa only [one_mul] using (stock36 k).le
  · rw [buyer_form]
    unfold donor36
    omega

def donor22 (k : ℕ) : ℕ := 43114735539302236738789666439551684402 + 459899905799434554955645916616176173056 * k

theorem stock22 (k : ℕ) : stock (donor22 k) = donor22 k := by
  have eqn : donor22 k = 1414434610 + 14495514624 * (2974350111579883756653417208 + 31727049209966328060988882944 * k) := by
    unfold donor22
    omega
  rw [eqn]
  exact Row314Shared54Coupons.wallet22 _

theorem price22 (k : ℕ) (unmarked : Unmarked (buyer k)) : old (donor22 k) < old (buyer k) := by
  apply cheaper (fee := 1) (by unfold buyer; omega) unmarked
  · simpa only [one_mul] using (stock22 k).le
  · rw [buyer_form]
    unfold donor22
    omega

theorem link0 (k : ℕ) : Meets (buyer k) (donor7 k) := by
  refine ⟨47, 45, ?_⟩
  have x : (buyer k) = 534779173971191390606415220114 + 5704427701027032306735164424192 * k := by
    exact buyer_form k
  have y : (donor7 k) = 1203253141435180628864423203378 + 12834962327310822690154119954432 * k := by
    rfl
  have left := Row314VolunteerAffineByteReplay.replay_sound 47 534779173971191390606415220114 5704427701027032306735164424192 54523472903507623804928 581595589965365114830848 (by decide +kernel) k
  have right := Row314VolunteerAffineByteReplay.replay_sound 45 1203253141435180628864423203378 12834962327310822690154119954432 54523472903507623804928 581595589965365114830848 (by decide +kernel) k
  exact (congrArg (shortcutStep^[47]) x).trans (left.trans (right.symm.trans (congrArg (shortcutStep^[45]) y).symm))

theorem link1 (k : ℕ) : Meets (9 * donor7 k - 1) (donor10 k) := by
  refine ⟨90, 80, ?_⟩
  have x : (9 * donor7 k - 1) = 10829278272916625659779808830401 + 115514660945797404211387079589888 * k := by
    unfold donor7
    omega
  have y : (donor10 k) = 624470754626419754476892764341298 + 6661157435730850509060737951858688 * k := by
    rfl
  have left := Row314VolunteerAffineByteReplay.replay_sound 90 10829278272916625659779808830401 115514660945797404211387079589888 2871533298972392816609639 30630314141519043787530624 (by decide +kernel) k
  have right := Row314VolunteerAffineByteReplay.replay_sound 80 624470754626419754476892764341298 6661157435730850509060737951858688 2871533298972392816609639 30630314141519043787530624 (by decide +kernel) k
  exact (congrArg (shortcutStep^[90]) x).trans (left.trans (right.symm.trans (congrArg (shortcutStep^[80]) y).symm))

theorem link2 (k : ℕ) : Meets (9 * donor10 k - 1) (9 * donor74 k - 1) := by
  refine ⟨87, 93, ?_⟩
  have x : (9 * donor10 k - 1) = 5620236791637777790292034879071681 + 59950416921577654581546641566728192 * k := by
    unfold donor10
    omega
  have y : (9 * donor74 k - 1) = 493408991309763756623717730602177 + 5263136739342894229381323813814272 * k := by
    unfold donor74
    omega
  have left := Row314VolunteerAffineByteReplay.replay_sound 87 5620236791637777790292034879071681 59950416921577654581546641566728192 16354279491803705963347085 174449211009120179071170507 (by decide +kernel) k
  have right := Row314VolunteerAffineByteReplay.replay_sound 93 493408991309763756623717730602177 5263136739342894229381323813814272 16354279491803705963347085 174449211009120179071170507 (by decide +kernel) k
  exact (congrArg (shortcutStep^[87]) x).trans (left.trans (right.symm.trans (congrArg (shortcutStep^[93]) y).symm))

theorem link3 (k : ℕ) : Meets (donor74 k) (9 * donor36 k - 1) := by
  refine ⟨88, 102, ?_⟩
  have x : (donor74 k) = 54823221256640417402635303400242 + 584792971038099358820147090423808 * k := by
    rfl
  have y : (9 * donor36 k - 1) = 898223657068796598724784712279895745 + 9581248037488219894909289929503670272 * k := by
    unfold donor36
    omega
  have left := Row314VolunteerAffineByteReplay.replay_sound 88 54823221256640417402635303400242 584792971038099358820147090423808 174445647912572863609037087 1860791584097281910092485408 (by decide +kernel) k
  have right := Row314VolunteerAffineByteReplay.replay_sound 102 898223657068796598724784712279895745 9581248037488219894909289929503670272 174445647912572863609037087 1860791584097281910092485408 (by decide +kernel) k
  exact (congrArg (shortcutStep^[88]) x).trans (left.trans (right.symm.trans (congrArg (shortcutStep^[102]) y).symm))

theorem link4 (k : ℕ) : Meets (donor36 k) (9 * donor22 k - 1) := by
  refine ⟨88, 92, ?_⟩
  have x : (donor36 k) = 99802628563199622080531634697766194 + 1064583115276468877212143325500407808 * k := by
    rfl
  have y : (9 * donor22 k - 1) = 388032619853720130649106997955965159617 + 4139099152194910994600813249545585557504 * k := by
    unfold donor22
    omega
  have left := Row314VolunteerAffineByteReplay.replay_sound 88 99802628563199622080531634697766194 1064583115276468877212143325500407808 35285401177772762930499551231 376385300170986010061176307712 (by decide +kernel) k
  have right := Row314VolunteerAffineByteReplay.replay_sound 92 388032619853720130649106997955965159617 4139099152194910994600813249545585557504 35285401177772762930499551231 376385300170986010061176307712 (by decide +kernel) k
  exact (congrArg (shortcutStep^[88]) x).trans (left.trans (right.symm.trans (congrArg (shortcutStep^[92]) y).symm))

theorem link5 (k : ℕ) : Meets (donor22 k) (9 * buyer k - 1) := by
  refine ⟨65, 53, ?_⟩
  have x : (donor22 k) = 43114735539302236738789666439551684402 + 459899905799434554955645916616176173056 * k := by
    rfl
  have y : (9 * buyer k - 1) = 4813012565740722515457736981025 + 51339849309243290760616479817728 * k := by
    rw [buyer_form]
    omega
  have left := Row314VolunteerAffineByteReplay.replay_sound 65 43114735539302236738789666439551684402 459899905799434554955645916616176173056 36672761344193009426620219391 391184110876085496269632438272 (by decide +kernel) k
  have right := Row314VolunteerAffineByteReplay.replay_sound 53 4813012565740722515457736981025 51339849309243290760616479817728 36672761344193009426620219391 391184110876085496269632438272 (by decide +kernel) k
  exact (congrArg (shortcutStep^[65]) x).trans (left.trans (right.symm.trans (congrArg (shortcutStep^[53]) y).symm))

theorem original (k : ℕ) (unmarked : Unmarked (buyer k)) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (below : Below old P (buyer k)) : Q P (buyer k) := by
  have paid7 : Q P (donor7 k) :=
    below (donor7 k) (by unfold donor7; omega) (by unfold donor7; omega) (price7 k unmarked)
  have paid10 : Q P (donor10 k) :=
    below (donor10 k) (by unfold donor10; omega) (by unfold donor10; omega) (price10 k unmarked)
  have paid74 : Q P (donor74 k) :=
    below (donor74 k) (by unfold donor74; omega) (by unfold donor74; omega) (price74 k unmarked)
  have paid36 : Q P (donor36 k) :=
    below (donor36 k) (by unfold donor36; omega) (by unfold donor36; omega) (price36 k unmarked)
  have paid22 : Q P (donor22 k) :=
    below (donor22 k) (by unfold donor22; omega) (by unfold donor22; omega) (price22 k unmarked)
  calc
    P (buyer k) ↔ P (donor7 k) := meet_labels inv (link0 k)
    _ ↔ P (9 * donor7 k - 1) := paid7
    _ ↔ P (donor10 k) := meet_labels inv (link1 k)
    _ ↔ P (9 * donor10 k - 1) := paid10
    _ ↔ P (9 * donor74 k - 1) := meet_labels inv (link2 k)
    _ ↔ P (donor74 k) := paid74.symm
    _ ↔ P (9 * donor36 k - 1) := meet_labels inv (link3 k)
    _ ↔ P (donor36 k) := paid36.symm
    _ ↔ P (9 * donor22 k - 1) := meet_labels inv (link4 k)
    _ ↔ P (donor22 k) := paid22.symm
    _ ↔ P (9 * buyer k - 1) := meet_labels inv (link5 k)

end CollatzConjecture.Row314PureSigned42H64

#print axioms CollatzConjecture.Row314PureSigned42H64.stock74
#print axioms CollatzConjecture.Row314PureSigned42H64.buyer_form
#print axioms CollatzConjecture.Row314PureSigned42H64.price7
#print axioms CollatzConjecture.Row314PureSigned42H64.price10
#print axioms CollatzConjecture.Row314PureSigned42H64.price74
#print axioms CollatzConjecture.Row314PureSigned42H64.price36
#print axioms CollatzConjecture.Row314PureSigned42H64.price22
#print axioms CollatzConjecture.Row314PureSigned42H64.link0
#print axioms CollatzConjecture.Row314PureSigned42H64.link1
#print axioms CollatzConjecture.Row314PureSigned42H64.link2
#print axioms CollatzConjecture.Row314PureSigned42H64.link3
#print axioms CollatzConjecture.Row314PureSigned42H64.link4
#print axioms CollatzConjecture.Row314PureSigned42H64.link5
#print axioms CollatzConjecture.Row314PureSigned42H64.original
