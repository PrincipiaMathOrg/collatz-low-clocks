import Collatz.Community.Ledger.Row314MersenneUnitTwo

namespace CollatzConjecture.Row314MersenneOtherUnits
open Row314CriticalTransfer (Inv)
open Row314CriticalOriginal (L)
open Row314PositiveFloor (Pool Ticket cheap)
open ThreeHeightSixGateCertificates (Form value)
open ThreeLowPairRank (Q)
open Row314MersenneUnitTwo (signedForm along validTape)
set_option maxRecDepth 95000
set_option maxHeartbeats 78000000
set_option exponentiation.threshold 8192

private def target (k u : ℕ) : Form := ⟨2^k*u-1, 2^k*9⟩
private def buyer (k u v : ℕ) : Form := ⟨2^(187+k)*u-v, 2^(187+k)*9⟩

private def ticketLo1 : List (ℕ × Form) := [
  (12, signedForm 5 9 213 5 17536760), (12, signedForm 5 9 201 9 346796),
  (12, signedForm 5 9 189 10 254), (12, signedForm 5 9 177 16 44),
  (7, signedForm 5 9 170 17 1)]
private theorem ticketLo1_ok : validTape (signedForm 5 9 225 0 295599054) ticketLo1 = true := by decide +kernel

private def ticketHi1 : List (ℕ × Form) := [
  (12, signedForm 5 9 213 8 473492527), (12, signedForm 5 9 201 14 84271496),
  (12, signedForm 5 9 189 20 14998514), (12, signedForm 5 9 177 27 8008237),
  (12, signedForm 5 9 165 34 4275881), (12, signedForm 5 9 153 40 761014),
  (12, signedForm 5 9 141 46 135442), (12, signedForm 5 9 129 51 8035),
  (12, signedForm 5 9 117 57 1429), (12, signedForm 5 9 105 63 254),
  (12, signedForm 5 9 93 69 44), (7, signedForm 5 9 86 70 1)]
private theorem ticketHi1_ok : validTape (signedForm 5 9 225 2 2660391487) ticketHi1 = true := by decide +kernel

private def targetLo1 : List (ℕ × Form) := [
  (12, signedForm 5 9 175 12 1), (5, signedForm 5 9 170 17 1)]
private theorem targetLo1_ok : validTape (signedForm 5 9 187 0 1) targetLo1 = true := by decide +kernel

private def targetHi1 : List (ℕ × Form) := [
  (12, signedForm 5 9 144 12 1), (12, signedForm 5 9 132 24 1),
  (12, signedForm 5 9 120 36 1), (12, signedForm 5 9 108 48 1),
  (12, signedForm 5 9 96 60 1), (10, signedForm 5 9 86 70 1)]
private theorem targetHi1_ok : validTape (signedForm 5 9 156 0 1) targetHi1 = true := by decide +kernel

private theorem ticket1 (z : ℕ) : Ticket (value (buyer 38 5 295599054) z) := by
  change Ticket (269599466671506397946670150870196306736371444225405724811035806893106 + 485279040008711516304006271566353352125468599605730304659864984485888 * z)
  refine ⟨by omega, by unfold Row314OwnThreeFourFive.Raised; omega, ?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b13824_11442, .b13824_11442Path,
    Row314JointInterior.b13824_11442[12]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
  change (269599466671506397946670150870196306736371444225405724811035806893106 + 485279040008711516304006271566353352125468599605730304659864984485888*z) % 4831838208 = 13663044658 % 4831838208
  omega

theorem phase1 {P : ℕ → Prop} {R A : ℕ} (inv : Inv P) (pool : Pool P R)
    (bits : 2^187 ∣ A) (phase : A % 9 = 1) (room : L*(6144*A) ≤ R) :
    P (A-1) ↔ P (A / 2^31 - 1) := by
  obtain ⟨v, rfl⟩ := bits
  obtain ⟨z, rfl⟩ : ∃ z, v = 5 + 9*z := by
    use v/9
    rw [Nat.mul_mod] at phase
    norm_num at phase
    omega
  have hit : Q P (value (buyer 38 5 295599054) z) := cheap pool (ticket1 z) (by
    change 269599466671506397946670150870196306736371444225405724811035806893106 + 485279040008711516304006271566353352125468599605730304659864984485888*z < 2^30*(6144*(2^187*(5+9*z)))
    norm_num <;> omega) room
  have bLo := along inv z _ ticketLo1 ticketLo1_ok
  have bHi := along inv z _ ticketHi1 ticketHi1_ok
  have tLo := along inv z _ targetLo1 targetLo1_ok
  have tHi := along inv z _ targetHi1 targetHi1_ok
  have upper_id : 9*value (buyer 38 5 295599054) z - 1 = value (signedForm 5 9 225 2 2660391487) z := by
    change 9*(269599466671506397946670150870196306736371444225405724811035806893106 + 485279040008711516304006271566353352125468599605730304659864984485888*z)-1 = 2426395200043557581520031357831766760627342998028651523299322262037953+4367511360078403646736056444097180169129217396451572741938784860372992*z
    omega
  change P (value (buyer 38 5 295599054) z) ↔ P (9*value (buyer 38 5 295599054) z - 1) at hit
  rw [upper_id] at hit
  have join := (tLo.trans bLo.symm).trans (hit.trans (bHi.trans tHi.symm))
  change P (980797146154168869349342097376197877515993038197505392639+1765434863077503964828815775277156179528787468755509706752*z) ↔ P (456719261665907161938651510223838443642478919679+822094670998632891489572718402909198556462055424*z) at join
  rw [show 2^187*(5+9*z)-1 = 980797146154168869349342097376197877515993038197505392639+1765434863077503964828815775277156179528787468755509706752*z by norm_num; omega,
      show 2^187*(5+9*z)/2^31-1 = 456719261665907161938651510223838443642478919679+822094670998632891489572718402909198556462055424*z by norm_num; omega]
  exact join

private def ticketLo4 : List (ℕ × Form) := [
  (12, signedForm 2 9 217 5 120348040), (12, signedForm 2 9 205 10 7139788),
  (12, signedForm 2 9 193 12 15688), (12, signedForm 2 9 181 16 310),
  (12, signedForm 2 9 169 19 2), (1, signedForm 2 9 168 19 1)]
private theorem ticketLo4_ok : validTape (signedForm 2 9 229 0 2028582606) ticketLo4 = true := by decide +kernel

private def ticketHi4 : List (ℕ × Form) := [
  (12, signedForm 2 9 217 6 361044121), (12, signedForm 2 9 205 16 5204905817),
  (12, signedForm 2 9 193 26 75035274292), (12, signedForm 2 9 181 32 13354666736),
  (12, signedForm 2 9 169 37 792281251), (12, signedForm 2 9 157 44 423027118),
  (12, signedForm 2 9 145 50 75289738), (12, signedForm 2 9 133 56 13399955),
  (12, signedForm 2 9 121 63 7154710), (12, signedForm 2 9 109 69 1273381),
  (12, signedForm 2 9 97 75 226634), (12, signedForm 2 9 85 82 121006),
  (12, signedForm 2 9 73 90 193823), (12, signedForm 2 9 61 98 310463),
  (12, signedForm 2 9 49 102 6139), (12, signedForm 2 9 37 108 1090),
  (12, signedForm 2 9 25 116 1742), (12, signedForm 2 9 13 121 103),
  (12, signedForm 2 9 1 125 2), (1, signedForm 2 9 0 125 1)]
private theorem ticketHi4_ok : validTape (signedForm 2 9 229 2 18257243455) ticketHi4 = true := by decide +kernel

private def targetLo4 : List (ℕ × Form) := [
  (12, signedForm 2 9 175 12 1), (7, signedForm 2 9 168 19 1)]
private theorem targetLo4_ok : validTape (signedForm 2 9 187 0 1) targetLo4 = true := by decide +kernel

private def targetHi4 : List (ℕ × Form) := [
  (12, signedForm 2 9 113 12 1), (12, signedForm 2 9 101 24 1),
  (12, signedForm 2 9 89 36 1), (12, signedForm 2 9 77 48 1),
  (12, signedForm 2 9 65 60 1), (12, signedForm 2 9 53 72 1),
  (12, signedForm 2 9 41 84 1), (12, signedForm 2 9 29 96 1),
  (12, signedForm 2 9 17 108 1), (12, signedForm 2 9 5 120 1),
  (5, signedForm 2 9 0 125 1)]
private theorem targetHi4_ok : validTape (signedForm 2 9 125 0 1) targetHi4 = true := by decide +kernel

private theorem ticket4 (z : ℕ) : Ticket (value (buyer 42 2 2028582606) z) := by
  change Ticket (1725436586697640946858688965569256363112777243042596638790629027367218 + 7764464640139384260864100345061653634007497593691684874557839751774208 * z)
  refine ⟨by omega, by unfold Row314OwnThreeFourFive.Raised; omega, ?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b41472_31204, .b41472_31204Path,
    Row314JointInterior.b41472_31204[0]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
  change (1725436586697640946858688965569256363112777243042596638790629027367218 + 7764464640139384260864100345061653634007497593691684874557839751774208*z) % 603979776 = 1662404914 % 603979776
  omega

theorem phase4 {P : ℕ → Prop} {R A : ℕ} (inv : Inv P) (pool : Pool P R)
    (bits : 2^187 ∣ A) (phase : A % 9 = 4) (room : L*(6144*A) ≤ R) :
    P (A-1) ↔ P (A / 2^62 - 1) := by
  obtain ⟨v, rfl⟩ := bits
  obtain ⟨z, rfl⟩ : ∃ z, v = 2 + 9*z := by
    use v/9
    rw [Nat.mul_mod] at phase
    norm_num at phase
    omega
  have hit : Q P (value (buyer 42 2 2028582606) z) := cheap pool (ticket4 z) (by
    change 1725436586697640946858688965569256363112777243042596638790629027367218 + 7764464640139384260864100345061653634007497593691684874557839751774208*z < 2^30*(6144*(2^187*(2+9*z)))
    norm_num <;> omega) room
  have bLo := along inv z _ ticketLo4 ticketLo4_ok
  have bHi := along inv z _ ticketHi4 ticketHi4_ok
  have tLo := along inv z _ targetLo4 targetLo4_ok
  have tHi := along inv z _ targetHi4 targetHi4_ok
  have upper_id : 9*value (buyer 42 2 2028582606) z - 1 = value (signedForm 2 9 229 2 18257243455) z := by
    change 9*(1725436586697640946858688965569256363112777243042596638790629027367218 + 7764464640139384260864100345061653634007497593691684874557839751774208*z)-1 = 15528929280278768521728200690123307268014995187383369749115661246304961+69880181761254458347776903105554882706067478343225163871020557765967872*z
    omega
  change P (value (buyer 42 2 2028582606) z) ↔ P (9*value (buyer 42 2 2028582606) z - 1) at hit
  rw [upper_id] at hit
  have join := (tLo.trans bLo.symm).trans (hit.trans (bHi.trans tHi.symm))
  change P (392318858461667547739736838950479151006397215279002157055+1765434863077503964828815775277156179528787468755509706752*z) ↔ P (85070591730234615865843651857942052863+382817662786055771396296433360739237888*z) at join
  rw [show 2^187*(2+9*z)-1 = 392318858461667547739736838950479151006397215279002157055+1765434863077503964828815775277156179528787468755509706752*z by norm_num; omega,
      show 2^187*(2+9*z)/2^62-1 = 85070591730234615865843651857942052863+382817662786055771396296433360739237888*z by norm_num; omega]
  exact join

private def ticketLo7 : List (ℕ × Form) := [
  (12, signedForm 8 9 216 5 210441110), (12, signedForm 8 9 204 7 462395),
  (12, signedForm 8 9 192 9 1016), (12, signedForm 8 9 180 14 59),
  (9, signedForm 8 9 171 16 1)]
private theorem ticketLo7_ok : validTape (signedForm 8 9 228 0 3547188430) ticketLo7 = true := by decide +kernel

private def ticketHi7 : List (ℕ × Form) := [
  (12, signedForm 8 9 216 7 1893969994), (12, signedForm 8 9 204 14 1011257902),
  (12, signedForm 8 9 192 21 539946539), (12, signedForm 8 9 180 25 10677653),
  (12, signedForm 8 9 168 32 5701177), (12, signedForm 8 9 156 39 3044060),
  (12, signedForm 8 9 144 44 180592), (12, signedForm 8 9 132 50 32137),
  (12, signedForm 8 9 120 55 1906), (12, signedForm 8 9 108 62 1016),
  (12, signedForm 8 9 96 67 59), (9, signedForm 8 9 87 69 1)]
private theorem ticketHi7_ok : validTape (signedForm 8 9 228 2 31924695871) ticketHi7 = true := by decide +kernel

private def targetLo7 : List (ℕ × Form) := [
  (12, signedForm 8 9 175 12 1), (4, signedForm 8 9 171 16 1)]
private theorem targetLo7_ok : validTape (signedForm 8 9 187 0 1) targetLo7 = true := by decide +kernel

private def targetHi7 : List (ℕ × Form) := [
  (12, signedForm 8 9 144 12 1), (12, signedForm 8 9 132 24 1),
  (12, signedForm 8 9 120 36 1), (12, signedForm 8 9 108 48 1),
  (12, signedForm 8 9 96 60 1), (9, signedForm 8 9 87 69 1)]
private theorem targetHi7_ok : validTape (signedForm 8 9 156 0 1) targetHi7 = true := by decide +kernel

private theorem ticket7 (z : ℕ) : Ticket (value (buyer 41 8 3547188430) z) := by
  change Ticket (3450873173395281893717377931138512726225554486085193277581258564711218 + 3882232320069692130432050172530826817003748796845842437278919875887104 * z)
  refine ⟨by omega, by unfold Row314OwnThreeFourFive.Raised; omega, ?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b4608_1202, .b4608_1202Path,
    Row314JointInterior.b4608_1202[21]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
  change (3450873173395281893717377931138512726225554486085193277581258564711218 + 3882232320069692130432050172530826817003748796845842437278919875887104*z) % 19327352832 = 43697451826 % 19327352832
  omega

theorem phase7 {P : ℕ → Prop} {R A : ℕ} (inv : Inv P) (pool : Pool P R)
    (bits : 2^187 ∣ A) (phase : A % 9 = 7) (room : L*(6144*A) ≤ R) :
    P (A-1) ↔ P (A / 2^31 - 1) := by
  obtain ⟨v, rfl⟩ := bits
  obtain ⟨z, rfl⟩ : ∃ z, v = 8 + 9*z := by
    use v/9
    rw [Nat.mul_mod] at phase
    norm_num at phase
    omega
  have hit : Q P (value (buyer 41 8 3547188430) z) := cheap pool (ticket7 z) (by
    change 3450873173395281893717377931138512726225554486085193277581258564711218 + 3882232320069692130432050172530826817003748796845842437278919875887104*z < 2^30*(6144*(2^187*(8+9*z)))
    norm_num <;> omega) room
  have bLo := along inv z _ ticketLo7 ticketLo7_ok
  have bHi := along inv z _ ticketHi7 ticketHi7_ok
  have tLo := along inv z _ targetLo7 targetLo7_ok
  have tHi := along inv z _ targetHi7 targetHi7_ok
  have upper_id : 9*value (buyer 41 8 3547188430) z - 1 = value (signedForm 8 9 228 2 31924695871) z := by
    change 9*(3450873173395281893717377931138512726225554486085193277581258564711218 + 3882232320069692130432050172530826817003748796845842437278919875887104*z)-1 = 31057858560557537043456401380246614536029990374766739498231327082400961+34940090880627229173888451552777441353033739171612581935510278882983936*z
    omega
  change P (value (buyer 41 8 3547188430) z) ↔ P (9*value (buyer 41 8 3547188430) z - 1) at hit
  rw [upper_id] at hit
  have join := (tLo.trans bLo.symm).trans (hit.trans (bHi.trans tHi.symm))
  change P (1569275433846670190958947355801916604025588861116008628223+1765434863077503964828815775277156179528787468755509706752*z) ↔ P (730750818665451459101842416358141509827966271487+822094670998632891489572718402909198556462055424*z) at join
  rw [show 2^187*(8+9*z)-1 = 1569275433846670190958947355801916604025588861116008628223+1765434863077503964828815775277156179528787468755509706752*z by norm_num; omega,
      show 2^187*(8+9*z)/2^31-1 = 730750818665451459101842416358141509827966271487+822094670998632891489572718402909198556462055424*z by norm_num; omega]
  exact join

end CollatzConjecture.Row314MersenneOtherUnits
