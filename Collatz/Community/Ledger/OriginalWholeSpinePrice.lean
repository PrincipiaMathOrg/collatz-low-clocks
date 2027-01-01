import Collatz.Community.Ledger.OriginalEvenIntervalPrice
import Collatz.Community.Ledger.OriginalPhysicalNarrowSteps
namespace CollatzConjecture.OriginalWholeSpinePrice
open TriplingNineStackedThree (Bottom Free tier)
open private free_mod from Collatz.Community.Ledger.TriplingNineStackedThree
open private cap off_price from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private factor_old from Collatz.Community.Ledger.ThreeLowPairRank
set_option exponentiation.threshold 8192
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000


open OriginalEvenIntervalPrice (rate)
open ThreeHeightSixGateCertificates (Form value endpoint upper)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

def q (z : ℕ):=6835162+8388608*z
def gate (k : ℕ):=10+288*k
def D (k : ℕ):=2^22*(2+27*k)-10228
def buyer : Form:=⟨1968526666,2415919104⟩
def donor : Form:=⟨774056185944076,949978046398464⟩
theorem phys (z : ℕ) : value buyer z=gate (q z) ∧ value donor z=D (q z) :=by
  unfold value buyer donor D gate q
  dsimp only
  constructor <;> omega
theorem address {k : ℕ} (div : 2^23 ∣ 2+27*k) : k=q (k/8388608) :=by
  unfold q;omega
theorem row (k : ℕ) : D k%576=460 :=by unfold D;omega
theorem size (k : ℕ) : D k<1000000*gate k :=by unfold D gate;omega
theorem contacts (z : ℕ) :
    shortcutStep^[20] (gate (q z))=shortcutStep^[37] (D (q z)) ∧
    shortcutStep^[28] (9*gate (q z)-1)=shortcutStep^[45] (9*D (q z)-1) :=by
  obtain ⟨g,d⟩:=phys z
  have l:=endpoint_value buyer 20 z (by decide +kernel)
  have r:=endpoint_value donor 37 z (by decide +kernel)
  have u:=endpoint_value (upper buyer) 28 z (by decide +kernel)
  have v:=endpoint_value (upper donor) 45 z (by decide +kernel)
  rw [upper_value _ _ (by decide +kernel)] at u v
  rw [g] at l u
  rw [d] at r v
  rw [show endpoint buyer 20=endpoint donor 37 by decide_cbv] at l
  rw [show endpoint (upper buyer) 28=endpoint (upper donor) 45 by decide_cbv] at u
  exact ⟨l.trans r.symm,u.trans v.symm⟩

theorem fee (s L : ℕ) (fee : ℕ→ℕ) {c : ℕ} (row : c%576=460) :
    TriplingNineStackedThree.weight 5 * Row314TariffBottom.weight s fee L c =
    rate s L * (TriplingNineStackedThree.weight 1*c) :=by
  classical
  have off : ¬Bottom c :=by unfold Bottom;omega
  have nl : ¬ThreeRow224Price.Live c :=fun x=>by rcases x.2 with h|h <;> omega
  have no : ¬ThreeCompanionSevenRank.Cheap7 c :=by
    rintro (⟨h,_⟩|⟨h,_⟩|⟨h,_⟩) <;> omega
  have fr : Free c :=by apply (free_mod c).mp;rw [row];decide +kernel
  have tr : tier c=1 :=by
    unfold tier;simp [row,show c%144≠10 by omega,show c%144≠46 by omega,show c%288≠118 by omega]
  change _*ThreeRow314Price.weight L fee (Row314TariffBottom.ceiling s) c=_
  rw [ThreeRow314Price.at_protected (fun h=>nl h.1)]
  change _*(Row314TariffBottom.ceiling s*(if ThreeRow224Price.Live c then _ else L^4*ThreeRow303Closed.weight c))=_
  rw [ite_eq_right nl]
  change _*(Row314TariffBottom.ceiling s*(L^4*(ThreeLowPairRank.factor ThreeRow303Closed.budget c*ThreeHeightSixRank.W c)))=_
  rw [factor_old _ _ (Or.inl no),off_price c off]
  unfold TriplingNineStackedThree.rank
  rw [ite_eq_left fr,tr]
  unfold OriginalEvenIntervalPrice.rate
  ring
theorem small {k a : ℕ} (power : 2+27*k=2^a) (tiny : a<23) :
    (∃ j,shortcutStep^[j] (gate k)=1) ∧ (∃ j,shortcutStep^[j] (9*gate k-1)=1) :=by
  have options : k=0 ∨ k=19418 :=by interval_cases a <;> omega
  rcases options with rfl|rfl
  · exact ⟨⟨5,by decide_cbv⟩,⟨21,by decide_cbv⟩⟩
  · exact ⟨⟨121,by decide_cbv⟩,⟨94,by decide_cbv⟩⟩
/-- The larger physical helper costs less than a billionth of the original unmoved stock. -/
theorem saving (s L : ℕ) (f : ℕ→ℕ) (pos : 0<rate s L) (z : ℕ) :
    1000000000*Row314TariffBottom.weight s f L (D (q z)) <
    Row314TariffBottom.weight s f L (gate (q z)) :=by
  let w:=TriplingNineStackedThree.weight
  have money:=fee s L f (row (q z))
  have ratio : D (q z)<400000*gate (q z) :=by unfold D q gate;omega
  have step : 1000000000*w 1*D (q z)<w 5*gate (q z) :=by
    have h:=Nat.mul_lt_mul_of_pos_left ratio (show 0<1000000000*w 1 by decide +kernel)
    have c : (1000000000*w 1)*400000≤w 5 :=by decide +kernel
    exact h.trans_le (by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right _ c)
  have left:=Nat.mul_lt_mul_of_pos_left step pos
  rw [show Row314TariffBottom.weight s f L (gate (q z))=rate s L*gate (q z) from OriginalEvenIntervalPrice.price s L f _]
  apply Nat.lt_of_mul_lt_mul_left (a:=w 5)
  calc
    w 5*(1000000000*Row314TariffBottom.weight s f L (D (q z))) =
      1000000000*(w 5*Row314TariffBottom.weight s f L (D (q z))) :=by ac_rfl
    _ = 1000000000*(rate s L*(w 1*D (q z))) :=by rw [money]
    _ = rate s L*(1000000000*w 1*D (q z)) :=by rw [Nat.mul_left_comm 1000000000,←Nat.mul_assoc 1000000000]
    _ < rate s L*(w 5*gate (q z)) :=left
    _ = w 5*(rate s L*gate (q z)) :=by ac_rfl
theorem gap {K p g d : ℕ} (step : p*d<g) (large : p≤K) (pos : 0<p) :
    K*d+1 ≤ K*g/p :=by
  apply (Nat.le_div_iff_mul_le pos).mpr
  have h:=Nat.mul_le_mul_left K (Nat.succ_le_of_lt step)
  calc
    (K*d+1)*p = K*(p*d)+p :=by ring
    _ ≤ K*(p*d)+K :=Nat.add_le_add_left large _
    _ = K*(p*d+1) :=by ring
    _ ≤ K*g :=h
#print axioms saving
#print axioms small
#print axioms contacts
#print axioms address
#print axioms fee
end CollatzConjecture.OriginalWholeSpinePrice
