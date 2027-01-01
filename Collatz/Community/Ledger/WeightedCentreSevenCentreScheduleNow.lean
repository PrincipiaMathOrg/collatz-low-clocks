import Collatz.Community.Ledger.WeightedCentreSevenCentreAffineNow
import Collatz.Community.Ledger.WeightedCentreFixedTerminalAffineNow
import Collatz.Community.Ledger.WeightedCentreExtraAffineTerminalNow
import Collatz.Community.Ledger.WeightedCentreAffineRawScheduleNow

namespace CollatzConjecture.WeightedCentreSevenCentreTerminalNow
open WeightedCentreSevenCentreAffineNow (TerminalAt)
set_option maxHeartbeats 4000000

/-- The eight original exact affine witnesses retain their checked contract.
Independent arm instances may use different menus. -/
def original (three r seven : Bool) :
    TerminalAt r (WeightedCentreFixedTerminalAffineNow.centre seven) where
  prec := WeightedCentreFixedTerminalAffineNow.precision three r
  mult := WeightedCentreFixedTerminalAffineNow.mult three r seven
  debt := WeightedCentreFixedTerminalAffineNow.priceDebt three r seven
  extra := 5+WeightedCentreFixedTerminalAffineNow.ticks three r seven
  attach := by
    intro x v J a hx ho hJ hbal hit
    obtain ⟨z,hz,hpos,hrow,hunit,hfee,hcontact⟩ :=
      WeightedCentreFixedTerminalAffineNow.attach three r seven x v J a hx ho hJ hbal hit
    have hprice := WeightedCentreFixedTerminalAffineNow.price_balance three r seven z v hz
    exact ⟨z,hpos,hrow,hunit,hfee,hprice,by simpa only [Nat.add_assoc] using hcontact⟩

/-- Minimal precision and centre -5 are supplied by the five additional
pinned literal witnesses. The reduced -7 row244 case replaces the same
word's larger raw precision without changing its slope. -/
def extra (c : WeightedCentreExtraAffineTerminalNow.Case) :
    TerminalAt (WeightedCentreExtraAffineTerminalNow.r c)
      (WeightedCentreExtraAffineTerminalNow.centre c) where
  prec := WeightedCentreExtraAffineTerminalNow.precision c
  mult := WeightedCentreExtraAffineTerminalNow.mult c
  debt := WeightedCentreExtraAffineTerminalNow.priceDebt c
  extra := 5+WeightedCentreExtraAffineTerminalNow.ticks c
  attach := by
    intro x v J a hx ho hJ hbal hit
    obtain ⟨z,hz,hpos,hrow,hunit,hfee,hcontact⟩ :=
      WeightedCentreExtraAffineTerminalNow.attach c x v J a hx ho hJ hbal hit
    have hprice := WeightedCentreExtraAffineTerminalNow.price_balance c z v hz
    exact ⟨z,hpos,hrow,hunit,hfee,hprice,by simpa only [Nat.add_assoc] using hcontact⟩

#print axioms original
#print axioms extra
end CollatzConjecture.WeightedCentreSevenCentreTerminalNow

namespace CollatzConjecture.WeightedCentreSevenCentreScheduleNow
open WeightedCentreRawScheduleNow (Cash)
open WeightedCentreAffineRawScheduleNow (least_strict StrictOrder)
open WeightedCentreSevenCentreAffineNow (Budget)
set_option maxHeartbeats 6000000

/-- Depth reduction allowing a different forward-count credit on each arm.
The leading test is independent of the ultimate raw valuation depth. -/
theorem credit_cash (rho ell R p J d M e o : ℕ) (hR : e≤R+o)
    (cash : rho*2^(d+J)*M*3^o<ell*3^p*3^e) :
    rho*2^(d+J)*(M*3^(R+o-e))<ell*3^R*3^p := by
  have hp : 0<(3:ℕ)^e := by positivity
  have hpow : (3:ℕ)^(R+o-e)*3^e=3^R*3^o := by
    rw [←pow_add,show R+o-e+e=R+o by omega,pow_add]
  have hmul : (rho*2^(d+J)*(M*3^(R+o-e)))*3^e<
      (ell*3^R*3^p)*3^e := calc
    _ = (rho*2^(d+J)*M)*((3:ℕ)^(R+o-e)*3^e) := by ring
    _ = (rho*2^(d+J)*M*3^o)*3^R := by rw [hpow];ring
    _ < (ell*3^p*3^e)*3^R := Nat.mul_lt_mul_of_pos_right cash (by positivity)
    _ = _ := by ring
  by_contra! bad
  exact (not_lt_of_ge (Nat.mul_le_mul_right (3^e) bad)) hmul

theorem credit_order (R ML MU eL eU o p : ℕ)
    (hL : eL≤R+o) (hU : eU≤R+p)
    (order : MU*3^p*3^eL<ML*3^o*3^eU) :
    MU*3^(R+p-eU)<ML*3^(R+o-eL) := by
  have hl : (3:ℕ)^(R+o-eL)*3^eL=3^R*3^o := by
    rw [←pow_add,show R+o-eL+eL=R+o by omega,pow_add]
  have hu : (3:ℕ)^(R+p-eU)*3^eU=3^R*3^p := by
    rw [←pow_add,show R+p-eU+eU=R+p by omega,pow_add]
  have hmul : (MU*3^(R+p-eU))*3^(eL+eU)<(ML*3^(R+o-eL))*3^(eL+eU) := calc
    _ = MU*3^eL*(3^(R+p-eU)*3^eU) := by rw [pow_add];ring
    _ = (MU*3^p*3^eL)*3^R := by rw [hu];ring
    _ < (ML*3^o*3^eU)*3^R := Nat.mul_lt_mul_of_pos_right order (by positivity)
    _ = ML*3^eU*(3^(R+o-eL)*3^eL) := by rw [hl];ring
    _ = _ := by rw [pow_add];ring
  by_contra! bad
  exact (not_lt_of_ge (Nat.mul_le_mul_right (3^(eL+eU)) bad)) hmul

/-- For the extended centre range and terminal debts, the same integer
gap argument provides whole-cylinder cash and strict order. -/
theorem reduced_budget (rho ell off R p J dL dU ML MU DL DU eL eU o c : ℕ)
    (hrho : 0<rho) (hoff : off≤13) (hp : p≤12) (hJ : 20≤J)
    (hdL : 101≤dL) (hdU : 101≤dU)
    (hDL : 0<DL) (hDU : 0<DU) (hD : DL<2^37)
    (hL : eL≤R+o) (hU : eU≤R+c)
    (divL : 2^41∣ML) (divU : 2^41∣MU)
    (cashL : rho*2^(dL+J)*ML*3^o<ell*3^p*3^eL)
    (cashU : rho*2^(dU+J)*MU*3^c<ell*3^p*3^eU)
    (order : MU*3^c*3^eL<ML*3^o*3^eU) :
    Budget rho ell off R p J dL dU
      (ML*3^(R+o-eL)) (MU*3^(R+c-eU)) DL DU := by
  have xL := credit_cash rho ell R p J dL ML eL o hL cashL
  have xU := credit_cash rho ell R p J dU MU eU c hU cashU
  have ord := credit_order R ML MU eL eU o c hL hU order
  have hhead (d D : ℕ) (hd : 101≤d) (hD : 0<D) :
      off*3^p≤rho*2^(d+J)*D := by
    have h3 : (3:ℕ)^p≤3^12 := Nat.pow_le_pow_right (by decide) hp
    have h2 : (2:ℕ)^121≤2^(d+J) := Nat.pow_le_pow_right (by decide) (by omega)
    calc
      _ ≤ 13*3^12 := Nat.mul_le_mul hoff h3
      _ ≤ 2^121 := by decide
      _ ≤ 2^(d+J) := h2
      _ ≤ rho*2^(d+J) := by simpa only [one_mul] using Nat.mul_le_mul_right (2^(d+J)) (by omega : 1≤rho)
      _ ≤ _ := by simpa only [mul_one] using Nat.mul_le_mul_left (rho*2^(d+J)) (by omega : 1≤D)
  have dl : 2^41∣ML*3^(R+o-eL) := dvd_mul_of_dvd_left divL _
  have du : 2^41∣MU*3^(R+c-eU) := dvd_mul_of_dvd_left divU _
  have hb : MU*3^(R+c-eU)+DL<ML*3^(R+o-eL)+DU := by
    obtain ⟨l,hl⟩ := dl
    obtain ⟨u,hu⟩ := du
    rw [hl,hu]
    rw [hl,hu] at ord
    norm_num at ord hD ⊢
    omega
  exact ⟨xL,xU,hhead dL DL hdL hDL,hhead dU DU hdU hDU,ord.le,hb⟩

#print axioms credit_cash
#print axioms credit_order
#print axioms reduced_budget
end CollatzConjecture.WeightedCentreSevenCentreScheduleNow
