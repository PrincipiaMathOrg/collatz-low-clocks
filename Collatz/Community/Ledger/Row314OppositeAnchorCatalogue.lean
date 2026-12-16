import Collatz.Community.Ledger.Row314ShieldFloor
import Collatz.Community.Ledger.Row314OppositeAnchorPayments
import Collatz.Community.Ledger.RebookedCrossedCuts

/-! # Catalogue passes for the opposite-anchor caller and receiver (used by Row314OppositeAnchorKeptPrime)

Part lean-aa087094ba2b, claim of note n-3c039b3943. For every `w`, the caller
`B w = parent (compFiveSource w) = 23840394310450 + 9*2^160*w` is never `Row314ShieldFloor.Kept'`,
and the receiver `R w = parent (compFiveReceiver w) = 23840394310450 + 2^134*3^15*w` is always
`Row314ShieldFloor.Promoted' Allowed`.

Catalogue facts, each by one `decide +kernel` pass over the hosted catalogues:
* no `JointCheap.Known` gate, `JointInterior.PathData` receipt or `Used` ticket meets either ray,
  so `LowDonors` and `FiveDonor` fail on both;
* the only `CarrySix.Book` gate meeting the caller ray is `b243_39[9]`, none meets the receiver ray;
  its forced source ray `111920006569692354006320591437664576944895951794 + 780347675986983564968617853796511465817266716672*k` is `Selected` (`ray243_39`) and not `CheapSix`,
  so `SixDonor` fails;
* when `B w = caller t` the buyer is `${aY} + 147456*2^150*u`, met by five book gates and no
  `Registered` receipt or `DirectImages` ray; the receiver's buyer ray `aY + 147456*2^124*3^11*w`
  is met by one gate (`b729_54[16]`). All six forced sources avoid `CheapSix`, hence `¬Shield` on both
  buyer rays, so `Floor'` fails on caller and receiver. -/

namespace CollatzConjecture.Row314OppositeAnchorCatalogue
open ThreeHeightSixGateCertificates
open RebookedCrossedCuts (separated excludes)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314SixWithoutFive (Selected)
open Row314MiddleFootprints (SixDonor Allowed)
open Row314LocalizedFootprints (LowDonors lowDonors_subset)
open Row314TariffBottom (parent)
open Row314Floor127PromotionAudit (caller buyer caller_chart buyer_chart)

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev aB : ℕ := 23840394310450
abbrev hB : ℕ := 13153514735978126263833163494446547176903392886784
abbrev hR : ℕ := 312491522348059031357367049484796858351262629888
abbrev aY : ℕ := 42382923218578
abbrev hYB : ℕ := 210456235775650020221330615911144754830454286188544
abbrev hYR : ℕ := 555540484174327166857541421306305525957800230912


theorem caller_eq (w : ℕ) : parent (Row314OppositeAnchorPayments.compFiveSource w) = aB+hB*w := by
  show 82+288*(82779146911+2^155*w) = _
  simp only [aB,hB]; ring
theorem receiver_eq (w : ℕ) : parent (Row314OppositeAnchorPayments.compFiveReceiver w) = aB+hR*w := by
  show 82+288*(82779146911+2^129*3^13*w) = _
  simp only [aB,hR]; ring

def apart (a h : ℕ) (g : Form) := separated a h g.constant g.slope
instance (a h : ℕ) (g : Form) : Decidable (apart a h g) :=
  inferInstanceAs (Decidable (separated a h g.constant g.slope))

theorem miss {a h : ℕ} {g : Form} (ok : apart a h g) (q t : ℕ) :
    a+h*q ≠ value g t := by
  intro eq
  apply excludes ok q
  rw [eq]
  simp [value]

theorem rawMiss {a h q c s t : ℕ} (eq : c+s*t = a+h*q)
    (ok : separated a h c s) : False :=
  miss (g := ⟨c,s⟩) ok q t eq.symm

/-- Solve the forced gate parameter by cancelling the common slope factor. -/
theorem solve {a h c m t q : ℕ} (hit : c+m*t=a+h*q)
    (u s : ℕ) (pos : 0 < h) (step : h / h.gcd m = s)
    (small : u < s) (base : (c+m*u)%h=a%h) : ∃ k, t=u+s*k := by
  have e : c+m*t ≡ c+m*u [MOD h] := by
    rw [hit]
    show (a+h*q)%h=(c+m*u)%h
    rw [base, Nat.add_mul_mod_self_left]
  have r := (Nat.ModEq.add_left_cancel' c e).cancel_left_div_gcd pos
  rw [step] at r
  have ht : t%s = u := Eq.trans (show t%s=u%s from r) (Nat.mod_eq_of_lt small)
  exact ⟨t/s,by rw [← ht, Nat.mod_add_div]⟩

/-! ## Rays -/

/-- Caller and receiver rays. -/
def Target (b : ℕ) := (∃ q, b=aB+hB*q) ∨ ∃ q, b=aB+hR*q
/-- The two buyer rays. -/
def Buyer (b : ℕ) := (∃ q, b=aY+hYB*q) ∨ ∃ q, b=aY+hYR*q

def TargetsClear (g : Form) := decide (apart aB hB g ∧ apart aB hR g)
def BuyersClear (g : Form) := decide (apart aY hYB g ∧ apart aY hYR g)

/-- The forced companion-six sources. -/
def Source (b : ℕ) :=
  (∃ k, b=111920006569692354006320591437664576944895951794+780347675986983564968617853796511465817266716672*k) ∨
  (∃ k, b=10900957618+9588912242528054046334376187451532891962573414465536*k) ∨
  (∃ k, b=1031762642157302303951503237699505188108545343028383666+1841071150565386376896200227990694315256814095577382912*k) ∨
  (∃ k, b=279045786680122376636363171929344708422422350870641074+409126922347863639310266717331265403390403132350529536*k) ∨
  (∃ k, b=4304328303454222298896447057856247185318232585518213554+5523213451696159130688600683972082945770442286732148736*k) ∨
  (∃ k, b=1438941344731340325272414256770142746989059349286580658+8284820177544238696032901025958124418655663430098223104*k) ∨
  (∃ k, b=10900957618+142885926999569744562124851159029199063220224*k)

def SourcesClear (g : Form) := decide (
  apart 111920006569692354006320591437664576944895951794 780347675986983564968617853796511465817266716672 g ∧
  apart 10900957618 9588912242528054046334376187451532891962573414465536 g ∧
  apart 1031762642157302303951503237699505188108545343028383666 1841071150565386376896200227990694315256814095577382912 g ∧
  apart 279045786680122376636363171929344708422422350870641074 409126922347863639310266717331265403390403132350529536 g ∧
  apart 4304328303454222298896447057856247185318232585518213554 5523213451696159130688600683972082945770442286732148736 g ∧
  apart 1438941344731340325272414256770142746989059349286580658 8284820177544238696032901025958124418655663430098223104 g ∧
  apart 10900957618 142885926999569744562124851159029199063220224 g)

def gateOK (f g : Form) := decide (
  (apart aB hB g ∨
    (f.constant=1300402 ∧ f.slope=1119744 ∧ g.constant=143814030130 ∧ g.slope=123834728448)) ∧
  apart aB hR g ∧
  (apart aY hYB g ∨
    (f.constant=3609010 ∧ f.slope=3359232 ∧ g.constant=14031830674 ∧ g.slope=13060694016) ∨
    (f.constant=13184434 ∧ f.slope=10077696 ∧ g.constant=21625767442 ∧ g.slope=16529940864) ∨
    (f.constant=2056114 ∧ f.slope=1119744 ∧ g.constant=15176431954 ∧ g.slope=8264970432) ∨
    (f.constant=34187698 ∧ f.slope=30233088 ∧ g.constant=6230707858 ∧ g.slope=5509980288) ∨
    (f.constant=150115762 ∧ f.slope=90699264 ∧ g.constant=492454744210 ∧ g.slope=297538935552)) ∧
  (apart aY hYR g ∨
    (f.constant=3609010 ∧ f.slope=3359232 ∧ g.constant=14031830674 ∧ g.slope=13060694016)))

/-! ## Catalogue passes -/

theorem bookTest {f gs} (reg : Row314CarrySix.Book f gs) :
    gs.all (fun g => SourcesClear g.form && gateOK f g.form) = true := by
  cases reg <;> decide +kernel

theorem ticketsTest {rs} (reg : Row314TwoFamilyIndependentOne.Used rs) :
    rs.all (fun r => SourcesClear r.gate.form && TargetsClear r.gate.form) = true := by
  cases reg <;> decide +kernel

theorem cheapTest {gs} (known : Row314JointCheap.Known gs) :
    gs.all (fun g => TargetsClear g.form) = true := by
  cases known <;> decide +kernel

theorem pathTest {rs} (path : Row314JointInterior.PathData rs) :
    rs.all (fun r => TargetsClear r.gate.form) = true := by
  cases path <;> decide +kernel

theorem interiorTest {f rs} (reg : Row314ConditionalInterior.Registered f rs) :
    rs.all (fun r => BuyersClear r.gate.form) = true := by
  cases reg <;> decide +kernel

end CollatzConjecture.Row314OppositeAnchorCatalogue
