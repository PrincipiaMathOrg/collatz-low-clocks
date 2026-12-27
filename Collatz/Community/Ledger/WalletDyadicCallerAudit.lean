import Collatz.Community.Ledger.HeavyLockShieldLinear
namespace CollatzConjecture.WalletDyadicCallerAudit
open ThreeHeightSixGateCertificates (Form Gate value)
open HeavyLockOwnerCover (apart apart_sound)
open Row314TwoFamilyIndependentOne (SixDonor Used)
open Row314TwoFamilyIndependentFootprints (CheapSix)
set_option maxHeartbeats 100000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 2048
def owners : List (ℕ×ℕ) := [(337387858354, 1174136684544), (73853944746418, 84537841287168), (13830037462450, 18786186952704), (103893531753394, 253613523861504)]
def blocked (c : ℕ) : Prop := ∃ l ∈ owners,c%l.2=l.1%l.2
def clear (a d : ℕ) := owners.all fun l=>apart a d l.1 l.2
theorem apart_from {c a d t : ℕ} (bad : blocked c) (safe : clear a d=true) (eq : c=a+d*t) : False :=by
  obtain ⟨l,mem,loc⟩:=bad
  have bar:=List.all_eq_true.mp safe l mem
  have port : c%d=a%d:=by rw [eq,Nat.add_mul_mod_self_left]
  change apart a d l.1 l.2=true at bar
  rw [apart_sound port loc] at bar
  contradiction
def tickets (book : List Row314FootOne.Ticket) := book.all fun x=>clear x.gate.form.constant x.gate.form.slope
def gates (book : List Gate) := book.all fun x=>clear x.form.constant x.form.slope
theorem donor_certificate {book} (tag : Used book) : tickets book=true :=by
  cases tag <;> decide +kernel
theorem incoming_certificate {f book} (tag : Row314CarrySix.Book f book) : gates book=true :=by
  cases tag <;> decide +kernel
theorem no_cheap {c : ℕ} (bad : blocked c) : ¬CheapSix c :=by
  rintro (⟨_,rs,reg,r,mem,t,eq⟩|⟨_,h,src,book,reg,g,mem,t,_,eq⟩|img)
  · exact apart_from bad (List.all_eq_true.mp (donor_certificate reg) r mem) eq
  · exact apart_from bad (List.all_eq_true.mp (incoming_certificate reg) g mem) eq
  · cases img with
    | ray0 t _=>exact apart_from bad (a:=123919282) (d:=63700992) (by decide +kernel) rfl
    | ray1 t _=>exact apart_from bad (a:=146867122) (d:=75497472) (by decide +kernel) rfl
    | ray2 t _=>exact apart_from bad (a:=363106738) (d:=339738624) (by decide +kernel) rfl
    | ray3 t _=>exact apart_from bad (a:=610846642) (d:=362797056) (by decide +kernel) rfl
    | ray4 t _=>exact apart_from bad (a:=1601921458) (d:=1207959552) (by decide +kernel) rfl
    | ray5 t _=>exact apart_from bad (a:=2316852658) (d:=1811939328) (by decide +kernel) rfl
    | ray6 t _=>exact apart_from bad (a:=3604323250) (d:=2717908992) (by decide +kernel) rfl
    | ray7 t _=>exact apart_from bad (a:=3672876466) (d:=2717908992) (by decide +kernel) rfl
    | ray8 t _=>exact apart_from bad (a:=4593941938) (d:=3623878656) (by decide +kernel) rfl
    | ray9 t _=>exact apart_from bad (a:=6107508658) (d:=3057647616) (by decide +kernel) rfl
    | ray10 t _=>exact apart_from bad (a:=6436764082) (d:=4831838208) (by decide +kernel) rfl
    | ray11 t _=>exact apart_from bad (a:=7422300082) (d:=5804752896) (by decide +kernel) rfl
    | ray12 t _=>exact apart_from bad (a:=10042519474) (d:=6879707136) (by decide +kernel) rfl
    | ray13 t _=>exact apart_from bad (a:=14119604146) (d:=9663676416) (by decide +kernel) rfl
#print axioms no_cheap
end CollatzConjecture.WalletDyadicCallerAudit
