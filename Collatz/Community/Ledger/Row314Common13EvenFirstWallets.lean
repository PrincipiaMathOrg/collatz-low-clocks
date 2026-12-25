import Collatz.Community.Ledger.Row314Common13WalletBank000
import Collatz.Community.Ledger.Row314Common13EvenData000
import Collatz.Community.Ledger.Row314Common13PricedTable
import Collatz.Community.Ledger.Row314DirectAffineCoupons

namespace CollatzConjecture.Row314Common13EvenFirstWallets
open Row314Common13TicketData (Entry)
open Row314Common13WalletBank (rays000 readRay readRay_original)
open Row314Common13WalletAffine (accepts bound)
open Row314Common13Original (SignedRow issuer)
open Row314Common13Phases (rawBuyer modulus)
open Row314RunOneSourceOriginalClient (Witness)

abbrev A : ℕ := 39920627478251314
abbrev B : ℕ := 129850124217090048
abbrev row : SignedRow := ⟨29,770325067,2147483648,357321237,0,2⟩
def source (e : Entry) : Row314DirectAffineCoupons.Form := (A+B*e.first,B*e.stride)
def donor (e : Entry) : Row314DirectAffineCoupons.Form := (e.donorBase,e.donorStep)

def bought (e : Entry) : Bool :=
  match readRay rays000 e.wallet with
  | none => false
  | some r => accepts r e.donorBase e.donorStep e.fee &&
     Row314DirectAffineCoupons.valid (source e) (donor e) e.sourceClock e.donorClock e.fee e.crossed

theorem witness (e : Entry) (checked : bought e=true) (k : ℕ) :
    Witness (issuer (2*(e.first+e.stride*k))) := by
  cases reg : readRay rays000 e.wallet with
  | none => simp [bought,reg] at checked
  | some r =>
    have checks := Bool.and_eq_true_iff.mp (show (accepts r e.donorBase e.donorStep e.fee &&
      Row314DirectAffineCoupons.valid (source e) (donor e) e.sourceClock e.donorClock e.fee e.crossed)=true
      from by simpa only [bought,reg] using checked)
    have budget := bound (readRay_original rays000 e.wallet r reg) checks.1
    have h := Row314DirectAffineCoupons.grant (s:=source e) (d:=donor e) (hs:=e.sourceClock) (hd:=e.donorClock) (fee:=e.fee) (cross:=e.crossed) budget checks.2 k
    have addr : Row314DirectAffineCoupons.val (source e) k=issuer (2*(e.first+e.stride*k)) := by
      unfold Row314DirectAffineCoupons.val source issuer A B
      dsimp;ring
    rw [←addr]
    exact h

theorem raw (e : Entry) (checked : bought e=true) (n : ℕ)
    (on : n%modulus=row.first → ∃ k, n/modulus=e.first+e.stride*k)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (earlier : Row314CommonRank.Below Row314CriticalOriginal.old P (rawBuyer row n)) :
    ThreeLowPairRank.Q P (rawBuyer row n) := by
  apply Row314Common13Phases.raw row (by decide +kernel) n _ inv earlier
  intro live
  obtain ⟨k,equality⟩ := on live
  rw [equality]
  simpa only [row,Nat.zero_add] using witness e checked k

abbrev entry (i : Fin 256) : Entry :=
  Row314Common13EvenData.page000[i.val]'(by rw [Row314Common13EvenData.facts000.1];exact i.isLt)
#print axioms raw
end CollatzConjecture.Row314Common13EvenFirstWallets
