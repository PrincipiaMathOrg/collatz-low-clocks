import Collatz.Community.Ledger.Row314Common13EvenCompactPrice058
import Collatz.Community.Ledger.Row314DirectAffineCoupons
import Collatz.Community.Ledger.Row314Common13Phases

namespace CollatzConjecture.Row314Common13EvenCompact058Seven
open Row314DirectAffineCoupons (Form cut val val_cut stock valid grant)
open Row314Common13EvenCompactPrice058 (A B wallet058)
open Row314RunOneSourceOriginalClient (Witness)
open Row314Common13Original (SignedRow issuer)
open Row314Common13Phases (rawBuyer modulus)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

private theorem direct {r m hs hd fee : ℕ} {s : Form} {cross : Bool}
    (price : ∀ k, stock (val s k) ≤ fee * val s k)
    (verified : valid (cut (A,B) r m) s hs hd fee cross = true) (k : ℕ) :
    Witness (issuer (2*(r+m*k))) := by
  have contact := grant price verified k
  have eqn : val (cut (A,B) r m) k=issuer (2*(r+m*k)) := by
    rw [val_cut]
    unfold val A B issuer
    ring
  rw [←eqn]
  exact contact

private theorem ticket102 (k : ℕ) : Witness (issuer (2*(516908+531441*k))) :=
  direct (hs:=24) (hd:=85) (fee:=1073741824) (cross:=false) (s:=(399487350211519319503054198908562,410718794473946326084931838541824))
    (fun j => (wallet058 102 (by decide +kernel)).registered j) (by decide +kernel) k

private theorem ticket123 (k : ℕ) : Witness (issuer (2*(510914+531441*k))) :=
  direct (hs:=24) (hd:=83) (fee:=1) (cross:=true) (s:=(32904579001507725284881023799090,34226566206162193840410986545152))
    (fun j => (wallet058 123 (by decide +kernel)).registered j) (by decide +kernel) k

private theorem ticket129 (k : ℕ) : Witness (issuer (2*(136289+531441*k))) :=
  direct (hs:=24) (hd:=78) (fee:=1) (cross:=true) (s:=(91432127542473262272969669682,356526731314189519170947776512))
    (fun j => (wallet058 129 (by decide +kernel)).registered j) (by decide +kernel) k

private theorem ticket133 (k : ℕ) : Witness (issuer (2*(156620+531441*k))) :=
  direct (hs:=24) (hd:=83) (fee:=1) (cross:=true) (s:=(10086868197399596057940366102322,34226566206162193840410986545152))
    (fun j => (wallet058 133 (by decide +kernel)).registered j) (by decide +kernel) k

private theorem ticket140 (k : ℕ) : Witness (issuer (2*(247502+531441*k))) :=
  direct (hs:=24) (hd:=77) (fee:=1) (cross:=false) (s:=(83020682129290449900523103026,178263365657094759585473888256))
    (fun j => (wallet058 140 (by decide +kernel)).registered j) (by decide +kernel) k

private theorem ticket141 (k : ℕ) : Witness (issuer (2*(459884+531441*k))) :=
  direct (hs:=24) (hd:=80) (fee:=1) (cross:=true) (s:=(1234086560223352661399719781170,1426106925256758076683791106048))
    (fun j => (wallet058 141 (by decide +kernel)).registered j) (by decide +kernel) k

private theorem ticket143 (k : ℕ) : Witness (issuer (2*(333767+531441*k))) :=
  direct (hs:=24) (hd:=83) (fee:=1) (cross:=true) (s:=(21495723599453660671410694950706,34226566206162193840410986545152))
    (fun j => (wallet058 143 (by decide +kernel)).registered j) (by decide +kernel) k

inductive DirectTicket where
  | slot102
  | slot123
  | slot129
  | slot133
  | slot140
  | slot141
  | slot143

def trit : DirectTicket → ℕ
  | .slot102 => 516908
  | .slot123 => 510914
  | .slot129 => 136289
  | .slot133 => 156620
  | .slot140 => 247502
  | .slot141 => 459884
  | .slot143 => 333767

theorem payment (slot : DirectTicket) (k : ℕ) : Witness (issuer (2*(trit slot+531441*k))) := by
  cases slot
  · exact ticket102 k
  · exact ticket123 k
  · exact ticket129 k
  · exact ticket133 k
  · exact ticket140 k
  · exact ticket141 k
  · exact ticket143 k

abbrev row : SignedRow := ⟨29,770325067,2147483648,357321237,0,2⟩
abbrev block (r : Fin modulus) (slot : DirectTicket) (k : ℕ) := r.val+modulus*(trit slot+531441*k)

theorem original (slot : DirectTicket) (r : Fin modulus) (k : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (rawBuyer row (block r slot k))) :
    ThreeLowPairRank.Q P (rawBuyer row (block r slot k)) := by
  apply Row314Common13Phases.raw row (by decide +kernel) (block r slot k) _ inv below
  intro _
  rw [block,Nat.add_mul_div_left _ _ (by decide : 0 < modulus),Nat.div_eq_of_lt r.isLt,Nat.zero_add]
  simpa only [row,Nat.zero_add] using payment slot k

#print axioms payment
#print axioms original
end CollatzConjecture.Row314Common13EvenCompact058Seven
