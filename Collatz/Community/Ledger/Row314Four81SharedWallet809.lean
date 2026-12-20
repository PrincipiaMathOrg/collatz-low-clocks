import Collatz.Community.Ledger.Row314Common34F25
import Collatz.Community.Ledger.Row314Common13NativePorts

namespace CollatzConjecture.Row314Four81SharedWallet809
open Row314DirectAffineCoupons (Form val cut Bought valid grant val_cut)
open Row314Common13Original (issuer SignedRow rows)
open Row314Common13NativePorts (exact32 exact33 common34)
open Row314Common13Phases (rawBuyer modulus)
open Row314RunOneSourceOriginalClient (Witness)

private abbrev s : Form := (363165793000570570546,3407786659953311219712)
private abbrev d : Form := (2374677577113074864095481650,22282920707136844948184236032)

theorem selected (n : ℕ) : Witness (issuer (5593+52488*n)) := by
  have price (j : ℕ) : Row314DirectAffineCoupons.stock (val d j) ≤ 1*val d j := by
    have eq : val d j = 903804604210+4947802324992*(479945927734070+4503599627370496*j) := by
      unfold val d
      ring
    rw [eq, Row314Common34Coupons.wallet809]
    omega
  have paths : valid s d 43 91 1 false = true := by decide +kernel
  have eq : issuer (5593+52488*n) = val s n := by
    unfold issuer val s
    ring
  rw [eq]
  exact grant price paths n

theorem native32 (n : ℕ) : Witness (exact32 (3630+6561*n)) := by
  have eq : exact32 (3630+6561*n) = issuer (5593+52488*(1+2*n)) := by unfold exact32 issuer; ring
  rw [eq]
  exact selected _

theorem native33 (n : ℕ) : Witness (exact33 (174+6561*n)) := by
  have eq : exact33 (174+6561*n) = issuer (5593+52488*(4*n)) := by unfold exact33 issuer; ring
  rw [eq]
  exact selected _

theorem native34 (n : ℕ) : Witness (common34 (3455+6561*n)) := by
  have eq : common34 (3455+6561*n) = issuer (5593+52488*(2+4*n)) := by unfold common34 issuer; ring
  rw [eq]
  exact selected _

theorem raw (a : SignedRow) (row : a ∈ rows) (k : ℕ)
    (selectedPhase : k % modulus = a.first →
      (a.offset + a.stride*(k/modulus)) % 52488 = 5593)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (rawBuyer a k)) :
    ThreeLowPairRank.Q P (rawBuyer a k) := by
  apply Row314Common13Phases.raw a row k _ inv below
  intro hit
  let v := a.offset + a.stride*(k/modulus)
  have repr := Nat.mod_add_div v 52488
  have residue : v % 52488 = 5593 := selectedPhase hit
  rw [residue] at repr
  exact (congrArg (fun x => Witness (issuer x)) repr).mp (selected (v/52488))

#print axioms selected
#print axioms native32
#print axioms native33
#print axioms native34
#print axioms raw
end CollatzConjecture.Row314Four81SharedWallet809
