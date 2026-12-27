import Collatz.Community.Ledger.Row314Common13NativePorts
import Collatz.Community.Ledger.Row314Common34Trit729_134

namespace CollatzConjecture.Row314Four81Common34Prior
open Row314Common13Original (issuer SignedRow rows)
open Row314Common13Phases (rawBuyer modulus)
open Row314Common13NativePorts (common34)
open Row314RunOneSourceOriginalClient (Witness)

theorem native134 (n : ℕ) : Witness (common34 (134+729*n)) :=
  Row314Common34Coupons.part134_729 n

theorem mapped (k : ℕ) :
    issuer (1+8*(51+81*(2+4*k))) = common34 (53+81*k) := by
  unfold issuer common34
  ring

theorem on_issuer (n : ℕ) : Witness (issuer (4297+23328*n)) := by
  have eq : issuer (4297+23328*n) = common34 (134+729*n) := by
    unfold issuer common34
    ring
  rw [eq]
  exact native134 n

theorem raw (a : SignedRow) (row : a ∈ rows) (k : ℕ)
    (selected : k % modulus = a.first →
      (a.offset + a.stride*(k/modulus)) % 23328 = 4297)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (rawBuyer a k)) :
    ThreeLowPairRank.Q P (rawBuyer a k) := by
  apply Row314Common13Phases.raw a row k _ inv below
  intro hit
  let v := a.offset + a.stride*(k/modulus)
  have repr := Nat.mod_add_div v 23328
  have residue : v % 23328 = 4297 := selected hit
  rw [residue] at repr
  exact (congrArg (fun x => Witness (issuer x)) repr).mp (on_issuer (v/23328))

#print axioms native134
#print axioms mapped
#print axioms on_issuer
#print axioms raw
end CollatzConjecture.Row314Four81Common34Prior
