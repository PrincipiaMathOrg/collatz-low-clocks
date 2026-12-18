import Collatz.Community.Ledger.Row314Common13SecondInterior
import Collatz.Community.Ledger.Row314Exact30OriginalClient

namespace CollatzConjecture.Row314Exact30InteriorBuyer

open Row314DirectAffineCoupons
open Row314Exact30OriginalClient (source buyer)
open Row314RunOneSourceOriginalClient (Witness)

structure Ticket where
  residue : ℕ
  period : ℕ
  first : ℕ
  stride : ℕ
  clock : ℕ
  crossed : Bool

def owner : Form := (234695813803886386, 259700248434180096)

def donor (c : Ticket) : Form :=
  (372019762 + 1207959552*c.first, 1207959552*c.stride)

def verified (c : Ticket) : Bool :=
  valid (cut owner c.residue c.period) (donor c) 42 c.clock 1 c.crossed

theorem witness (c : Ticket) (ok : verified c = true) (k : ℕ) :
    Witness (source (c.residue + c.period*k)) := by
  have affordable (i : ℕ) : stock (val (donor c) i) ≤ 1 * val (donor c) i := by
    have form : val (donor c) i = 372019762 + 1207959552*(c.first + c.stride*i) := by
      unfold val donor
      ring
    rw [form, Row314Common13SecondInterior.wallet, Nat.one_mul]
  have paid := grant affordable ok k
  rw [val_cut] at paid
  exact paid

def markedIndex (t : ℕ) := 1050356718 + 1162261467*t

theorem at_buyer {t : ℕ} (paid : Witness (source t))
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (markedIndex t))) :
    ThreeLowPairRank.Q P (buyer (markedIndex t)) := by
  let j := 243624 + 262144 * markedIndex t
  have addr : buyer (markedIndex t) = 82 + 576*(14923 + 16384*j) := by
    dsimp [buyer, j, markedIndex]
    omega
  rw [addr] at prior ⊢
  apply Row314RunOneSourceOriginalClient.consume j _ inv prior
  intro h u atSource atIndex
  have hu : u = 236904 + 262144*t := by
    dsimp [j, markedIndex] at atIndex
    omega
  have eqn : Row314CommonRank.parent h = source t := by
    rw [atSource, hu]
    unfold source
    omega
  exact Row314RunOneSourceOriginalClient.funded_of_witness eqn (Row314Exact30OriginalClient.stock t) paid

theorem original (c : Ticket) (ok : verified c = true) (k : ℕ)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (buyer (markedIndex (c.residue+c.period*k)))) :
    ThreeLowPairRank.Q P (buyer (markedIndex (c.residue+c.period*k))) :=
  at_buyer (witness c ok k) inv prior

#print axioms witness
#print axioms original
end CollatzConjecture.Row314Exact30InteriorBuyer
