import Collatz.Community.Ledger.Row314Common13WalletAffine

namespace CollatzConjecture.Row314Common13WalletBank
open Row314Common13WalletAffine (Ray Registered)

structure Shard where
  ray : Nat → Option Ray
  original : ∀ i r, ray i = some r → Registered r

def readRay (xs : Array {r : Ray // Registered r}) (i : Nat) : Option Ray :=
  xs[i]?.map Subtype.val

theorem readRay_original (xs : Array {r : Ray // Registered r}) (i : Nat) (r : Ray)
    (h : readRay xs i = some r) : Registered r := by
  cases he : xs[i]? with
  | none => simp [readRay, he] at h
  | some value =>
    have eqn : value.val = r := by simpa [readRay, he] using h
    exact eqn ▸ value.property

def absent : Shard := ⟨fun _ => none, by intro i r h; cases h⟩
end CollatzConjecture.Row314Common13WalletBank
