import Collatz.Community.Ledger.Row314Common13InteriorBuyer
import Collatz.Community.Ledger.Row314Common13Phases

namespace CollatzConjecture.Row314Common13RawBuyer
open Row314Common13Original (SignedRow rows issuer)
open Row314Common13Phases (rawBuyer modulus)
open Row314Common13InteriorBuyer (book)
open Row314RunOneSourceOriginalClient (Witness)

/-- A raw cofactor may be tested without first assuming that it reaches the issuer.
At a possible issuer the only premise is membership in the finite 270-ticket book. -/
theorem original (a : SignedRow) (ha : a ∈ rows) (k : ℕ)
    (member : k % modulus = a.first →
      ∃ c ∈ book, (a.offset + a.stride*(k/modulus)) % c.m = c.r)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (rawBuyer a k)) :
    ThreeLowPairRank.Q P (rawBuyer a k) := by
  apply Row314Common13Phases.raw a ha k _ inv prior
  intro hit
  obtain ⟨c,hc,addr⟩ := member hit
  let v := a.offset+a.stride*(k/modulus)
  change v%c.m=c.r at addr
  have eqn : c.r+c.m*(v/c.m)=v := by rw [←addr]; exact Nat.mod_add_div v c.m
  change Witness (issuer v)
  exact (congrArg (fun n => Witness (issuer n)) eqn).mp (Row314Common13InteriorBuyer.paid c hc (v/c.m))

abbrev separated (a b : Row314Common13Interior.Ticket) : Prop :=
  a.r % Nat.gcd a.m b.m ≠ b.r % Nat.gcd a.m b.m

theorem disjoint : book.Pairwise separated := by
  set_option maxRecDepth 24000 in
  set_option maxHeartbeats 4000000 in
  decide +kernel

theorem incompatible (a b : Row314Common13Interior.Ticket) (h : separated a b)
    (v : ℕ) (l : v % a.m = a.r) (r : v % b.m = b.r) : False := by
  apply h
  rw [←l, ←r, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left a.m b.m),
    Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right a.m b.m)]

#print axioms disjoint
#print axioms incompatible
#print axioms original
end CollatzConjecture.Row314Common13RawBuyer
