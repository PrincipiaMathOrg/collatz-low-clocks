import Collatz.Community.Ledger.Row314Exact30InteriorBuyer

namespace CollatzConjecture.Row314Exact30InteriorPage000

open Row314Exact30InteriorBuyer

def tickets : List Ticket := [
  ⟨506, 729, 100209224512512340, 144115188075855872, 84, false⟩,
  ⟨1061, 2187, 17913732161518383764, 36893488147419103232, 92, false⟩,
  ⟨314, 6561, 28332014244459406013, 590295810358705651712, 96, false⟩,
  ⟨359, 6561, 64761364707831098053, 1180591620717411303424, 97, false⟩,
  ⟨781, 6561, 70348192180370934644, 590295810358705651712, 96, false⟩,
  ⟨1763, 6561, 20313488303225243023838, 75557863725914323419136, 103, false⟩,
  ⟨2288, 6561, 26359499346679749927642, 75557863725914323419136, 103, false⟩,
  ⟨2367, 6561, 852165001752367545070, 2361183241434822606848, 98, false⟩,
  ⟨2967, 6561, 2136187935180057011850, 4722366482869645213696, 99, false⟩,
  ⟨5050, 6561, 14200995005128449023, 18446744073709551616, 91, false⟩,
  ⟨6159, 6561, 17734688526771078540922, 18889465931478580854784, 101, false⟩,
  ⟨6170, 6561, 17349959090261004702, 18446744073709551616, 91, false⟩,
  ⟨25, 19683, 6214847844020618610, 4722366482869645213696, 99, false⟩,
  ⟨90, 19683, 348955481583404785812, 75557863725914323419136, 103, false⟩,
  ⟨334, 19683, 20087614862071053789, 1180591620717411303424, 97, false⟩,
  ⟨459, 19683, 55170296796201896526, 2361183241434822606848, 98, true⟩]

theorem checked : tickets.all verified = true := by decide +kernel

theorem original {c : Ticket} (mem : c ∈ tickets) (k : ℕ)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (Row314Exact30OriginalClient.buyer (markedIndex (c.residue + c.period*k)))) :
    ThreeLowPairRank.Q P
      (Row314Exact30OriginalClient.buyer (markedIndex (c.residue + c.period*k))) :=
  Row314Exact30InteriorBuyer.original c (List.all_eq_true.mp checked c mem) k inv prior

#print axioms original
end CollatzConjecture.Row314Exact30InteriorPage000
