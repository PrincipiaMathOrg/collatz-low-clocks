import Collatz.Community.Ledger.Row314Receiver6857PrimitiveTest
namespace CollatzConjecture.Row314Receiver6857PrimitiveSiblings
open ThreeHeightSixGateCertificates (Form value)
open Row314CompFiveGraph (Used)
open Row314BoardB16IssuerTest (miss)
open Row314Receiver6857PrimitiveTest (Good listed listed_used gate0 row0 sample)
open private within from Collatz.Community.Ledger.Row314Receiver6857PrimitiveTest
theorem companion {f : Form} (member929 : listed f=true) (ok : Good 0 4865) {i v b : ℕ} (path : Used i v b) :
    ∀ k, b=value row0 k → ∃ t, b=value gate0 t ∧
      Used i v (value f t) := by
  induction path with
  | @primitive i v n e found member bare =>
    intro k addr
    have whole := ok _ (Nat.zero_le _) (within found)
    rw [sample,found] at whole
    have good := List.all_eq_true.mp whole _ member
    simp only [bare,Option.isSome_none,Bool.false_or,Bool.and_eq_true_iff] at good
    rcases Bool.or_eq_true_iff.mp good.1 with out|right
    · exact (miss out v k addr).elim
    obtain ⟨rfl,eq⟩ := of_decide_eq_true right
    exact ⟨v, congrArg (fun f => value f v) eq, listed_used member929 v⟩
  | @via i v n e refNo child j b found mem ref dep link hdr prior_ ih =>
    intro k eq
    obtain ⟨t,et,h1⟩ := ih k eq
    exact ⟨t,et,Row314AffineTerminals.Terminal.via found mem ref dep link hdr h1⟩

#print axioms companion
end CollatzConjecture.Row314Receiver6857PrimitiveSiblings
