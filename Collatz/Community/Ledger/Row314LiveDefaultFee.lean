import Collatz.Community.Ledger.Row314OwnThreeCore

namespace CollatzConjecture.Row314LiveDefaultFee
open ThreeRow224Price (Live)

/-- The eight possible readings depend only on the low five bits of the raw index. -/
private theorem low_five : ∀ j : Fin 32, let n := (j : ℕ); let b := 82+288*n
    b%576=82 ∨ b%2304=2098 ∨ b%4608=946 ∨
    b%2304=1522 ∨ b%4608=370 ∨ b%9216=2674 ∨
    64 ∣ 46+162*n ∨ 128 ∣ 56+216*n := by decide +kernel

/-- Every living, unraised original row-314 input belongs to one of the three exact
tariff sectors. In particular a price witness requiring all three residues to fail
has no admissible original input. -/
theorem sectors (b : ℕ) (row : b % 288 = 82) (live : Live b)
    (low : ¬Row314OwnThreeFourFive.Raised b) : b%576=82 ∨ b%2304=2098 ∨ b%4608=946 := by
  unfold ThreeRow224Price.Live at live
  obtain ⟨op, _⟩ := live
  unfold ThreeLowPairRank.Open at op
  rcases op with ⟨n,hn,_⟩ | ⟨n,hn,_⟩ | ⟨n,rfl,guard⟩
  · omega
  · omega
  have inrange : n%32<32 := Nat.mod_lt _ (by decide)
  have cases := low_five ⟨n%32,inrange⟩
  change (82+288*(n%32))%576=82 ∨ (82+288*(n%32))%2304=2098 ∨
    (82+288*(n%32))%4608=946 ∨ (82+288*(n%32))%2304=1522 ∨
    (82+288*(n%32))%4608=370 ∨ (82+288*(n%32))%9216=2674 ∨
    64 ∣ 46+162*(n%32) ∨ 128 ∣ 56+216*(n%32) at cases
  rcases cases with a|a|a|a|a|a|a|a
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (by omega))
  · exact False.elim (low (Or.inl (by omega)))
  · exact False.elim (low (Or.inr (Or.inl (by omega))))
  · exact False.elim (low (Or.inr (Or.inr (Or.inl (by omega)))))
  · apply False.elim
    apply guard
    exact Or.inl (by norm_num; omega)
  · apply False.elim
    apply guard
    exact Or.inr (Or.inl (by norm_num; omega))

#print axioms sectors
end CollatzConjecture.Row314LiveDefaultFee
