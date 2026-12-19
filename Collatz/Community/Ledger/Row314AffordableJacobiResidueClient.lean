import Collatz.Community.Ledger.Row314AffordableJacobiResidue

namespace CollatzConjecture.Row314AffordableJacobiResidueClient

open Row314AffordableJacobiResidue (Fits)
open HeightOneSparseJacobiOriginal (Accepts)
set_option exponentiation.threshold 4096

/-- A concrete two-inequality word and every binary cofactor it certifies. -/
theorem physical_word (q : ℕ) :
    ∃ j ≤ 5, 0 < shortcutStep^[j] (1024+2^5*(32*q)) ∧
      shortcutStep^[j] (1024+2^5*(32*q)) ≤ 48+2^5*(2*q) := by
  simpa only [one_mul] using Row314AffordableParityWord.full_word
    (C:=1) (d:=5) (x:=1024) (s:=32) (B:=48) (S:=2)
    (by decide) (by decide) (by decide) (by decide) (by decide) q

/-- Use the actual degree of the Jacobi coefficient and the original Three Rows price. -/
theorem three_degree {P : ℕ → Prop} {d r : ℕ} (q : ℕ)
    (inv : Row314CriticalTransfer.Inv P) (len : 0 < d)
    (floor : 2^1029*d ≤ 82+576*r)
    (lo : Fits (2^1029) d 82 576 107 729 r)
    (hi : Fits (2^1029) d 82 576 935 6561 r)
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P
      ((82+576*r)+2^(d+6)*3^2*q)) :
    ThreeLowPairRank.Q P ((82+576*r)+2^(d+6)*3^2*q) :=
  Row314AffordableJacobiResidue.three inv len
    ((HeightOneSparseJacobiOriginal.actual_membership ..).mpr ⟨q,rfl⟩) floor lo hi below

/-- The corresponding degree on the original Sparse wallet. -/
theorem sparse_degree {P : ℕ → Prop} {d r : ℕ} (q : ℕ)
    (inv : Row314CriticalTransfer.Inv P) (len : 0 < d)
    (floor : 196609*d ≤ 10+144*r)
    (lo : Fits 196609 d 10 144 2 27 r)
    (hi : Fits 196609 d 10 144 152 2187 r)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P
      ((10+144*r)+2^(d+4)*3^2*q)) :
    TriplingOneFamilySparseRequests.Q P ((10+144*r)+2^(d+4)*3^2*q) :=
  Row314AffordableJacobiResidue.sparse inv len
    ((HeightOneSparseJacobiOriginal.actual_membership ..).mpr ⟨q,rfl⟩) floor lo hi below

#print axioms physical_word
#print axioms three_degree
#print axioms sparse_degree

end CollatzConjecture.Row314AffordableJacobiResidueClient
