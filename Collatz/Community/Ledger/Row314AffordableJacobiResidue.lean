import Collatz.Community.Ledger.Row314AffordableParityWord
import Collatz.Community.Ledger.Row314OriginalPeriodicAnchors
import Collatz.Community.Ledger.HeightOneSparseJacobiOriginal

namespace CollatzConjecture.Row314AffordableJacobiResidue
open Row314OriginalPeriodicAnchors (At)
open Row314CriticalOriginal (old)
open Row314CriticalTransfer (Inv)
open HeightOneSparseJacobiOriginal (Accepts)
set_option exponentiation.threshold 4096

/-- Two integer inequalities at the selected charge radius. -/
structure Fits (C d A S x s r : ℕ) : Prop where
  first : 3*C*shortcutSlope d (x+s*r)*(x+s*r) ≤ 2^(d+1)*(A+S*r)
  stride : 3*C*shortcutSlope d (x+s*r)*s ≤ 2^(d+1)*S

private theorem anchor {C d A S x s r k : ℕ} (f : ℕ → ℕ)
    (head : ∀ u, shortcutStep^[k] (f u)=x+s*u)
    (px : 0 < x) (len : 0 < d) (floor : C*d ≤ A+S*r)
    (fits : Fits C d A S x s r) (q : ℕ) :
    At C (A+S*(r+2^d*q)) (f (r+2^d*q)) := by
  obtain ⟨j,_,pos,cost⟩ := Row314AffordableParityWord.full_word
    (x:=x+s*r) (by omega) len floor fits.first fits.stride q
  refine ⟨_,j+k,0,pos,?_,?_⟩
  · convert cost using 1
    ring
  · rw [Function.iterate_add_apply,head]
    have eqn : x+s*(r+2^d*q)=(x+s*r)+2^d*(s*q) := by ring
    rw [eqn]
    rfl

private theorem initial (k a m h e : ℕ) (first : shortcutStep^[k] a=h)
    (stride : shortcutSlope k a*m=e) (u : ℕ) :
    shortcutStep^[k] (a+(2^k*m)*u)=h+e*u := by
  rw [Nat.mul_assoc,shortcutIterate_add_pow,first,←Nat.mul_assoc,stride]

private theorem lower_three (u : ℕ) : shortcutStep^[6] (82+576*u)=107+729*u :=
  initial 6 82 9 107 729 (by decide) (by decide) u
private theorem upper_three (u : ℕ) : shortcutStep^[6] (9*(82+576*u)-1)=935+6561*u := by
  rw [show 9*(82+576*u)-1=737+5184*u by omega]
  exact initial 6 737 81 935 6561 (by decide) (by decide) u
private theorem lower_sparse (u : ℕ) : shortcutStep^[4] (10+144*u)=2+27*u :=
  initial 4 10 9 2 27 (by decide) (by decide) u
private theorem upper_sparse (u : ℕ) : shortcutStep^[4] (9*(10+144*u)-1)=152+2187*u := by
  rw [show 9*(10+144*u)-1=89+1296*u by omega]
  exact initial 4 89 81 152 2187 (by decide) (by decide) u

theorem three {P : ℕ → Prop} {d r b : ℕ} (inv : Inv P) (len : 0 < d)
    (read : Accepts b (82+576*r) (2^(d+6)*3^2))
    (floor : 2^1029*d ≤ 82+576*r)
    (lo : Fits (2^1029) d 82 576 107 729 r)
    (hi : Fits (2^1029) d 82 576 935 6561 r)
    (below : Row314CommonRank.Below old P b) : ThreeLowPairRank.Q P b := by
  obtain ⟨q,addr⟩ := (HeightOneSparseJacobiOriginal.actual_membership ..).mp read
  have eqn : b=82+576*(r+2^d*q) := by rw [addr,pow_add]; ring
  rw [eqn] at below ⊢
  exact Row314OriginalPeriodicAnchors.three inv _ below
    (anchor _ lower_three (by decide) len floor lo q)
    (anchor _ upper_three (by decide) len floor hi q)

theorem sparse {P : ℕ → Prop} {d r b : ℕ} (inv : Inv P) (len : 0 < d)
    (read : Accepts b (10+144*r) (2^(d+4)*3^2))
    (floor : 196609*d ≤ 10+144*r)
    (lo : Fits 196609 d 10 144 2 27 r) (hi : Fits 196609 d 10 144 152 2187 r)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P b) :
    TriplingOneFamilySparseRequests.Q P b := by
  obtain ⟨q,addr⟩ := (HeightOneSparseJacobiOriginal.actual_membership ..).mp read
  have eqn : b=10+144*(r+2^d*q) := by rw [addr,pow_add]; ring
  rw [eqn] at below ⊢
  exact Row314OriginalPeriodicAnchors.sparse inv below
    (anchor _ lower_sparse (by decide) len floor lo q)
    (anchor _ upper_sparse (by decide) len floor hi q)

#print axioms three
#print axioms sparse
end CollatzConjecture.Row314AffordableJacobiResidue
