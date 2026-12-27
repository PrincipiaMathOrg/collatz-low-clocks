import Collatz.Community.Ledger.AffineMergeChecker
import Collatz.Community.Ledger.WalletUnitDonorArithmetic
namespace CollatzConjecture.WalletExactAffineContacts
open AffineMergeChecker
local notation "T" => shortcutStep

def atSeed (f : Aff) (z D k : ℕ) : ℕ×ℕ :=
  (T^[k] (f.eval z),shortcutSlope k (f.eval z)*((f.s*2^D)/2^k))

theorem read (f : Aff) (z D k : ℕ) (div : 2^k∣f.s*2^D) (t : ℕ) :
    T^[k] (f.eval (z+2^D*t))=(atSeed f z D k).1+(atSeed f z D k).2*t :=by
  have sv : 2^k*((f.s*2^D)/2^k)=f.s*2^D :=Nat.mul_div_cancel' div
  have repr : f.eval (z+2^D*t)=f.eval z+2^k*(((f.s*2^D)/2^k)*t) :=by
    rw [←Nat.mul_assoc,sv];simp only [Aff.eval];ring
  rw [repr,shortcutIterate_add_pow];dsimp only [atSeed];ring

theorem sound (f g : Aff) (z D i j : ℕ) (fd : 2^i∣f.s*2^D) (gd : 2^j∣g.s*2^D)
    (eq : atSeed f z D i=atSeed g z D j) (t : ℕ) :
    T^[i] (f.eval (z+2^D*t))=T^[j] (g.eval (z+2^D*t)) :=by rw [read f _ _ _ fd,read g _ _ _ gd,eq]

theorem labels {P : ℕ→Prop} (inv : ∀ x,P x↔P (T x)) {x y i j : ℕ} (eq : T^[i] x=T^[j] y) :
    P x ↔ P y :=(WalletUnitDonorArithmetic.walk inv i x).trans
      ((Iff.of_eq (congrArg P eq)).trans (WalletUnitDonorArithmetic.walk inv j y).symm)

#print axioms sound
end CollatzConjecture.WalletExactAffineContacts
