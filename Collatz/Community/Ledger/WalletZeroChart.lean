import Collatz.Community.Ledger.WalletZeroPivot
import Collatz.Community.Ledger.WalletZeroParityCode
namespace CollatzConjecture.WalletZeroChart
open WalletRationalGerm (atQ)
open WalletTernaryBasin (Zero)
open RayComponentCore (Label norm)
open private lift from Collatz.Community.Ledger.WalletZeroPivot

/-- The whole two-parameter price family obtained from a chart by
    replacing its argument with U+V*R. -/
def numerator (x : Label) (k : ℕ) (p U V : ℤ) : ℤ :=
  3^k * ((x.1:ℤ)+x.2*U) - p*(x.2*V)

theorem normalized (x : Label) (h k : ℕ) (p U V : ℤ) :
    Zero (3^k) (numerator x k p U V) ↔
    Zero (3^k) (numerator (norm x h) k p U V) :=by
  let z:ℤ:=3^k*U-p*V
  have ev (y : Label) : (atQ (3^k) z 0 y).1=numerator y k p U V :=by
    unfold atQ numerator z;ring
  rw [←ev,←ev]
  exact (lift (WalletZeroParityCode.odd3 k) z x h).symm

/-- Once the normalized slope has at least k factors of three, membership
in the zero basin is exactly one affine equation on U and V. -/
theorem line_of_shape (x : Label) (h k r A : ℕ)
    (shape : norm x h=(A,3^(k+r))) (p U V : ℤ) :
    Zero (3^k) (numerator x k p U V) ↔
      (A:ℤ)=3^r*(p*V-3^k*U) :=by
  rw [normalized x h,shape]
  let n:ℤ:=A-3^r*(p*V-3^k*U)
  have evaluate : numerator (A,3^(k+r)) k p U V=3^k*n :=by
    change 3^k*((A:ℤ)+((3^(k+r):ℕ):ℤ)*U)-p*(((3^(k+r):ℕ):ℤ)*V)=_
    push_cast
    dsimp [n];rw [pow_add];ring
  rw [evaluate]
  have eq : n=0 ↔ (A:ℤ)=3^r*(p*V-3^k*U) :=by dsimp [n];omega
  rw [←eq]
  constructor
  · intro yes;by_contra no
    exact WalletTernaryBasin.multiple (WalletZeroParityCode.odd3 k) no yes
  · intro hit;exact ⟨0,by simp [hit]⟩

theorem empty (x : Label) (h k r A : ℕ)
    (shape : norm x h=(A,3^(k+r))) (absent : ¬(3:ℤ)^r∣A) :
    ∀ p U V : ℤ,¬Zero (3^k) (numerator x k p U V) :=by
  intro p U V hit
  exact absent ⟨_,(line_of_shape x h k r A shape p U V).mp hit⟩

/-- If two normalized ports are integral at their prescribed pivots, the
two zero conditions are simultaneous linear Diophantine equations. -/
theorem both (x y : Label) (hx hy k l r s A B : ℕ)
    (sx : norm x hx=(A,3^(k+r))) (sy : norm y hy=(B,3^(l+s)))
    (p q U V : ℤ) :
    (Zero (3^k) (numerator x k p U V) ∧ Zero (3^l) (numerator y l q U V)) ↔
    ((A:ℤ)=3^r*(p*V-3^k*U) ∧ (B:ℤ)=3^s*(q*V-3^l*U)) :=
  and_congr (line_of_shape x hx k r A sx p U V) (line_of_shape y hy l s B sy q U V)
open private scale_iter from Collatz.Community.Ledger.WalletTernaryBasin

private theorem scale_zero (j r : ℕ) (n : ℤ) :
    Zero (3^(j+r)) (3^j*n) ↔ Zero (3^r) n :=by
  rw [pow_add]
  constructor
  · rintro ⟨t,hit⟩
    rw [scale_iter (WalletZeroParityCode.odd3 j) (WalletZeroParityCode.odd3 r)] at hit
    exact ⟨t,(mul_eq_zero.mp hit).resolve_left (by positivity)⟩
  · rintro ⟨t,hit⟩
    exact ⟨t,by rw [scale_iter (WalletZeroParityCode.odd3 j) (WalletZeroParityCode.odd3 r),hit,mul_zero]⟩

theorem code_of_shape (x : Label) (h j r A : ℕ)
    (shape : norm x h=(A,3^j)) (p U V : ℤ) :
    Zero (3^(j+r)) (numerator x (j+r) p U V) ↔
    ∃ digits : List ℕ,digits.length≤r ∧
      p*V-3^(j+r)*U=3^r*(A:ℤ)+WalletZeroParityCode.magnitude r digits :=by
  rw [normalized x h,shape]
  have eq:numerator (A,3^j) (j+r) p U V =
      3^j*(3^r*(A:ℤ)-(p*V-3^(j+r)*U)) :=by
    change 3^(j+r)*((A:ℤ)+((3^j:ℕ):ℤ)*U)-p*(((3^j:ℕ):ℤ)*V)=_
    push_cast;rw [pow_add];ring
  rw [eq,scale_zero,WalletZeroParityCode.exactly]
  constructor <;> rintro ⟨digits,length,value⟩ <;> exact ⟨digits,length,by omega⟩

/-- The simultaneous lower and upper ray-40 pivots differ by exactly four
in a common ternary denominator. Their signed intercept values determine the
only possible replacement parameters with no orbit search. -/
theorem reconstruct (p D U V X Y : ℤ) (first : p*V-D*U=X)
    (second : (3*p-4)*V-(3*D)*U=Y) :
    4*V=3*X-Y ∧ D*U=p*V-X :=by
  constructor
  · linear_combination 3*first-second
  · linear_combination -first

#print axioms code_of_shape
#print axioms reconstruct
#print axioms line_of_shape
#print axioms empty
#print axioms both
end CollatzConjecture.WalletZeroChart
