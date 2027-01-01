import Collatz.Community.Ledger.Row314DenseFloorLower
import Collatz.Community.Ledger.Row314DenseUpperTransfer
import Collatz.Community.Ledger.Row314OwnOneTwinVariableClock

namespace CollatzConjecture.Row314DenseFloorPayments

open Row314CommonRank (parent Paid)
open ThreeRow224Price (Live)

def LowerBook (gain : ℕ) : Prop := ∀ d A b : ℕ, Odd A → 0 < b → ∃ r e m : ℕ, ∀ v : ℕ,
  let B := b+2^d*A*(r+2^e*v)
  let c := shortcutStep^[m] B
  0<c ∧ gain*c<B ∧ c%9=1 ∧ c%2304=2098 ∧ c%1024=818 ∧
  (∃ s : ℕ, c=82+288*(127+288*s) ∧ s%3^11=95159) ∧ Live c

/-- An upper contact can be added without losing any specified lower-arm gain. -/
theorem refine_lower {gain : ℕ} (lower : LowerBook gain) (h0 d A : ℕ) (odd : Odd A) :
    ∃ r e m j : ℕ, ∀ v : ℕ,
      let h := h0+2^d*A*(r+2^e*v)
      let B := parent h
      let c := shortcutStep^[m] B
      0 < c ∧ gain*c < B ∧ c%9=1 ∧ c%2304=2098 ∧ c%1024=818 ∧
      (∃ s : ℕ, c=82+288*(127+288*s) ∧ s%3^11=95159) ∧ Live c ∧
      shortcutStep^[m+j] (9*B-1) = shortcutStep^[j] (9*c-1) ∧
      ∀ W : ℕ → ℕ, W c < W B → Paid W h := by
  let b := parent h0
  let D := 5+d
  let S := 9*A
  have os : Odd S := (by decide : Odd (9:ℕ)).mul odd
  have aff (q : ℕ) : parent (h0+2^d*A*q) = b+2^D*S*q := by
    dsimp [b,D,S,parent]; rw [pow_add]; ring
  obtain ⟨r,e,m,lo⟩ := lower D S b os
    (by dsimp [b,parent]; omega)
  let base := b+2^D*S*r
  have reshape (z : ℕ) : b+2^D*S*(r+2^e*z) = base+2^(D+e)*S*z := by
    dsimp [base]; rw [pow_add]; ring
  have unit : ¬3 ∣ base := by
    have eq : base=parent (h0+2^d*A*r) := (aff r).symm
    rw [eq]; unfold parent; omega
  obtain ⟨f,u,j,hi⟩ := Row314DenseUpperTransfer.dense_upper m (D+e) S base os unit
  refine ⟨r+2^e*u,e+f,m,j,fun v => ?_⟩
  let z := u+2^f*v
  have rebase : r+2^e*u+2^(e+f)*v = r+2^e*z := by dsimp [z]; rw [pow_add]; ring
  dsimp only
  rw [rebase]
  have pa := aff (r+2^e*z)
  have upper := hi v
  obtain ⟨cp,lt,res,comp,bin,ball,live⟩ := lo z
  have hit : shortcutStep^[m+j] (9*parent (h0+2^d*A*(r+2^e*z))-1) =
      shortcutStep^[j] (9*shortcutStep^[m] (parent (h0+2^d*A*(r+2^e*z)))-1) := by
    rw [pa,reshape z]; exact upper
  rw [← pa] at cp lt res comp bin ball live
  refine ⟨cp,lt,res,comp,bin,ball,live,hit,?_⟩
  intro W order
  exact Or.inr (Or.inr (Or.inl ⟨_,cp,res,order,⟨m,0,rfl⟩,⟨m+j,j,hit⟩⟩))

/-- The same literal Floor ticket supplies a more than twofold smaller
receiver in a dyadic subprogression of every row-index progression. -/
theorem dense_floor (h0 d A : ℕ) (odd : Odd A) :
    ∃ r e m j : ℕ, ∀ v : ℕ,
      let h := h0+2^d*A*(r+2^e*v)
      let B := parent h
      let c := shortcutStep^[m] B
      0<c ∧ 2*c<B ∧ c%9=1 ∧ c%2304=2098 ∧ c%1024=818 ∧
      (∃ s : ℕ, c=82+288*(127+288*s) ∧ s%3^11=95159) ∧ Live c ∧
      shortcutStep^[m+j] (9*B-1)=shortcutStep^[j] (9*c-1) ∧
      ∀ W : ℕ → ℕ, W c<W B → Paid W h :=
  refine_lower (gain:=2) Row314DenseFloorLower.dense_lower h0 d A odd

/-- A strictly smaller live row donor with unit fee is affordable for any
positive caller fee, independent of the scale used elsewhere by the tariff. -/
theorem floor_order {L mult B c : ℕ} {fee : ℕ → ℕ}
    (bc : Live B) (cc : Live c) (br : B%288=82) (cr : c%2304=2098)
    (small : c < B) (one : fee c=1) (pos : 0 < fee B) :
    ThreeRow314Price.weight L fee mult c < ThreeRow314Price.weight L fee mult B := by
  rw [ThreeRow314Price.at_open314 cc (by omega),
    ThreeRow314Price.at_open314 bc br,one,one_mul]
  exact lt_of_lt_of_le small (by simpa using Nat.mul_le_mul_right B pos)

/-- For any positive fee that sets the one literal Floor ticket to one, a
single subray is paid simultaneously at all scales of the common row weight. -/
theorem both_families {fee : ℕ → ℕ} (positive : ∀ b, 0 < fee b)
    (ticket : ∀ s : ℕ, s%3^11=95159 → fee (82+288*(127+288*s))=1)
    (h0 d A : ℕ) (odd : Odd A) :
    ∃ r e : ℕ, ∀ v : ℕ, let h := h0+2^d*A*(r+2^e*v)
      (h%2=0 ∨ h%8=7) → ∀ L mult : ℕ, Paid (ThreeRow314Price.weight L fee mult) h := by
  obtain ⟨r,e,m,j,proof⟩ := dense_floor h0 d A odd
  refine ⟨r,e,fun v => ?_⟩
  let h := h0+2^d*A*(r+2^e*v)
  let B := parent h
  let c := shortcutStep^[m] B
  change (h%2=0 ∨ h%8=7) → ∀ L mult : ℕ, Paid (ThreeRow314Price.weight L fee mult) h
  intro fam L mult
  obtain ⟨_,size,_,comp,_,⟨s,addr,cls⟩,live,_,buy⟩ := proof v
  have bc : Live B := fam.elim Row314OwnOneTwinVariableClock.own1_live Row314CompFiveTwinAutomaton.comp5_live
  have one : fee c=1 := by rw [show c=82+288*(127+288*s) from addr]; exact ticket s cls
  apply buy
  exact floor_order bc live (by dsimp [B,parent]; omega) comp (by omega) one (positive B)

#print axioms refine_lower
#print axioms dense_floor
#print axioms floor_order
#print axioms both_families
end CollatzConjecture.Row314DenseFloorPayments
