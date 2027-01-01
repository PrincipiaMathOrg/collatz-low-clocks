import Collatz.Community.Ledger.BankOriginalPurchases
namespace CollatzConjecture.BankRayCoordinate
open BankOriginalPurchases
set_option maxHeartbeats 4000000
def common (f : Family) := 2^37*(f.a-3^f.w)
def X (f : Family) := (num f 0*f.b-common f)/G f
def g (f : Family) (k : ℕ) := 3^(f.w-f.v+k)
def value (n a : ℕ) := 8*(2^23+a)+3^n*936511649
def Y (f : Family) (z : ℕ) := X f + num f 0*z

theorem data : ∀ i : Fin 5, let f := families i
    3^f.w ≤ f.a ∧ f.v ≤ f.w ∧ f.s = G f ∧
    num f 0*f.b = common f + G f*X f := by decide +kernel

theorem N (f : Family) (k : ℕ) : num f k = 2^k*num f 0 := by
  unfold num clock
  rw [← pow_add,show f.h+k+23+14=k+(f.h+0+23+14) by omega]

theorem D (f : Family) (k n : ℕ) : den f k n = 3^(f.w+k)*3^(n+5) := by
  unfold den
  rw [← pow_add,show f.w+k+n+5=f.w+k+(n+5) by omega]

theorem T (f : Family) (k n : ℕ) : period f k n = g f k*3^(n+20) := by
  unfold period g
  rw [← pow_add,show f.w-f.v+k+n+20=f.w-f.v+k+(n+20) by omega]

theorem lower (f : Family) (k n a : ℕ) (h : 3^f.w ≤ f.a) :
    lo f k n a = 2^k*common f + 3^(f.w+k)*(2^14*(2^23+a)+3^n*1930) := by
  have E : 2^k ≤ 3^k := Nat.pow_le_pow_left (by decide) k
  unfold lo offset common
  rw [pow_add 3 (f.w+k) n,pow_add 3 f.w k]
  have e : f.a = f.a-3^f.w+3^f.w := (Nat.sub_add_cancel h).symm
  have u : 3^k-2^k+2^k=3^k := Nat.sub_add_cancel E
  conv_lhs => rw [e]
  linear_combination (2^37*3^f.w)*u

private theorem scale {c x y m p : ℕ} (hp : 0 < p) :
    c+p*x ≡ c+p*y [MOD p*m] ↔ x ≡ y [MOD m] := by
  have e : c+p*x ≡ c+p*y [MOD p*m] ↔ p*x ≡ p*y [MOD p*m] := by
    rw [← ZMod.natCast_eq_natCast_iff,← ZMod.natCast_eq_natCast_iff]
    simp only [Nat.cast_add,add_right_inj]
  rw [e]
  unfold Nat.ModEq
  rw [Nat.mul_mod_mul_left,Nat.mul_mod_mul_left]
  exact ⟨Nat.eq_of_mul_eq_mul_left hp,congrArg (p * ·)⟩

theorem coordinate (i : Fin 5) (k n a z : ℕ) :
    let f := families i
    CRT f k n a z ↔ 2^k*Y f z ≡ g f k*(2*value n a) [MOD period f k n] := by
  let f := families i
  obtain ⟨ha,hv,hs,hb⟩ := data i
  change num f 0*f.b = common f + G f*X f at hb
  change f.s = G f at hs
  have rel : G f*g f k = 1024*3^(f.w+k) := by
    unfold G g
    rw [mul_assoc,← pow_add,show f.v+(f.w-f.v+k)=f.w+k by change f.v ≤ f.w at hv; omega]
  have left : num f k*buyer f z = 2^k*common f+G f*(2^k*Y f z) := by
    unfold buyer Y
    rw [N,hs,mul_assoc (2^k),mul_add (num f 0),hb]
    ring
  have right : lo f k n a + den f k n*C =
      2^k*common f+G f*(g f k*(2*value n a)) := by
    rw [lower f k n a ha,D,← mul_assoc (G f),rel,pow_add 3 n 5]
    unfold C value
    ring
  have modulus : den f k n*M = G f*period f k n := by
    rw [D,T,← mul_assoc (G f),rel,pow_add 3 n 5,pow_add 3 n 20]
    unfold M
    ring
  change CRT f k n a z ↔ _
  unfold CRT
  rw [left,right,modulus]
  exact scale (show 0<G f by unfold G; positivity)

theorem residue (i : Fin 5) (k n a : ℕ) :
    let f := families i
    ∃ r : ℕ, r < period f k n ∧ ∀ z, CRT f k n a z ↔ z % period f k n = r := by
  let f := families i
  have co : Nat.Coprime (num f k) (period f k n) :=
    (show Nat.Coprime 2 3 by decide).pow _ _
  obtain ⟨r,lt,eq⟩ := BankLinearCRT.linear (show 0<period f k n by unfold period; positivity)
    co (2^k*X f) (g f k*(2*value n a))
  refine ⟨r,lt,fun z => ?_⟩
  have E : 2^k*Y f z = 2^k*X f + num f k*z := by
    unfold Y
    rw [N f k]
    ring
  refine (coordinate i k n a z).trans ?_
  rw [E]
  exact eq z

#print axioms coordinate
#print axioms residue
end CollatzConjecture.BankRayCoordinate
