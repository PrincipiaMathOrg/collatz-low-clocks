import Collatz.Community.Ledger.WalletRayFortyUnique
import Collatz.Community.Ledger.WalletBinaryCashGerm
namespace CollatzConjecture.WalletFullBinary
open WalletRayFortyTwoForms (B q n)
open WalletWholeH1 (b)
open WalletWholePairDepth (Both)
open WalletCashSlope (tube)
set_option exponentiation.threshold 8500
set_option maxRecDepth 7000
set_option maxHeartbeats 700000
def buyer (w : ℕ):=4130631442+9663676416*w
def arg (w : ℕ):=7171235+2^24*w
def small (w : ℕ):=6133283+14348907*w
def address (R : ℕ):=2796+2187*R
def neighbor (e z : ℕ):=2796+729*e+2187*z
theorem actual (w : ℕ) : b (arg w)=buyer w:=by dsimp [b,arg,buyer];omega
theorem whole_address (z : ℕ) : (∃ w,b z=buyer w) ↔ z%2^24=7171235:=by
  constructor
  · rintro ⟨w,e⟩;dsimp [b,buyer] at e;omega
  · intro rem;refine ⟨z/2^24,?_⟩;have h:=Nat.mod_add_div z (2^24);dsimp [b,buyer];omega
theorem root (R : ℕ) : arg (address R)=q R ∧ small (address R)=n R:=by dsimp [arg,address,small,q,n];omega
theorem neighbors (e z : ℕ) : buyer (neighbor e z)=27023769890578+2^30*3^8*e+2^30*3^9*z:=by dsimp [buyer,neighbor];omega
theorem raw (w : ℕ) : shortcutStep^[30] (buyer w)=small w ∧ shortcutStep^[30] (9*buyer w-1)=3*small w-4:=by
  have l : buyer w=4130631442+2^30*(9*w):=by dsimp [buyer];omega
  have h : 9*buyer w-1=37175682977+2^30*(81*w):=by dsimp [buyer];omega
  rw [l,shortcutIterate_add_pow,show shortcutStep^[30] 4130631442=6133283 by decide +kernel,
    show shortcutSlope 30 4130631442=1594323 by decide +kernel]
  rw [←l,h,shortcutIterate_add_pow,show shortcutStep^[30] 37175682977=18399845 by decide +kernel,
    show shortcutSlope 30 37175682977=531441 by decide +kernel]
  dsimp [small];omega
theorem lift (s d : ℕ) : ∃ R,s≡address R [MOD 2^d]:=by
  obtain ⟨r,_,w,h⟩:=WalletSuffixKernel.residue (2796+(2^d-s%2^d)) 2187 d (by decide : Odd (2187:ℕ))
  let a:=2^d-s%2^d
  have div : 2^d ∣address r+a:=⟨w,by have z:=h 0;dsimp [a,address];simp only [Nat.mul_zero,Nat.add_zero] at z;omega⟩
  have first : s%2^d+a=2^d:=Nat.add_sub_of_le (Nat.mod_lt s (Nat.two_pow_pos d)).le 
  have congr : s%2^d+a ≡ address r+a [MOD 2^d]:=by rw [first];exact Nat.modulus_modEq_zero.trans div.modEq_zero_nat.symm
  exact ⟨r,(Nat.mod_modEq s (2^d)).symm.trans (Nat.ModEq.add_right_cancel' a congr)⟩
def Buys (s d m : ℕ):=∃ K H,∀ x,K ≤ x → Both (arg (s+2^d*m*x)) H
theorem same {w R d m : ℕ} (odd : Odd m) (same : w≡address R [MOD 2^d]) :
    Buys w d m ↔ ∃ K H,∀ x,K ≤ x → Both (q (R+2^d*x)) H:=by
  have scaled : arg w≡q R [MOD 2^(24+d)]:=by
    rw [←(root R).1,pow_add];exact (same.mul_left' (2^24)).add_left 7171235
  have l (x : ℕ) : arg (w+2^d*m*x)=tube (arg w) (24+d) m x:=by dsimp only [arg,tube];rw [pow_add];ring
  have r (x : ℕ) : q (R+2^d*x)=tube (q R) (24+d) 2187 x:=by dsimp only [q,tube];rw [pow_add];ring
  have eq:=WalletBinaryCashGerm.invariant scaled odd (by decide : Odd (2187:ℕ))
  unfold WalletBinaryCashGerm.Buys at eq
  unfold Buys;simpa only [l,r] using eq
#print axioms same
end CollatzConjecture.WalletFullBinary
