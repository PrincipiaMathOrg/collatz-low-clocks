import Collatz.Community.Ledger.WalletHardSharpArms
namespace CollatzConjecture.WalletHardDonorBase
open Lower16DutyEndpoints (b z)
open WalletHardSharpSpine (Head a)
open NativeUpperPathAPI (value)
open Lower16SiblingPaths (D)
set_option maxHeartbeats 450000
set_option maxRecDepth 15000
set_option exponentiation.threshold 12000
def donor (t : ℕ):=value D (z t)
private theorem raw (j c s m : ℕ) : shortcutStep^[j] (c+2^j*(s*m))=shortcutStep^[j] c+shortcutSlope j c*(s*m) :=
  shortcutIterate_add_pow j c (s*m)
theorem opposite (t : ℕ) : shortcutStep^[12] (9*b t-1)=shortcutStep^[31] (donor t) :=by
  have l : 9*b t-1=1071609173428086854945+2^12*(11832592569282330624*t) :=by
    dsimp [b,z,Lower16SiblingPaths.B,value];omega
  have u : donor t=117465078765566910610+2^31*(2473901162496*t) :=by
    dsimp [donor,z,D,value];omega
  rw [l,u,raw,raw,
    show shortcutStep^[12] 1071609173428086854945=21191490001873787903 by decide +kernel,
    show shortcutStep^[31] 117465078765566910610=21191490001873787903 by decide +kernel,
    show shortcutSlope 12 1071609173428086854945=81 by decide +kernel,
    show shortcutSlope 31 117465078765566910610=387420489 by decide +kernel];ring
private theorem address {t w : ℕ} (head : Head 28 t w) : ∃ n,t=104109192+2^28*n ∧ w=381930555974023334209+3^44*n :=by
  have e:=WalletHardSharpSpine.affine 0 t
  rw [Nat.zero_add,head] at e
  have known : a 0+3^44*104109192=2^28*381930555974023334209 :=by decide +kernel
  have cong : a 0+3^44*t ≡ a 0+3^44*104109192 [MOD 2^28] :=by
    rw [←e,known];change _%2^28=_%2^28;rw [Nat.mul_mod_right,Nat.mul_mod_right]
  have rem : t%2^28=104109192 :=(Nat.ModEq.add_left_cancel' (a 0) cong).cancel_left_of_coprime (by decide +kernel : Nat.Coprime (2^28) (3^44))
  have tval : t=104109192+2^28*(t/2^28) :=by have q:=Nat.mod_add_div t (2^28);rw [rem] at q;exact q.symm
  refine ⟨t/2^28,tval,?_⟩
  have val : 2^28*w=2^28*(381930555974023334209+3^44*(t/2^28)) :=by
    calc
      _ = a 0+3^44*t :=e
      _ = (a 0+3^44*104109192)+2^28*(3^44*(t/2^28)) :=by nth_rw 1 [tval];ring
      _ = _ :=by rw [known];ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) val
theorem joint {t w : ℕ} (head : Head 28 t w) : shortcutStep^[78] (b t)=1+3^10*w ∧
    shortcutStep^[97] (9*donor t-1)=1+3^7*w :=by
  obtain ⟨n,et,ew⟩:=address head
  have l : b t=560643027360340557140405964946+2^78*(4782969*n) :=by
    rw [et];dsimp [b,z,Lower16SiblingPaths.B,value];omega
  have u : 9*donor t-1=4977872809509021829701250868513+2^97*(81*n) :=by
    rw [et];dsimp [donor,D,z,value];omega
  rw [l,u,raw,raw,ew,
    show shortcutStep^[78] 560643027360340557140405964946=22552617399710103861707242 by decide +kernel,
    show shortcutStep^[97] 4977872809509021829701250868513=835282125915189031915084 by decide +kernel,
    show shortcutSlope 78 560643027360340557140405964946=12157665459056928801 by decide +kernel,
    show shortcutSlope 97 4977872809509021829701250868513=26588814358957503287787 by decide +kernel]
  constructor <;> ring
#print axioms opposite
#print axioms joint
end CollatzConjecture.WalletHardDonorBase
