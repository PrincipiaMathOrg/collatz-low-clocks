import Collatz.Community.Ledger.WalletEntropyMoment
import Collatz.Community.Ledger.WalletSuffixKernel
namespace CollatzConjecture.WalletEntropyDigits
open Finset WalletEntropyMoment
abbrev tariff : ℕ:=2^4096*196609
set_option exponentiation.threshold 12000
set_option maxHeartbeats 2500000
def arm (n C D : ℕ) := (range (2^(20*n))).filter fun r =>
   (C+D*r)%2^(20*n)∈rare (13*tariff) n
def mask (n a s b t : ℕ) := arm n a s ∪ arm n b t
theorem arm_count (n C D : ℕ) (odd : Odd D) : (arm n C D).card≤13*tariff*2^(19*n) :=by
  let L:=2^(20*n)
  let f:=fun r=>(C+D*r)%L
  have pos : 0<13*tariff :=by decide +kernel
  have cop : L.Coprime D :=(Nat.coprime_two_right.mpr odd).symm.pow_left _
  have cnt : (arm n C D).card≤(rare (13*tariff) n).card :=by
    apply card_le_card_of_injOn f
    · exact fun _ h=>(mem_filter.mp h).2
    · intro u hu v hv eq
      have l:=(mem_range.mp (mem_filter.mp hu).1)
      have r:=(mem_range.mp (mem_filter.mp hv).1)
      have cong : C+D*u ≡ C+D*v [MOD L] :=eq
      have cut:=(Nat.ModEq.add_left_cancel' C cong).cancel_left_of_coprime cop
      change u%L=v%L at cut
      rw [Nat.mod_eq_of_lt (show u<L from l),Nat.mod_eq_of_lt (show v<L from r)] at cut
      exact cut
  exact cnt.trans (bound _ _ pos)
theorem mask_count (n a s b t : ℕ) (oddS : Odd s) (oddT : Odd t) :
    (mask n a s b t).card≤26*tariff*2^(19*n) :=by
  have l:=arm_count n a s oddS
  have u:=arm_count n b t oddT
  have sum:=card_union_le (arm n a s) (arm n b t)
  exact sum.trans ((Nat.add_le_add l u).trans_eq (by ring))

theorem heavy {B x d : ℕ} (pos : 0<B) (enough : 2^d≤B) (size : x≤12*B)
    (fail : B≤tariff*shortcutStep^[d] x) : 2^d≤13*tariff*3^shortcutOddCount d x :=by
  have c:=WalletEntropyMoment.centered d x
  rw [shortcutSlope_eq_three_pow] at c
  have t:=Nat.mul_le_mul_left (2^d) (Nat.le_succ (shortcutStep^[d] x))
  have u:=Nat.mul_le_mul_left tariff (t.trans c)
  have good : x+2^d≤13*B :=by omega
  have z:=Nat.mul_le_mul_left (tariff*3^shortcutOddCount d x) good
  apply Nat.le_of_mul_le_mul_right _ pos
  have l:=Nat.mul_le_mul_left (2^d) fail
  calc
    _ ≤ _ :=l
    _ = tariff*(2^d*shortcutStep^[d] x) :=by ring
    _ ≤ _ :=u
    _ = (tariff*3^shortcutOddCount d x)*(x+2^d) :=by ring
    _ ≤ _ :=z
    _ = _ :=by ring

theorem bad_arm {n C D q B : ℕ} (pos : 0<B) (enough : 2^(20*n)≤B) (size : C+D*q≤12*B)
    (fail : B≤tariff*shortcutStep^[20*n] (C+D*q)) : q%2^(20*n)∈arm n C D :=by
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),?_⟩⟩
  have congr : (C+D*(q%2^(20*n)))%2^(20*n)=(C+D*q)%2^(20*n) :=by
    exact (Nat.ModEq.refl C).add ((Nat.ModEq.refl D).mul (Nat.mod_modEq _ _))
  rw [congr,shortcutOddCount_mod_pow]
  exact heavy pos enough size fail

theorem transfer {n a s b t q B : ℕ} (pos : 0<B) (enough : 2^(20*n)≤B)
    (sizeL : a+s*q≤12*B) (sizeU : b+t*q≤12*B)
    (out : q%2^(20*n)∉mask n a s b t) :
    tariff*shortcutStep^[20*n] (a+s*q)<B ∧ tariff*shortcutStep^[20*n] (b+t*q)<B :=by
  constructor
  · by_contra! fail;exact out (mem_union_left _ (bad_arm pos enough sizeL fail))
  · by_contra! fail;exact out (mem_union_right _ (bad_arm pos enough sizeU fail))
#print axioms mask_count
#print axioms transfer
end CollatzConjecture.WalletEntropyDigits
