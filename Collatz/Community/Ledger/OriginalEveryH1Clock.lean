import Collatz.Community.Ledger.OriginalTwoArmTail
import Collatz.Community.Ledger.OriginalMiddleShieldArithmetic
import Collatz.Reduction
namespace CollatzConjecture.OriginalEveryH1Clock
open Finset
open ThreeHeightSixGateCertificates (Form value endpoint upper)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

def buyer : Form:=⟨82,576⟩
def lower (t : ℕ):=107+729*t
def higher (t : ℕ):=935+6561*t
theorem six (t : ℕ) : shortcutStep^[6] (value buyer t)=lower t ∧
    shortcutStep^[6] (9*value buyer t-1)=higher t :=by
  have l:=endpoint_value buyer 6 t (by decide)
  have u:=endpoint_value (upper buyer) 6 t (by decide)
  rw [upper_value _ _ (by decide)] at u
  rw [l,u]
  rw [show endpoint buyer 6=⟨107,729⟩ by decide_cbv,
    show endpoint (upper buyer) 6=⟨935,6561⟩ by decide_cbv]
  exact ⟨rfl,rfl⟩

def badArm (n lo C D : ℕ) := (range (2^(29*n))).filter fun v=>
  value buyer (lo+v) ≤ 2^n*shortcutStep^[29*n] (C+D*(lo+v))
def bad (n lo : ℕ) := badArm n lo 107 729 ∪ badArm n lo 935 6561

private theorem large {n t x : ℕ} (cap : x≤12*value buyer t)
    (size : 2^(29*n)≤t) (lost : value buyer t≤2^n*shortcutStep^[29*n] x) :
    2^(29*n) ≤ 24*2^n*3^shortcutOddCount (29*n) x :=by
  let H:=29*n
  let b:=value buyer t
  have bpos : 0<b :=by change 0<82+576*t;omega
  have wallet : 2*2^H≤b :=by change 2*2^(29*n)≤82+576*t;omega
  have seed := Nat.pow_le_pow_left (by decide +kernel : (2:ℕ)*3^29≤4^29) n
  rw [mul_pow,←pow_mul,←pow_mul] at seed
  have err : 2*(2^n*3^H)≤2^H*b :=by
    have term:=Nat.mul_le_mul_left 2 seed
    have spend:=Nat.mul_le_mul_left (2^H) wallet
    rw [show (4:ℕ)^(29*n)=2^H*2^H by rw [←mul_pow];rfl] at term
    nlinarith only [term,spend]
  have aff:=(shortcutIterate_add_one_bounds H x).2
  rw [shortcutSlope_eq_three_pow] at aff
  have left:=Nat.mul_le_mul_left (2^H) lost
  have up:=Nat.mul_le_mul_left (2^H) (Nat.le_succ (shortcutStep^[H] x))
  have all:=Nat.mul_le_mul_left (2^n) (up.trans aff)
  have fair:=Nat.mul_le_mul_left (2^n*3^shortcutOddCount H x) cap
  change b≤2^n*shortcutStep^[H] x at lost
  change 2^H*b≤2^H*(2^n*shortcutStep^[H] x) at left
  change x≤12*b at cap
  change 2^n*3^shortcutOddCount H x*x≤2^n*3^shortcutOddCount H x*(12*b) at fair
  change 2^H≤24*2^n*3^shortcutOddCount H x
  apply Nat.le_of_mul_le_mul_right _ bpos
  nlinarith only [left,all,fair,err]

private theorem arm_count {n lo C D : ℕ} (size : (2:ℕ)^(29*n) ≤ lo)
    (odd : Odd D) (cap : ∀ t,C+D*t≤12*value buyer t) :
    (badArm n lo C D).card≤4*2^(28*n) :=by
  let M:=2^(29*n)
  let id (v : ℕ):=(C+D*(lo+v))%M
  have cop : M.Coprime D :=(Nat.coprime_two_right.mpr odd).symm.pow_left _
  have cnt : (badArm n lo C D).card≤(OriginalTwoArmTail.rare n).card :=by
    apply card_le_card_of_injOn id
    · intro v hv
      obtain ⟨_,lost⟩:=mem_filter.mp hv
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),?_⟩
      change 2^(29*n)≤24*2^n*3^shortcutOddCount (29*n) ((C+D*(lo+v))%2^(29*n))
      rw [shortcutOddCount_mod_pow]
      exact large (cap _) (by omega) lost
    · intro v hv w hw eq
      have l:=(mem_range.mp (mem_filter.mp hv).1)
      have r:=(mem_range.mp (mem_filter.mp hw).1)
      have cong : C+D*(lo+v) ≡ C+D*(lo+w) [MOD M] :=eq
      have shifted:=(Nat.ModEq.add_left_cancel' C cong).cancel_left_of_coprime cop
      have rest:=Nat.ModEq.add_left_cancel' lo shifted
      simpa only [M,Nat.ModEq,Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt r] using rest
  exact cnt.trans (OriginalTwoArmTail.bound n)

theorem count {n lo : ℕ} (size : (2:ℕ)^(29*n) ≤ lo) : (bad n lo).card≤8*2^(28*n) :=by
  have l:=arm_count (C:=107) (D:=729) size (by decide) (by intro t;change _≤12*(82+576*t);omega)
  have h:=arm_count (C:=935) (D:=6561) size (by decide) (by intro t;change _≤12*(82+576*t);omega)
  have joint:=card_union_le (badArm n lo 107 729) (badArm n lo 935 6561)
  unfold bad;omega

theorem prices {n lo v : ℕ} (inside : v<2^(29*n)) (pass : v∉bad n lo) :
    2^n*shortcutStep^[29*n+6] (value buyer (lo+v))<value buyer (lo+v) ∧
    2^n*shortcutStep^[29*n+6] (9*value buyer (lo+v)-1)<value buyer (lo+v) :=by
  rw [Function.iterate_add_apply,Function.iterate_add_apply,(six _).1,(six _).2]
  constructor
  · by_contra! fail
    exact pass (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr inside,fail⟩))
  · by_contra! fail
    exact pass (mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr inside,fail⟩))
#print axioms count
#print axioms prices
end CollatzConjecture.OriginalEveryH1Clock
