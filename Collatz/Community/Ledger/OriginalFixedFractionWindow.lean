import Collatz.Community.Ledger.OriginalFixedFractionMoment
import Collatz.Community.Ledger.OriginalEveryH1Clock
namespace CollatzConjecture.OriginalFixedFractionWindow
open Finset
open ThreeHeightSixGateCertificates (value)
open OriginalEveryH1Clock (buyer lower higher six)

def badArm (p n lo C D : ℕ) := (range (2^(20*n))).filter fun v=>
  value buyer (lo+v) ≤ p^2*shortcutStep^[20*n] (C+D*(lo+v))
def bad (p n lo : ℕ) := badArm p n lo 107 729 ∪ badArm p n lo 935 6561

private theorem large {p n t x : ℕ} (capacity : p^2*3^(20*n)≤4^(20*n)) (cap : x≤12*value buyer t)
    (size : 2^(20*n)≤t) (lost : value buyer t≤p^2*shortcutStep^[20*n] x) :
    2^(20*n) ≤ 24*p^2*3^shortcutOddCount (20*n) x :=by
  let H:=20*n
  let b:=value buyer t
  have bpos : 0<b :=by change 0<82+576*t;omega
  have wallet : 2*2^H≤b :=by change 2*2^(20*n)≤82+576*t;omega
  have seed:=capacity
  have err : 2*(p^2*3^H)≤2^H*b :=by
    have term:=Nat.mul_le_mul_left 2 seed
    have spend:=Nat.mul_le_mul_left (2^H) wallet
    rw [show (4:ℕ)^(20*n)=2^H*2^H by rw [←mul_pow];rfl] at term
    nlinarith only [term,spend]
  have aff:=(shortcutIterate_add_one_bounds H x).2
  rw [shortcutSlope_eq_three_pow] at aff
  have left:=Nat.mul_le_mul_left (2^H) lost
  have up:=Nat.mul_le_mul_left (2^H) (Nat.le_succ (shortcutStep^[H] x))
  have all:=Nat.mul_le_mul_left (p^2) (up.trans aff)
  have fair:=Nat.mul_le_mul_left (p^2*3^shortcutOddCount H x) cap
  change b≤p^2*shortcutStep^[H] x at lost
  change 2^H*b≤2^H*(p^2*shortcutStep^[H] x) at left
  change x≤12*b at cap
  change p^2*3^shortcutOddCount H x*x≤p^2*3^shortcutOddCount H x*(12*b) at fair
  change 2^H≤24*p^2*3^shortcutOddCount H x
  apply Nat.le_of_mul_le_mul_right _ bpos
  nlinarith only [left,all,fair,err]

private theorem arm_count {p n lo C D : ℕ} (capacity : p^2*3^(20*n)≤4^(20*n)) (size : (2:ℕ)^(20*n) ≤ lo)
    (odd : Odd D) (cap : ∀ t,C+D*t≤12*value buyer t) :
    (badArm p n lo C D).card≤5*p*2^(19*n) :=by
  let M:=2^(20*n)
  let id (v : ℕ):=(C+D*(lo+v))%M
  have cop : M.Coprime D :=(Nat.coprime_two_right.mpr odd).symm.pow_left _
  have cnt : (badArm p n lo C D).card≤(OriginalFixedFractionMoment.rare p n).card :=by
    apply card_le_card_of_injOn id
    · intro v hv
      obtain ⟨_,lost⟩:=mem_filter.mp hv
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),?_⟩
      change 2^(20*n)≤24*p^2*3^shortcutOddCount (20*n) ((C+D*(lo+v))%2^(20*n))
      rw [shortcutOddCount_mod_pow]
      exact large capacity (cap _) (by omega) lost
    · intro v hv w hw eq
      have l:=(mem_range.mp (mem_filter.mp hv).1)
      have r:=(mem_range.mp (mem_filter.mp hw).1)
      have cong : C+D*(lo+v) ≡ C+D*(lo+w) [MOD M] :=eq
      have shifted:=(Nat.ModEq.add_left_cancel' C cong).cancel_left_of_coprime cop
      have rest:=Nat.ModEq.add_left_cancel' lo shifted
      simpa only [M,Nat.ModEq,Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt r] using rest
  exact cnt.trans (OriginalFixedFractionMoment.bound p n)

theorem count {p n lo : ℕ} (capacity : p^2*3^(20*n)≤4^(20*n)) (size : (2:ℕ)^(20*n) ≤ lo) : (bad p n lo).card≤10*p*2^(19*n) :=by
  have l:=arm_count (C:=107) (D:=729) capacity size (by decide) (by intro t;change _≤12*(82+576*t);omega)
  have h:=arm_count (C:=935) (D:=6561) capacity size (by decide) (by intro t;change _≤12*(82+576*t);omega)
  have joint:=card_union_le (badArm p n lo 107 729) (badArm p n lo 935 6561)
  unfold bad;nlinarith only [joint,l,h]

theorem prices {p n lo v : ℕ} (inside : v<2^(20*n)) (pass : v∉bad p n lo) :
    p^2*shortcutStep^[20*n+6] (value buyer (lo+v))<value buyer (lo+v) ∧
    p^2*shortcutStep^[20*n+6] (9*value buyer (lo+v)-1)<value buyer (lo+v) :=by
  rw [Function.iterate_add_apply,Function.iterate_add_apply,(six _).1,(six _).2]
  constructor
  · by_contra! fail
    exact pass (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr inside,fail⟩))
  · by_contra! fail
    exact pass (mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr inside,fail⟩))
#print axioms count
#print axioms prices
end CollatzConjecture.OriginalFixedFractionWindow
