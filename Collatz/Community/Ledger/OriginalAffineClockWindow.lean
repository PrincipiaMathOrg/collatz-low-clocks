import Collatz.Community.Ledger.OriginalFixedFractionMoment
namespace CollatzConjecture.OriginalAffineClockWindow
open Finset
def badArm (wallet : ℕ→ℕ) (p n lo C D : ℕ) := (range (2^(20*n))).filter fun v=>
  wallet (lo+v) ≤ p^2*shortcutStep^[20*n] (C+D*(lo+v))
def bad (wallet : ℕ→ℕ) (p n lo A B C D : ℕ) := badArm wallet p n lo A B ∪ badArm wallet p n lo C D

private theorem large {p n b x : ℕ} (capacity : p^2*3^(20*n)≤4^(20*n)) (cap : x≤12*b)
    (wallet : 2*2^(20*n)≤b) (lost : b≤p^2*shortcutStep^[20*n] x) :
    2^(20*n) ≤ 24*p^2*3^shortcutOddCount (20*n) x :=by
  let H:=20*n
  have bpos : 0<b :=by have pos:=Nat.two_pow_pos (20*n);omega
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

theorem arm_count {wallet : ℕ→ℕ} {p n lo C D : ℕ} (capacity : p^2*3^(20*n)≤4^(20*n)) (size : ∀ v,2*(2:ℕ)^(20*n)≤wallet (lo+v))
    (odd : Odd D) (cap : ∀ t,C+D*t≤12*wallet t) :
    (badArm wallet p n lo C D).card≤5*p*2^(19*n) :=by
  let M:=2^(20*n)
  let id (v : ℕ):=(C+D*(lo+v))%M
  have cop : M.Coprime D :=(Nat.coprime_two_right.mpr odd).symm.pow_left _
  have cnt : (badArm wallet p n lo C D).card≤(OriginalFixedFractionMoment.rare p n).card :=by
    apply card_le_card_of_injOn id
    · intro v hv
      obtain ⟨_,lost⟩:=mem_filter.mp hv
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),?_⟩
      change 2^(20*n)≤24*p^2*3^shortcutOddCount (20*n) ((C+D*(lo+v))%2^(20*n))
      rw [shortcutOddCount_mod_pow]
      exact large capacity (cap _) (size _) lost
    · intro v hv w hw eq
      have l:=(mem_range.mp (mem_filter.mp hv).1)
      have r:=(mem_range.mp (mem_filter.mp hw).1)
      have cong : C+D*(lo+v) ≡ C+D*(lo+w) [MOD M] :=eq
      have shifted:=(Nat.ModEq.add_left_cancel' C cong).cancel_left_of_coprime cop
      have rest:=Nat.ModEq.add_left_cancel' lo shifted
      simpa only [M,Nat.ModEq,Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt r] using rest
  exact cnt.trans (OriginalFixedFractionMoment.bound p n)

theorem count {wallet : ℕ→ℕ} {p n lo A B C D : ℕ}
    (capacity : p^2*3^(20*n)≤4^(20*n)) (size : ∀ v,2*(2:ℕ)^(20*n)≤wallet (lo+v))
    (bi : Odd B) (di : Odd D) (left : ∀ t,A+B*t≤12*wallet t) (right : ∀ t,C+D*t≤12*wallet t) :
    (bad wallet p n lo A B C D).card≤10*p*2^(19*n) :=by
  have l:=arm_count capacity size bi left
  have h:=arm_count capacity size di right
  have joint:=card_union_le (badArm wallet p n lo A B) (badArm wallet p n lo C D)
  unfold bad;nlinarith only [joint,l,h]

theorem prices {wallet : ℕ→ℕ} {p n lo v A B C D : ℕ} (inside : v<2^(20*n))
    (hit : v∉bad wallet p n lo A B C D) :
    p^2*shortcutStep^[20*n] (A+B*(lo+v))<wallet (lo+v) ∧
    p^2*shortcutStep^[20*n] (C+D*(lo+v))<wallet (lo+v) :=by
  constructor
  · by_contra! fail
    exact hit (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr inside,fail⟩))
  · by_contra! fail
    exact hit (mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr inside,fail⟩))
#print axioms count
#print axioms prices
end CollatzConjecture.OriginalAffineClockWindow
