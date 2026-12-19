import Collatz.Community.Ledger.WalletEntropyDigits
namespace CollatzConjecture.WalletEntropyCover
open Finset WalletEntropyDigits

set_option exponentiation.threshold 12000
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
def lift (K L : ℕ) (S : Finset ℕ) := ((range K) ×ˢ S).image fun p=>p.1*L+p.2
def small (a s b t : ℕ) : ℕ→Finset ℕ
  | 0=>{0}
  | n+1=>small a s b t n ∪ lift (2^20) (2^(20*n)) (mask n a s b t)
def cover (a s b t n : ℕ) := small a s b t n ∪ mask n a s b t
theorem card_small (a s b t : ℕ) (os : Odd s) (ot : Odd t) (n : ℕ) :
    (small a s b t n).card≤53*tariff*2^(19*n) :=by
  induction n with
  | zero =>
    change ({0}:Finset ℕ).card ≤ 53*tariff*2^(19*0)
    rw [card_singleton]
    decide +kernel
  | succ n ih =>
    have block : (lift (2^20) (2^(20*n)) (mask n a s b t)).card≤2^20*(26*tariff*2^(19*n)) :=by
      calc
        _ ≤ ((range (2^20)) ×ˢ (mask n a s b t)).card :=card_image_le
        _ = _ :=by rw [card_product,card_range]
        _ ≤ _ :=Nat.mul_le_mul_left _ (mask_count n a s b t os ot)
    apply (card_union_le ..).trans ((Nat.add_le_add ih block).trans ?_)
    rw [show 19*(n+1)=19*n+19 by omega,pow_add]
    have coeff : (53:ℕ)+2^20*26≤53*2^19 :=by decide +kernel
    calc
      _ = (53+2^20*26)*(tariff*2^(19*n)) :=by ring
      _ ≤ (53*2^19)*(tariff*2^(19*n)) :=Nat.mul_le_mul_right _ coeff
      _ = _ :=by ring

theorem card_cover (a s b t : ℕ) (os : Odd s) (ot : Odd t) (n : ℕ) :
    (cover a s b t n).card≤79*tariff*2^(19*n) :=
  (card_union_le ..).trans ((Nat.add_le_add (card_small a s b t os ot n) (mask_count n a s b t os ot)).trans_eq (by ring))

private theorem lifted {K L q : ℕ} {S : Finset ℕ} (lp : 0<L) (limit : q<K*L)
    (member : q%L∈S) : q∈lift K L S :=by
  unfold lift
  exact Finset.mem_image.mpr ⟨(q/L,q%L),mem_product.mpr
    ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul lp).mpr limit),member⟩,by
      dsimp
      rw [Nat.mul_comm (q/L),Nat.add_comm,Nat.mod_add_div]⟩

attribute [local irreducible] lift mask

theorem mem_small {a s b t q n : ℕ} (sz : q<2^(20*n))
    (bad : ∀ j,2^(20*j)≤q→q%2^(20*j)∈mask j a s b t) : q∈small a s b t n :=by
  induction n with
  | zero =>
    have : q=0 :=by simpa using sz
    simp [small,this]
  | succ n ih =>
    by_cases inside : q<2^(20*n)
    · exact mem_union_left _ (ih inside)
    · have sz' : q<2^20*2^(20*n) :=by
        rw [show 20*(n+1)=20+20*n by omega,pow_add] at sz
        exact sz
      have rem := bad n (Nat.le_of_not_gt inside)
      have mem:=@lifted (2^20) (2^(20*n)) q (mask n a s b t) (Nat.two_pow_pos (20*n)) sz' rem
      exact Finset.mem_union_right (small a s b t n) mem

theorem covers {a s b t q : ℕ} (bad : ∀ j,2^(20*j)≤q→q%2^(20*j)∈mask j a s b t)
    (n : ℕ) : q%2^(20*n)∈cover a s b t n :=by
  by_cases short : q<2^(20*n)
  · rw [Nat.mod_eq_of_lt short];exact mem_union_left _ (mem_small short bad)
  · exact mem_union_right _ (bad n (by omega))
#print axioms card_cover
#print axioms covers
end CollatzConjecture.WalletEntropyCover
