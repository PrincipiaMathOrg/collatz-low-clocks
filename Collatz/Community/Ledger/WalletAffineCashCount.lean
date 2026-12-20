import Collatz.Community.Ledger.WalletEntropyMoment
import Collatz.Community.Ledger.WalletPairedWords
namespace CollatzConjecture.WalletAffineCashCount
open Finset
open WalletPairedWords (Arm val)
set_option maxHeartbeats 550000
abbrev depth (l : ℕ):=80*l
def heavy (p : Arm) (l : ℕ) := (range (2^(depth l))).filter fun r=>2^(78*l) ≤ shortcutSlope (depth l) (val p r)
def exceptional (p : Arm) (l : ℕ) :=range (2^(79*l)) ∪ heavy p l
private theorem splitpow (l : ℕ) : (2:ℕ)^(depth l)=2^(2*l)*2^(78*l) :=by rw [←pow_add,show 2*l+78*l=depth l by unfold depth;omega]
theorem heavy_count (p : Arm) (l : ℕ) : (heavy p l).card ≤ 2^(78*l):=by
  let N:=2^(depth l)
  let f:=fun r=>val p r%N
  let rare:=WalletEntropyMoment.rare (2^(2*l)) (4*l)
  have k : 20*(4*l)=depth l:=by unfold depth;omega
  have bound : (heavy p l).card ≤ rare.card:=by
    apply card_le_card_of_injOn f
    · intro r used
      obtain ⟨rb,expensive⟩:=mem_filter.mp used
      apply mem_filter.mpr
      constructor
      · apply mem_range.mpr;rw [k];exact Nat.mod_lt _ (Nat.two_pow_pos _)
      rw [k,←shortcutSlope_eq_three_pow]
      have id : val p r=f r+2^(depth l)*(val p r/N):=(Nat.mod_add_div ..).symm
      have sl:=(congrArg (shortcutSlope (depth l)) id).trans (WalletProfileSlopes.periodic ..)
      dsimp only [f] at sl
      rw [←sl,splitpow]
      exact Nat.mul_le_mul_left _ expensive
    · intro a ha b hb eq
      have x:=mem_range.mp (mem_filter.mp ha).1
      have y:=mem_range.mp (mem_filter.mp hb).1
      have eq' : p.base+p.slope*a≡p.base+p.slope*b [MOD N]:=eq
      have cop : N.Coprime p.slope:=(Nat.coprime_two_right.mpr p.odd).symm.pow_left _
      exact ((Nat.ModEq.add_left_cancel' p.base eq').cancel_left_of_coprime cop).eq_of_lt_of_lt x y
  apply bound.trans
  have up:=WalletEntropyMoment.bound (2^(2*l)) (4*l) (Nat.two_pow_pos _)
  have comb : (2:ℕ)^(2*l)*2^(19*(4*l))=2^(78*l):=by rw [←pow_add];congr 1;omega
  exact up.trans_eq comb
theorem count (p : Arm) (l : ℕ) : (exceptional p l).card ≤ 2^(79*l)+2^(78*l) :=
  (card_union_le ..).trans (by rw [card_range];exact Nat.add_le_add_left (heavy_count p l) _)
private theorem budget {C S U V d t a g : ℕ} (fit : C*a<g)
    (size : U+2^d ≤ a*t) (payment : 2^d*V ≤ S*(U+2^d)) (cap : S*g ≤ 2^d) (pos : 0<S) (tp : 0<t) :
    C*V<t:=by
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  calc
    _ = C*(2^d*V) :=by ring
    _ ≤ C*(S*(U+2^d)) :=Nat.mul_le_mul_left C payment
    _ ≤ C*(S*(a*t)) :=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ size)
    _ = S*((C*a)*t) :=by ring
    _ < S*(g*t) :=Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right fit tp) pos
    _ = (S*g)*t :=by ring
    _ ≤ _ :=Nat.mul_le_mul_right _ cap
theorem all_cash (p : Arm) (l C r : ℕ) (rb : r<2^(depth l)) (clean : r∉exceptional p l)
    (large : C*(p.base+p.slope+2^l)<2^(2*l)) (n : ℕ) :
    let t:=r+2^(depth l)*n
    C*shortcutStep^[depth l] (val p t)<t :=by
  have miss : r∉range (2^(79*l)) ∧ r∉heavy p l:=by simpa only [exceptional,Finset.mem_union,not_or] using clean
  have big : 2^(79*l) ≤ r:=by have h:=miss.1;simp only [mem_range,not_lt] at h;exact h
  have profile : shortcutSlope (depth l) (val p r)<2^(78*l):=by
    by_contra! no;exact miss.2 (mem_filter.mpr ⟨mem_range.mpr rb,no⟩)
  let t:=r+2^(depth l)*n
  let S:=shortcutSlope (depth l) (val p t)
  have affine : val p t=val p r+2^(depth l)*(p.slope*n):=by dsimp [WalletPairedWords.val,t];ring
  have same : S=shortcutSlope (depth l) (val p r):=(congrArg (shortcutSlope (depth l)) affine).trans (WalletProfileSlopes.periodic ..)
  have base : 2^(79*l) ≤ t:=big.trans (Nat.le_add_right ..)
  have tp : 0<t:=(Nat.two_pow_pos _).trans_le base
  have size : val p t+2^(depth l) ≤ (p.base+p.slope+2^l)*t:=by
    have low:=Nat.le_mul_of_pos_right p.base tp
    have high:=Nat.mul_le_mul_left (2^l) base
    rw [←pow_add,show l+79*l=depth l by unfold depth;omega] at high
    dsimp only [WalletPairedWords.val];rw [Nat.add_mul,Nat.add_mul];omega
  have price:=WalletEntropyMoment.centered (depth l) (val p t)
  have lower:=(Nat.mul_le_mul_left (2^(depth l)) (Nat.le_succ _)).trans price
  have cap : S*2^(2*l) ≤ 2^(depth l):=by rw [same,splitpow,Nat.mul_comm];exact Nat.mul_le_mul_left _ profile.le
  have sp : 0<S:=by have h:=WalletProfileSlopes.one_or_three (depth l) (val p t);dsimp only [S];omega
  exact budget large size lower cap sp tp
#print axioms count
#print axioms all_cash
end CollatzConjecture.WalletAffineCashCount
