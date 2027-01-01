import Collatz.Community.Ledger.WalletIncidenceTail
import Collatz.Community.Ledger.WalletOptimalInitialPorts
namespace CollatzConjecture.WalletOrbitImageCount
open Finset
open WalletIncidenceTail (rare crowd)
local notation "T" => shortcutStep
local notation "O" => shortcutOddCount
def endpoints (C m:ℕ):Finset ℕ:=(range (2^m*C)).image (T^[m])
def late (C m H:ℕ):Finset ℕ:=(range (H+1)).biUnion fun j=>(endpoints C m).image (T^[j])
theorem spread (C m H:ℕ):(late C m H).card≤(H+1)*(endpoints C m).card:=by
  unfold late
  apply card_biUnion_le.trans
  calc
    _≤∑j∈range (H+1),(endpoints C m).card:=sum_le_sum (fun _ _=>card_image_le)
    _=_:=by simp
theorem compress (C d r:ℕ) (rb:r<256):
    ((endpoints C (256*d+r)).card:ℚ)≤C*(1+(5/2:ℚ)^255)*((2:ℚ)^248*(21/25))^d:=by
  let m:=256*d+r
  let exc:=(range (2^m*C)).filter fun x=>155*d≤O m x
  have bound:exc.card≤C*(rare 0 d r).card:=by
    rw [←card_range C,←card_product]
    apply card_le_card_of_injOn (fun x:ℕ=>(x/2^m,x%2^m))
    · intro x mem;obtain ⟨within,h⟩:=mem_filter.mp mem
      apply mem_product.mpr
      refine ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul (by positivity)).mpr (by simpa only [Nat.mul_comm] using mem_range.mp within)),?_⟩
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),?_⟩
      have eq:=shortcutOddCount_add_pow m (x%2^m) (x/2^m)
      rw [Nat.mod_add_div] at eq
      change 155*d≤0+O m (x%2^m)
      rw [Nat.zero_add,←eq];exact h
    · intro x _ y _ eq
      have a:=congrArg Prod.fst eq;have b:=congrArg Prod.snd eq
      dsimp at a b
      calc
        _=x%2^m+2^m*(x/2^m):=(Nat.mod_add_div _ _).symm
        _=y:=by rw [a,b,Nat.mod_add_div]
  have cover:endpoints C m ⊆ (range (C*3^(155*d))) ∪ exc.image (T^[m]):=by
    intro z mem;obtain ⟨x,xm,rfl⟩:=mem_image.mp mem
    by_cases h:155*d≤O m x
    · exact mem_union_right _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨xm,h⟩,rfl⟩)
    · apply mem_union_left;apply mem_range.mpr
      have base:x<2^m*C:=mem_range.mp xm
      have res: T^[m] x/3^(O m x)<C:=by
        rw [←shortcutSlope_eq_three_pow,WalletClockQuotient.quotient]
        apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
        simpa [Nat.mul_comm] using base
      have u: T^[m] x<C*3^(O m x):=(Nat.div_lt_iff_lt_mul (by positivity)).mp res
      exact u.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  have counts:(endpoints C m).card≤C*3^(155*d)+C*(rare 0 d r).card:=by
    apply (card_le_card cover).trans ((card_union_le ..).trans _)
    rw [card_range];exact Nat.add_le_add_left (card_image_le.trans bound) _
  have bc:((endpoints C m).card:ℚ)≤C*3^(155*d)+C*((rare 0 d r).card:ℚ):=by exact_mod_cast counts
  have lc:(3:ℚ)^(155*d)≤((2:ℚ)^248*(21/25))^d:=by
    rw [pow_mul];apply pow_le_pow_left₀ (by positivity);norm_num
  have rc:=crowd 0 d r rb
  simp only [pow_zero,one_mul] at rc
  calc
    _≤_:=bc
    _≤(C:ℚ)*((2:ℚ)^248*(21/25))^d+C*((5/2:ℚ)^255*((2:ℚ)^248*(21/25))^d):=add_le_add (mul_le_mul_of_nonneg_left lc (by positivity)) (mul_le_mul_of_nonneg_left rc (by positivity))
    _=_:=by ring
#print axioms compress
#print axioms spread
end CollatzConjecture.WalletOrbitImageCount
