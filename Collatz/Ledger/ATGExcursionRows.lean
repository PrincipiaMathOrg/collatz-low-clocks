import Collatz.Ledger.ATGExcursionTail

/-!
# Exhaustion at every horizon from three finite integer bounds

The natural-number inputs below are estimates on the actual paired
first-crossing sets through date 512. The tails
and all consequences in this file are uniform in the final horizon.
-/

namespace CollatzConjecture.ATGExcursionRows
noncomputable section

open Finset ATGExcursionTree ATGExcursionEdges ATGExcursionTail

def numerator (k : Kind) (H : ℕ) : ℕ :=
  ∑ t ∈ range (H+1), 2^k.bits * 2^(H-t) * ∑ z ∈ liveSet k 23 t, charge t z

def upper : Kind → ℕ
  | .free => 12526632529147101939648994864371160536392074875322613412263147999364409253567217754906192951631257191768496108410523152263011324830167377633720420986584841
  | .even => 8995368800085099514151774770918400461587403192800234467398820099205047548582601768995114669487025837565568139218350810992910484568302302553388323564597460
  | .four => 7089538089776821132558984869721548582034011548359924314373143420679951134082819507903845576476394715775945544642484788046934276625384099382672227819807180

def unweighted : Kind → ℝ
  | .free => 937/1000
  | .even => 675/1000
  | .four => 537/1000

def FiniteBound (k : Kind) : Prop := numerator k 512 ≤ upper k

theorem prefix_le (k : Kind) (H : ℕ) {b : ℝ} (hb : 1 ≤ b) :
    (∑ t ∈ range (H+1), children k 23 b t) ≤ b^H * (numerator k H : ℝ) / 2^H := by
  have hp : 0 ≤ b := le_trans zero_le_one hb
  rw [le_div_iff₀ (by positivity), sum_mul, numerator, Nat.cast_sum, Finset.mul_sum]
  apply sum_le_sum
  intro t ht
  have ht' : t ≤ H := Nat.lt_succ_iff.mp (mem_range.mp ht)
  unfold children prefixMass
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum]
  calc
    _ = b^t * (2^k.bits * 2^(H-t) * ∑ z ∈ liveSet k 23 t, (charge t z : ℝ)) := by
      field_simp
      conv_lhs =>
        rw [show (2:ℝ)^H = 2^t * 2^(H-t) by rw [← pow_add, Nat.add_sub_of_le ht']]
      ring
    _ ≤ _ := by gcongr

def finalPrice (k : Kind) (b : ℝ) : ℝ :=
  b^512 * (upper k : ℝ)/2^512 + remainder k (29*b/30) 513

theorem row_le (k : Kind) (h : FiniteBound k) {b : ℝ} (hb : 1 ≤ b)
    (hr : 29*b/30 < 1) (n : ℕ) :
    (∑ t ∈ range n, children k 23 b t) ≤
      finalPrice k b := by
  unfold finalPrice
  have hp : 0 ≤ b := le_trans zero_le_one hb
  have hn : (∑ t ∈ range n, children k 23 b t) ≤
      ∑ t ∈ range (513+n), children k 23 b t := by
    apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    intro i _ _
    unfold children prefixMass
    positivity
  refine hn.trans ((children_tail (by decide : 1 ≤ 23) hp hr k 513 n).trans ?_)
  have hm : (numerator k 512 : ℝ) ≤ (upper k : ℝ) := by
    exact_mod_cast (show numerator k 512 ≤ upper k from h)
  exact add_le_add ((prefix_le k 512 hb).trans (by gcongr)) le_rfl

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 8192 in
theorem published_bounds (k : Kind) :
    finalPrice k 1 < unweighted k ∧
    finalPrice k beta < 99/100 := by
  cases k <;> norm_num [finalPrice, beta, remainder, Kind.bits, upper, unweighted]

set_option maxRecDepth 8192

theorem mean (k : Kind) (h : FiniteBound k) (n : ℕ) :
    (∑ t ∈ range n, children k 23 1 t) < unweighted k :=
  lt_of_le_of_lt (row_le k h (b := 1) le_rfl (by norm_num) n) (published_bounds k).1

theorem child_moment (k : Kind) (h : FiniteBound k) (n : ℕ) :
    (∑ t ∈ range n, children k 23 beta t) < 99/100 :=
  lt_of_le_of_lt (row_le k h (b := beta) (by norm_num [beta]) (by norm_num [beta]) n)
    (published_bounds k).2

end
end CollatzConjecture.ATGExcursionRows

#print axioms CollatzConjecture.ATGExcursionRows.prefix_le
#print axioms CollatzConjecture.ATGExcursionRows.row_le
#print axioms CollatzConjecture.ATGExcursionRows.published_bounds
#print axioms CollatzConjecture.ATGExcursionRows.mean
#print axioms CollatzConjecture.ATGExcursionRows.child_moment
