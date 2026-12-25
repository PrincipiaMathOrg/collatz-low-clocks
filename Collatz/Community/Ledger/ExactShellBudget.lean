import Collatz.Community.Ledger.MomentTailDigits
import Collatz.Community.Ledger.TiltedVisitSeries

/-! Integer shell sums with a proved infinite tail. Costs share the
denominator 3*2^N. Each finite sum is checked by the kernel. -/
namespace CollatzConjecture.ExactShellBudget
open Finset VisitShellCompression AllLengthMerger MomentTailDigits
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

def slots (b : ℕ) : ℕ :=
  let t := b*306/485
  if 3^t ≤ 2^b then 2*tail b t + (b+1) else 2*2^(b+1) + (b+1)

def units (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => slots b * 2^(d+1) + units (b+1) d

theorem slot_bound (b : ℕ) : cost b ≤ (slots b : ℝ)/(3*2^b) := by
  unfold cost
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h : 2*(high (b+1)).card+(b+1) ≤ slots b := by
    unfold slots
    dsimp only
    split_ifs with ht
    · have he := shell b _ ht
      omega
    · have he : (high (b+1)).card ≤ 2^(b+1) :=
        (card_filter_le _ _).trans_eq (card_range _)
      omega
  exact_mod_cast h

theorem finite_budget (b d R : ℕ) (hr : R ≤ d) :
    (∑ t ∈ range R, cost (b+t)) ≤ (units b d : ℝ)/(3*2^(b+d)) := by
  induction d generalizing b R with
  | zero =>
    rw [show R = 0 by omega,sum_range_zero]
    positivity
  | succ d ih =>
    cases R with
    | zero => rw [sum_range_zero]; positivity
    | succ R =>
      rw [sum_range_succ', add_zero,
        show (∑ t ∈ range R, cost (b+(t+1))) = ∑ t ∈ range R, cost (b+1+t) from by
          apply sum_congr rfl
          intro t _
          rw [show b+(t+1)=b+1+t by omega]]
      apply le_trans (add_le_add (ih (b+1) R (by omega)) (slot_bound b))
      rw [units,show b+1+d=b+(d+1) by omega]
      push_cast
      rw [pow_add]
      apply le_of_eq
      field_simp
      ring

theorem complete {b d q : ℕ} (hn : b+d=192)
    (hc : 10000*units b d ≤ q*(3*2^192)) (R : ℕ) :
    (∑ t ∈ range R, cost (b+t)) ≤ ((q:ℝ)+164)/10000 := by
  have head (k : ℕ) (hk : k ≤ d) : (∑ t ∈ range k, cost (b+t)) ≤ (q:ℝ)/10000 := by
    apply (finite_budget b d k hk).trans
    rw [hn,div_le_div_iff₀ (by positivity) (by norm_num),mul_comm _ (10000:ℝ)]
    exact_mod_cast hc
  rcases le_total R d with h|h
  · linarith only [head R h]
  have rest : (∑ t ∈ range (R-d), cost (192+t)) ≤ (164:ℝ)/10000 := by
    apply (TiltedVisitSeries.top_series (B:=192) (by decide) _).trans
    norm_num [DyadicGainBudget.r]
  have eq : (∑ t ∈ range (R-d), cost (b+(d+t))) =
      ∑ t ∈ range (R-d), cost (192+t) := by
    apply sum_congr rfl
    intro t _
    rw [←Nat.add_assoc,hn]
  conv_lhs => rw [show R = d+(R-d) by omega,sum_range_add,eq]
  linarith only [head d le_rfl,rest]

theorem bound69 (R : ℕ) :
    (∑ t ∈ range R, cost (69+t)) ≤ ((7031:ℝ)+164)/10000 :=
  complete (d:=123) (by decide) (by decide +kernel) R

theorem bound64 (R : ℕ) :
    (∑ t ∈ range R, cost (64+t)) ≤ ((8521:ℝ)+164)/10000 :=
  complete (d:=128) (by decide) (by decide +kernel) R

theorem bound58 (R : ℕ) :
    (∑ t ∈ range R, cost (58+t)) ≤ ((10856:ℝ)+164)/10000 :=
  complete (d:=134) (by decide) (by decide +kernel) R

theorem bound49 (R : ℕ) :
    (∑ t ∈ range R, cost (49+t)) ≤ ((15821:ℝ)+164)/10000 :=
  complete (d:=143) (by decide) (by decide +kernel) R

theorem bound36 (R : ℕ) :
    (∑ t ∈ range R, cost (36+t)) ≤ ((27175:ℝ)+164)/10000 :=
  complete (d:=156) (by decide) (by decide +kernel) R

theorem bound20 (R : ℕ) :
    (∑ t ∈ range R, cost (20+t)) ≤ ((54062:ℝ)+164)/10000 :=
  complete (d:=172) (by decide) (by decide +kernel) R

theorem bound12 (R : ℕ) :
    (∑ t ∈ range R, cost (12+t)) ≤ ((79034:ℝ)+164)/10000 :=
  complete (d:=180) (by decide) (by decide +kernel) R

theorem bound6 (R : ℕ) :
    (∑ t ∈ range R, cost (6+t)) ≤ ((108589:ℝ)+164)/10000 :=
  complete (d:=186) (by decide) (by decide +kernel) R

theorem bound3 (R : ℕ) :
    (∑ t ∈ range R, cost (3+t)) ≤ ((132339:ℝ)+164)/10000 :=
  complete (d:=189) (by decide) (by decide +kernel) R

theorem bound1 (R : ℕ) :
    (∑ t ∈ range R, cost (1+t)) ≤ ((154839:ℝ)+164)/10000 :=
  complete (d:=191) (by decide) (by decide +kernel) R

theorem bound0 (R : ℕ) :
    (∑ t ∈ range R, cost (0+t)) ≤ ((164839:ℝ)+164)/10000 :=
  complete (d:=192) (by decide) (by decide +kernel) R

#print axioms complete
#print axioms bound69
#print axioms bound36
#print axioms bound0
end CollatzConjecture.ExactShellBudget
