/-!
Sharper wallet: Free segment label cost `K / 152`
(part `lean-62c568bfe7d7`, triage classification `n-0b16f3c3b0`,
asked by tcejvan19).

Arithmetic core only.  For the segment `c = 10 + 288 * k`:

* residues `c % 288 = 10`, `c % 9 = 1`, and
  `c % 576 ∈ {10, 298}` (the mod-576 check behind the Free segment);
* the multiplier identity
  `(2097152000 * 152 * weight5) / 152 = 2097152000 * weight5`,
  so a rank/weight formula `W c = (multiplier / 152) * c` becomes
  `W c = 2097152000 * weight5 * c` exactly;
* `K = 152 * K'` for
  `K' = 953032929932501784259960242176000`, and, conditionally on
  `weight5 = 454441513983012096528988`,
  `K' = 2097152000 * weight5`;
* the factor `152` is between `(4/3)^17` and `(4/3)^18`, i.e. it
  saves between 17 and 18 `(3/4)`-shrinkage pairs;
* an explicit-hypothesis consumer: a wallet statement for segment
  labels with budget `K' * n ≤ W B` gives `P n ↔ P 1`.

Explicit remaining inputs, not proved here: tier 5 / `Free` /
`rank = weight5 * c` for the segment and the wallet finite-segment
form at the landed `EvenCoverActualParent` definitions (its
`target5` is private), the invariant `P` and
`TriplingAgreementBelowWith W P B` hypotheses, and the identification
of `weight5` with the literal above.  Those enter only through the
explicit hypotheses below.  This file alone pays no buyer and
discharges no callback.
-/

namespace SharperWalletFreeSegment

/-- The Free segment label. -/
def segment (k : Nat) : Nat := 10 + 288 * k

/-- The sharper label-cost constant `K' = K / 152`. -/
def kPrime : Nat := 953032929932501784259960242176000

/-- The original label-cost constant `K = 152 * K'`. -/
def kFull : Nat := 152 * kPrime

theorem segment_pos (k : Nat) : 0 < segment k := by
  unfold segment; omega

theorem segment_mod288 (k : Nat) : segment k % 288 = 10 := by
  unfold segment; omega

theorem segment_mod9 (k : Nat) : segment k % 9 = 1 := by
  unfold segment; omega

/-- The mod-576 check: the segment meets exactly the two classes
`10` and `298` modulo `576`, according to the parity of `k`. -/
theorem segment_mod576 (k : Nat) :
    segment k % 576 = 10 ∨ segment k % 576 = 298 := by
  unfold segment
  have h : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases h with h | h <;> omega

theorem segment_mod576_even {k : Nat} (hk : k % 2 = 0) :
    segment k % 576 = 10 := by
  unfold segment; omega

theorem segment_mod576_odd {k : Nat} (hk : k % 2 = 1) :
    segment k % 576 = 298 := by
  unfold segment; omega

/-- Dividing the multiplier by `152` is exact. -/
theorem multiplier_div152 (weight5 : Nat) :
    (2097152000 * 152 * weight5) / 152 = 2097152000 * weight5 := by
  rw [Nat.mul_comm 2097152000 152, Nat.mul_assoc,
    Nat.mul_div_cancel_left _ (by decide : 0 < 152)]

/-- If the weight of a segment label is `(multiplier / 152) * c`
with `multiplier = 2097152000 * 152 * weight5`, then it is exactly
`2097152000 * weight5 * c`: no rounding is lost in the division. -/
theorem weight_eq_of_multiplier {W : Nat → Nat} {weight5 k : Nat}
    (hW : W (segment k) =
      ((2097152000 * 152 * weight5) / 152) * segment k) :
    W (segment k) = 2097152000 * weight5 * segment k := by
  rw [multiplier_div152] at hW
  exact hW

theorem kFull_eq : kFull = 144861005349740271207513956810752000 := by
  decide

theorem kFull_div152 : kFull / 152 = kPrime := by
  unfold kFull
  exact Nat.mul_div_cancel_left _ (by decide : 0 < 152)

/-- Conditional identification of `K'` with
`2097152000 * weight5`, at the literal value of `weight5` implied
by the part goal.  The identification itself is an explicit
hypothesis, not proved here. -/
theorem kPrime_eq_of_weight5 {weight5 : Nat}
    (h : weight5 = 454441513983012096528988) :
    kPrime = 2097152000 * weight5 := by
  rw [h]; decide

/-- The factor `152` saves between 17 and 18 `(3/4)`-shrinkage
pairs: `(4/3)^17 < 152 < (4/3)^18`, in integer form. -/
theorem shrinkage_pairs :
    4 ^ 17 < 152 * 3 ^ 17 ∧ 152 * 3 ^ 18 < 4 ^ 18 := by
  decide

/-- Explicit-hypothesis wallet consumer.  `hwallet` is the landed
wallet finite-segment statement for segment labels (with its
invariant/agreement hypotheses already discharged by the caller);
this lemma only instantiates it at `n = segment k` under the
sharper budget `K' * n ≤ W B`. -/
theorem p_segment_iff_p_one {P : Nat → Prop} {W : Nat → Nat}
    {B k : Nat}
    (hwallet : ∀ j : Nat, kPrime * segment j ≤ W B →
      (P (segment j) ↔ P 1))
    (hbudget : kPrime * segment k ≤ W B) :
    P (segment k) ↔ P 1 :=
  hwallet k hbudget

/-- The sharper budget is implied by the original one at the same
label, since `K' ≤ K`; the converse gain is the factor `152`
above. -/
theorem budget_of_full_budget {W : Nat → Nat} {B k : Nat}
    (h : kFull * segment k ≤ W B) :
    kPrime * segment k ≤ W B := by
  unfold kFull at h
  have hle : kPrime * segment k ≤ 152 * kPrime * segment k := by
    have hpos : 0 < segment k := segment_pos k
    have : kPrime * segment k ≤ 152 * (kPrime * segment k) :=
      Nat.le_mul_of_pos_left _ (by decide : 0 < 152)
    calc kPrime * segment k ≤ 152 * (kPrime * segment k) := this
      _ = 152 * kPrime * segment k := by
          rw [← Nat.mul_assoc]
  exact Nat.le_trans hle h

end SharperWalletFreeSegment
