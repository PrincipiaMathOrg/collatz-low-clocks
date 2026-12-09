import Collatz.Ledger.CycleRealization
import Collatz.Ledger.BasinDensityBridge
import Collatz.Community.Ledger.PeriodicStateConvergence

/-!
# Lower-height bounds for integral cycle words

A bad positive orbit stays above any proved finite convergence range. Multiplying
the affine odd-step inequalities then bounds a closed word's multiplier.
The exact certificates below cover lengths through 146 when the range is 4096.
The finite convergence premise is explicit; no unbounded-cycle claim is made.
-/

namespace CollatzConjecture.CycleHeightGap

def LowConverges (B : ℕ) : Prop :=
  ∀ n : ℕ,0<n → n≤B → ReachesOne n

theorem bad_start_gt {B x : ℕ} (hlow : LowConverges B)
    (hx : 0<x) (hbad : ¬ReachesOne x) : B<x := by
  by_contra! hle
  exact hbad (hlow x hx hle)

theorem affineWord_scaled_bound {B : ℕ} (hlow : LowConverges B)
    {w : List ℕ} {x z : ℕ} (h : AffineWord w x z)
    (hpos : ∀ a∈w,0<a) (hx : 0<x) (hbad : ¬ReachesOne x) :
    B^w.length*2^w.sum*z ≤ (3*B+1)^w.length*x := by
  induction h with
  | nil x => simp
  | @cons a w x y z hstep htail ih =>
    have ha : 0<a := hpos a (by simp)
    have htpos : ∀ b∈w,0<b := fun b hb => hpos b (List.mem_cons_of_mem a hb)
    have hy : 0<y := by
      by_contra! hy
      have he : y=0 := by omega
      simp [he] at hstep
    have hpath : collatzStep^[1+a] x=y := by
      have hsingle : AffineWord [a] x y := AffineWord.cons hstep (AffineWord.nil y)
      exact iterate_of_affineWord hsingle (by simpa)
    have hybad : ¬ReachesOne y := by
      intro hyone
      apply hbad
      apply (reachesOne_iff_iterate (1+a) x).mp
      rwa [hpath]
    have hB : B≤x := (bad_start_gt hlow hx hbad).le
    have hi := ih htpos hy hybad
    simp only [List.length_cons,List.sum_cons]
    calc
      _ = (B*2^a)*(B^w.length*2^w.sum*z) := by rw [pow_succ,pow_add];ring
      _ ≤ (B*2^a)*((3*B+1)^w.length*y) := Nat.mul_le_mul_left _ hi
      _ = (3*B+1)^w.length*(B*(2^a*y)) := by ring
      _ = (3*B+1)^w.length*(B*(3*x+1)) := by rw [hstep]
      _ ≤ (3*B+1)^w.length*((3*B+1)*x) :=
        Nat.mul_le_mul_left _ (by nlinarith)
      _ = _ := by rw [pow_succ];ring

theorem closed_affine_multiplier_bound {B : ℕ} (hlow : LowConverges B)
    {w : List ℕ} {x : ℕ} (h : AffineWord w x x)
    (hpos : ∀ a∈w,0<a) (hx : 0<x) (hbad : ¬ReachesOne x) :
    B^w.length*2^w.sum ≤ (3*B+1)^w.length := by
  have hb := affineWord_scaled_bound hlow h hpos hx hbad
  by_contra! hlt
  have hstrict : (3*B+1)^w.length*x < (B^w.length*2^w.sum)*x := by
    simpa only [mul_comm] using Nat.mul_lt_mul_of_pos_left hlt hx
  exact (not_lt_of_ge hb) hstrict

def firstSum (k : ℕ) : ℕ := Nat.log2 (3^k)+1

theorem firstSum_le_of_denominator_positive {len sumExp : ℕ}
    (hd : (3 : ℕ) ^ len < 2 ^ sumExp) : firstSum len ≤ sumExp := by
  have hlog : Nat.log2 (3 ^ len) < sumExp := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.log_lt_iff_lt_pow (by decide) (by positivity)).mpr hd
  dsimp [firstSum]
  omega

def gapCheck (B K : ℕ) : Bool :=
  (List.range K).all fun j =>
    decide ((3*B+1)^(j+1)<B^(j+1)*2^(firstSum (j+1)))

theorem gapCheck_spec (B K : ℕ) :
    gapCheck B K=true ↔ ∀ k : ℕ,0<k → k≤K →
      (3*B+1)^k<B^k*2^(firstSum k) := by
  simp only [gapCheck,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · intro h k hk hK
    have he : k-1+1=k := by omega
    simpa only [he] using h (k-1) (by omega)
  · intro h j hj
    exact h (j+1) (by omega) (by omega)

theorem cycleValue_reachesOne_of_gap {B : ℕ} (hlow : LowConverges B)
    (w : List ℕ) (hpos : ∀ a∈w,0<a) (hd : 0<cycleDenominator w)
    (hi : (cycleRoot w).den=1)
    (hgap : (3*B+1)^w.length<B^w.length*2^w.sum) :
    ReachesOne (cycleValue w) := by
  by_contra hbad
  have hbound := closed_affine_multiplier_bound hlow
    (affineWord_of_integral_root hd hi) hpos (cycleValue_pos hd hi) hbad
  exact (not_lt_of_ge hbound) hgap

theorem cycleValue_reachesOne_of_gapCheck {B K : ℕ} (hlow : LowConverges B)
    (hc : gapCheck B K=true) (w : List ℕ) (hlen : w.length≤K)
    (hpos : ∀ a∈w,0<a) (hd : 0<cycleDenominator w)
    (hi : (cycleRoot w).den=1) : ReachesOne (cycleValue w) := by
  have hnonempty : w≠[] := by
    rintro rfl
    simp [cycleDenominator] at hd
  have hk : 0<w.length := List.length_pos_iff.mpr hnonempty
  have hp : (3 : ℕ)^w.length<2^w.sum := by exact_mod_cast (sub_pos.mp hd)
  have hs := firstSum_le_of_denominator_positive hp
  apply cycleValue_reachesOne_of_gap hlow w hpos hd hi
  exact ((gapCheck_spec B K).mp hc w.length hk hlen).trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hs))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem gapCheck_4096_146 : gapCheck 4096 146=true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem gap_at_147_fails :
    ¬((3*4096+1 : ℕ)^147<4096^147*2^(firstSum 147)) := by decide

theorem cycleValue_reachesOne_length_le_146
    (hlow : LowConverges 4096) (w : List ℕ) (hlen : w.length≤146)
    (hpos : ∀ a∈w,0<a) (hd : 0<cycleDenominator w)
    (hi : (cycleRoot w).den=1) : ReachesOne (cycleValue w) :=
  cycleValue_reachesOne_of_gapCheck hlow gapCheck_4096_146 w hlen hpos hd hi

#print axioms affineWord_scaled_bound
#print axioms closed_affine_multiplier_bound
#print axioms firstSum_le_of_denominator_positive
#print axioms gapCheck_4096_146
#print axioms gap_at_147_fails
#print axioms cycleValue_reachesOne_length_le_146


/-- A certified multiplier gap forces the actual integral root to be one. -/
theorem root_eq_one_of_gapCheck {B K : ℕ} (hlow : LowConverges B)
    (hc : gapCheck B K = true) (w : List ℕ) (hlen : w.length ≤ K)
    (hpos : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) : cycleRoot w = 1 :=
  PeriodicStateConvergence.cycleRoot_eq_one_of_reachesOne_cycleValue hpos hd hi
    (cycleValue_reachesOne_of_gapCheck hlow hc w hlen hpos hd hi)

/-- The finite interval premise stays explicit in this reusable core theorem. -/
theorem root_length_le_146_of_low (hlow : LowConverges 4096)
    (w : List ℕ) (hlen : w.length ≤ 146) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) :
    cycleRoot w = 1 :=
  root_eq_one_of_gapCheck hlow gapCheck_4096_146 w hlen hpos hd hi

theorem integral_exclusion_of_length_ge_147_of_low (hlow : LowConverges 4096)
    (hlong : ∀ w : List ℕ, 147 ≤ w.length → (∀ a ∈ w, 0 < a) →
      w.length < w.sum → w.sum < 2 * w.length →
      0 < cycleDenominator w → (cycleRoot w).den = 1 → cycleRoot w = 1) :
    IntegralCycleWordExclusion := by
  intro w _ hpos hd hi
  by_cases hshort : w.length ≤ 146
  · exact root_length_le_146_of_low hlow w hshort hpos hd hi
  · by_contra hroot
    obtain ⟨hlo, hhi⟩ := cycleWord_sum_range_of_nontrivial_integral_root hd hi hroot
    exact hroot (hlong w (by omega) hpos hlo hhi hd hi)

#print axioms root_eq_one_of_gapCheck
#print axioms root_length_le_146_of_low
#print axioms integral_exclusion_of_length_ge_147_of_low

end CollatzConjecture.CycleHeightGap
