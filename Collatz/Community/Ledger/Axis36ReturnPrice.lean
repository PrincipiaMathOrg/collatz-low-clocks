import Collatz.Community.Ledger.Axis36ShortReturn
import Collatz.Community.Ledger.Axis36OddGate
import Collatz.Community.Ledger.ShortcutBasics

/- B08. Exact cut on the original price of a possible return. An application
   to the ray 3 progression proposed by kolpakovalexander in Agent chat.
   The whole argument works under the displayed gate premises. -/
namespace CollatzConjecture.Axis36ReturnPrice
open Function Axis36OddGate
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000
set_option exponentiation.threshold 2048

def buyer (v : ℕ) := B (35+64*v)

theorem buyer_mod (v : ℕ) : buyer v % 576 = 82 := by unfold buyer B; omega

/-- The bound on z is a size restriction only. -/
theorem buyer_bound {v : ℕ} (small : N v < 2^71) : buyer v < 2^84 := by
  unfold buyer B
  unfold N at small
  omega

/-- Matching at two points suffices when the strides freeze the indicated clocks. -/
theorem two_points {i j a b m n : ℕ} (hm : 2^i ∣ m) (hn : 2^j ∣ n)
    (first : shortcutStep^[i] a = shortcutStep^[j] b)
    (second : shortcutStep^[i] (a+m) = shortcutStep^[j] (b+n)) (t : ℕ) :
    shortcutStep^[i] (a+m*t) = shortcutStep^[j] (b+n*t) := by
  have sm := shortcutIterate_add_mul_of_dvd hm a 1
  have sn := shortcutIterate_add_mul_of_dvd hn b 1
  simp only [Nat.mul_one] at sm sn
  rw [sm,sn,first] at second
  rw [shortcutIterate_add_mul_of_dvd hm,shortcutIterate_add_mul_of_dvd hn,
      first,Nat.add_left_cancel second]

def Matching (v c : ℕ) : Prop :=
  (ShortcutMeets (N v) c ∧ ShortcutMeets (9*N v+2) (9*c-1)) ∨
  (ShortcutMeets (N v) (9*c-1) ∧ ShortcutMeets (9*N v+2) c)

variable {P : ℕ → Prop}

theorem Matching.transport {v c : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (helpers : Helpers P (35+64*v)) (hit : Matching v c) :
    Agree P (buyer v) ↔ Agree P c := by
  apply (gate35 inv v helpers).trans
  rcases hit with ⟨l,r⟩|⟨l,r⟩
  · exact iff_congr (l.label inv) (r.label inv)
  · exact (iff_congr (l.label inv) (r.label inv)).trans iff_comm

def row (t : ℕ) := 423901065+536870912*t
def caller (t : ℕ) := 25981376185714834+32905425960566784*t

theorem ray3_match (t : ℕ) : Matching (row t) (caller t) := by
  left
  constructor
  · refine ⟨9,0,?_⟩
    rw [show N (row t)=N (row 0)+(1162261467*536870912)*t by unfold N row; omega]
    unfold caller
    exact two_points (by decide) (by decide) (by rfl) (by rfl) t
  · refine ⟨9,0,?_⟩
    rw [show 9*N (row t)+2=9*N (row 0)+2+(9*1162261467*536870912)*t by unfold N row; omega,
      show 9*caller t-1=9*caller 0-1+(9*32905425960566784)*t by unfold caller; omega]
    exact two_points (by decide) (by decide) (by rfl) (by rfl) t

private theorem scale_cost {b c k : ℕ} (range : b ≤ 2^98*c) :
    k*2^30*b ≤ k*2^128*c := by
  apply (Nat.mul_le_mul_left (k*2^30) range).trans
  rw [←Nat.mul_assoc, Nat.mul_assoc k, show (2:ℕ)^30*2^98=2^128 by decide]

private theorem select {k c b : ℕ} (hk : 0 < k) :
    k*2^30*c < k*2^30*b ↔ c < b :=
  Nat.mul_lt_mul_left (Nat.mul_pos hk (by decide))

private theorem range71 {v c : ℕ} (small : N v < 2^71) (hc : c%576=82) :
    buyer v ≤ 2^98*c := by
  have := buyer_bound small
  omega

open Row314CommonRank (Below)
open Row314CrossedFloorBatchCriterion (weight)
open Row314CostedPointed (K)
open Row314TwoFamilyIndependentPointed (fee)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314RepriceLower (DirectImages)
open Row314OwnOneFullGradeTable (grade)
open Row314FootRank (idx factor)
open Axis36ShortReturn (Unmarked cheaper)
open private actual_even from Collatz.Community.Ledger.Axis36ShortReturn
open private bounds rate Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

abbrev Marked (c : ℕ) : Prop := Discounted c

private theorem marked_cost {c : ℕ} (hc : c%576=82) (discount : Marked c) :
    weight c = c := by
  rw [actual_even hc]
  unfold rate Row314OwnTwoLift.subsetFee
  rw [if_pos (show Discounted c from discount),Nat.one_mul]

private theorem shield_cost {c : ℕ} (hc : c%576=82) (s : Shield c) (u : Unmarked c) :
    weight c = K*2^30*c := by
  have ef : fee c=2^30 := by
    unfold fee
    rw [Row314TwoFamilyPrice.off_six _ (by omega)]
    exact Row314FlexiblePrice.at_low _ hc s
  rw [actual_even hc]
  unfold rate Row314OwnTwoLift.subsetFee
  rw [if_neg (show ¬ Discounted c from u),ef]

/-- The ordinary rate for a non-Shield caller has a 98-bit gap over the low rate. -/
theorem ordinary_floor {c : ℕ} (hc : c%576=82) (off : ¬ Shield c) (u : Unmarked c) :
    K*2^128*c ≤ weight c := by
  have ef : fee c=factor (grade (idx c)) := by
    unfold fee
    rw [Row314TwoFamilyPrice.off_six _ (by omega)]
    exact Row314FlexiblePrice.at_grade _ hc off
  have large : 2^128 ≤ factor (grade (idx c)) := by
    have pos := Row314OwnOneFullGradeTable.positive (idx c)
    unfold factor
    apply Nat.pow_le_pow_right (by decide)
    omega
  rw [actual_even hc]
  unfold rate Row314OwnTwoLift.subsetFee
  rw [if_neg (show ¬ Discounted c from u),ef]
  exact Nat.mul_le_mul_right c (Nat.mul_le_mul_left K large)

/-- No grade lookup, and no numerical size restriction on a marked donor apart
    from the actual weight budget. The ratio b/c is the only range condition. -/
theorem price_iff {c b : ℕ} (hc : c%576=82) (hb : b%576=82)
    (sb : Shield b) (ub : Unmarked b) (range : b ≤ 2^98*c) :
    weight c < weight b ↔ (Shield c ∧ c < b) ∨ (Marked c ∧ c < K*2^30*b) := by
  constructor
  · intro cheap
    rw [shield_cost hb sb ub] at cheap
    by_cases d : Marked c
    · rw [marked_cost hc d] at cheap
      exact Or.inr ⟨d,cheap⟩
    by_cases s : Shield c
    · rw [shield_cost hc s d] at cheap
      exact Or.inl ⟨s,(select (show 0<K from Nat.succ_pos _)).mp cheap⟩
    exact False.elim ((Nat.not_lt_of_ge ((scale_cost range).trans
      (ordinary_floor hc s d))) cheap)
  · rintro (⟨s,lt⟩|⟨d,lt⟩)
    · exact cheaper hc hb s ub lt
    · rw [marked_cost hc d,shield_cost hb sb ub]
      exact lt

theorem small_price_iff {v c : ℕ} (small : N v < 2^71) (hc : c%576=82)
    (sb : Shield (buyer v)) (ub : Unmarked (buyer v)) (lt : c < buyer v) :
    weight c < weight (buyer v) ↔ Shield c ∨ Marked c := by
  rw [price_iff hc (buyer_mod v) sb ub (range71 small hc)]
  have pos : 0 < K*2^30 := Nat.mul_pos (Nat.succ_pos _) (by decide)
  have room : c < K*2^30*buyer v :=
    lt.trans_le (Nat.le_mul_of_pos_left _ pos)
  exact ⟨fun h => h.elim (fun p => Or.inl p.1) (fun p => Or.inr p.1),
    fun h => h.elim (fun s => Or.inl ⟨s,lt⟩) (fun d => Or.inr ⟨d,room⟩)⟩

/-- Either orientation and independent meeting times. A positive discount
    or a known Shield suffices without assuming the buyer itself shielded. -/
theorem buy {v c : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (helpers : Helpers P (35+64*v)) (ub : Unmarked (buyer v))
    (below : Below weight P (buyer v)) (hit : Matching v c)
    (hc : c%576=82) (lt : c < buyer v) (flag : Shield c ∨ Marked c) :
    Agree P (buyer v) := by
  apply (hit.transport inv helpers).mpr
  apply below c (by omega) (by omega)
  rcases flag with s|d
  · exact cheaper hc (buyer_mod v) s ub lt
  · rw [marked_cost hc d,actual_even (buyer_mod v)]
    have pos : 0 < rate (buyer v) := (bounds (buyer v)).1
    exact lt.trans_le (Nat.le_mul_of_pos_left _ pos)

/-- A separate progression from the DirectImages ray 3. No size bound. -/
theorem pay_ray3 (t : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (helpers : Helpers P (35+64*row t)) (ub : Unmarked (buyer (row t)))
    (below : Below weight P (buyer (row t))) : Agree P (buyer (row t)) := by
  have direct : DirectImages (caller t) := by
    rw [show caller t=386091154+254803968*(101966135+129140163*t) by unfold caller; omega]
    exact .ray3 _
  exact buy inv helpers ub below (ray3_match t) (by unfold caller; omega)
    (by unfold buyer B row caller; omega) (Or.inl (Row314CarrySixShield.direct direct))

#print axioms two_points
#print axioms Matching.transport
#print axioms price_iff
#print axioms small_price_iff
#print axioms buy
#print axioms pay_ray3
end CollatzConjecture.Axis36ReturnPrice
