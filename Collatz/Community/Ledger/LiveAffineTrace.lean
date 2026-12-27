import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A lower bound on merger time from a live affine slope

Each arm has its own arbitrary word in the two shortcut branches.
An affine arm represents the value a i + s i * x at time i.
Only the second slope has to stay above W. We retain its final
reciprocal slope in the stronger of the two merger inequalities.
-/
namespace CollatzConjecture.LiveAffineTrace

def Branch (a s b t : ℚ) : Prop :=
  (b = a/2 ∧ t = s/2) ∨ (b = (3*a+1)/2 ∧ t = 3*s/2)

/-- Only entries through n and transitions before n are used. -/
structure Trace (n : ℕ) (a s : ℕ → ℚ) : Prop where
  pos : ∀ i ≤ n, 0 < s i
  step : ∀ i < n, Branch (a i) (s i) (a (i+1)) (s (i+1))

def cost (W a s : ℚ) := 5*W*(a/s) + 2*W/s

theorem branch_mono {a s b t : ℚ} (hs : 0 < s) (h : Branch a s b t) :
    a/s ≤ b/t := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> field_simp <;> linarith

/-- The half step spends 2W/s, bounded using the *new* slope.
The odd step spends W/s, bounded using the *old* slope. -/
theorem branch_cost {W a s b t : ℚ} (hp : 0 < W)
    (lo : W ≤ s) (next : W ≤ t) (h : Branch a s b t) :
    cost W b t ≤ cost W a s + 1 := by
  have hs := hp.trans_le lo
  unfold cost
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> field_simp <;> linarith

variable {W : ℚ} {n : ℕ} {a s b t : ℕ → ℚ}

theorem monotone_ratio (h : Trace n a s) (i : ℕ) (hi : i ≤ n) :
    a 0/s 0 ≤ a i/s i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    have le := Nat.le_of_succ_le hi
    exact (ih le).trans (branch_mono (h.pos i le) (h.step i hi))

theorem cost_le (h : Trace n b t) (hp : 0 < W) (live : ∀ i ≤ n, W ≤ t i)
    (i : ℕ) (hi : i ≤ n) : cost W (b i) (t i) ≤ cost W (b 0) (t 0) + i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have le := Nat.le_of_succ_le hi
    have step := branch_cost hp (live i le) (live (i+1) hi) (h.step i hi)
    rw [Nat.cast_succ,←add_assoc]
    exact step.trans (add_le_add_left (ih le) 1)

/-- The terminal equality can be relaxed to a one-sided comparison. -/
theorem merger_with_terminal (hp : 0 < W) (ha : Trace n a s) (hb : Trace n b t)
    (live : ∀ i ≤ n, W ≤ t i) (meet : a n/s n ≤ b n/t n) :
    5*W*(a 0/s 0 - b 0/t 0) + 2*W/t n ≤ (n : ℚ) + 2*W/t 0 := by
  have gain := mul_le_mul_of_nonneg_left
    ((monotone_ratio ha n le_rfl).trans meet) (show 0 ≤ 5*W by positivity)
  have upper := cost_le hb hp live n le_rfl
  unfold cost at upper
  linarith only [gain,upper]

theorem merger_bound (hp : 0 < W) (ha : Trace n a s) (hb : Trace n b t)
    (live : ∀ i ≤ n, W ≤ t i) (meet : a n/s n = b n/t n) :
    5*W*(a 0/s 0 - b 0/t 0) ≤ (n : ℚ) + 2*W/t 0 := by
  have tail : 0 < 2*W/t n := div_pos (by positivity) (hb.pos n le_rfl)
  exact (le_add_of_nonneg_right tail.le).trans (merger_with_terminal hp ha hb live meet.le)

/-- For two arms starting with slope one and ending with the same
positive slope and value, the diameter is strictly below (n+2)/5. -/
theorem prefix_width (ha : Trace n a s) (hb : Trace n b t)
    (sa : s 0 = 1) (tb : t 0 = 1) (live : ∀ i ≤ n, 1 ≤ t i)
    (endA : a n = b n) (endS : s n = t n) :
    5 * (a 0 - b 0) < (n : ℚ) + 2 := by
  have r := merger_with_terminal (W:=1) (by decide) ha hb live
    (by rw [endA,endS])
  rw [sa,tb] at r
  have p : 0 < 2*1/t n := div_pos (by positivity) (hb.pos n le_rfl)
  linarith

#print axioms merger_with_terminal
#print axioms merger_bound
#print axioms prefix_width
end CollatzConjecture.LiveAffineTrace
