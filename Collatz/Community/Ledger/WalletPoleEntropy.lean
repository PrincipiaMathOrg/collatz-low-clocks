import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace CollatzConjecture.WalletPoleEntropy

/-- Negative rationals are recorded by their positive numerator over 3^p.
The integer boundary admits the entire necessary interval. -/
def nums : ℕ → ℕ → Finset ℕ
  | 0,m => (Finset.range (2^m)).image (fun u => u+1)
  | p+1,0 => {3^(p+1)}
  | p+1,m+1 => ((nums (p+1) m).image (fun u => 2*u)) ∪
      ((nums p (m+1)).image (fun u => 2*u+3^p))
termination_by p m => p+m

inductive Candidate : ℕ → ℕ → ℕ → Prop
  | integral {m n} (pos : 0<n) (cap : n≤2^m) : Candidate 0 m n
  | fixed (p m : ℕ) : Candidate p m (3^p)
  | even {p m n} (next : Candidate (p+1) m n) : Candidate (p+1) (m+1) (2*n)
  | odd {p m n} (next : Candidate p m n) : Candidate (p+1) m (2*n+3^p)

theorem no_even {p m n} (h : Candidate p m n) (zero : m=0) : n=3^p := by
  induction h with
  | integral pos cap => subst zero;simp_all;omega
  | fixed => rfl
  | even => omega
  | @odd p m n next ih => rw [ih zero,pow_succ];omega

private theorem fixed_mem (p m : ℕ) : 3^p ∈ nums p m := by
  induction p with
  | zero =>
    rw [nums]
    exact Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by positivity),by simp⟩
  | succ p ih =>
    cases m with
    | zero => simp [nums]
    | succ m =>
      rw [nums]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨3^p,ih,by rw [pow_succ];omega⟩)

theorem admitted {p m n} (h : Candidate p m n) : n∈nums p m := by
  induction h with
  | @integral m n pos cap =>
    rw [nums]
    exact Finset.mem_image.mpr ⟨n-1,Finset.mem_range.mpr (by omega),by omega⟩
  | fixed => exact fixed_mem _ _
  | even next ih =>
    rw [nums]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,ih,rfl⟩)
  | @odd p m n next ih =>
    cases m with
    | zero => rw [no_even next rfl,nums,Finset.mem_singleton,pow_succ];ring
    | succ m =>
      rw [nums]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,ih,rfl⟩)

private theorem step_card (p m : ℕ) :
    (nums (p+1) (m+1)).card ≤ (nums (p+1) m).card+(nums p (m+1)).card := by
  rw [nums]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

/-- A and B are the two inverse weights of a split, and the
integral leaves cost at most 2^m. -/
theorem count (a b : ℝ) (ha : 1≤a) (hb : 2≤b) (share : a+b=a*b) (p m : ℕ) :
    ((nums p m).card : ℝ) ≤ a^p*b^m := by
  induction p generalizing m with
  | zero =>
    rw [nums,pow_zero,one_mul]
    have lo : (((Finset.range (2^m)).image (fun u : ℕ=>u+1)).card:ℝ)≤(2:ℝ)^m := by
      exact_mod_cast Finset.card_image_le.trans (Finset.card_range (2^m)).le
    exact lo.trans (pow_le_pow_left₀ (by norm_num) hb m)
  | succ p ih =>
    induction m with
    | zero =>
      rw [nums,Finset.card_singleton,pow_zero,mul_one]
      exact_mod_cast one_le_pow₀ ha
    | succ m ih2 =>
      have lo : ((nums (p+1) (m+1)).card:ℝ)≤(nums (p+1) m).card+(nums p (m+1)).card := by
        exact_mod_cast step_card p m
      calc
        _ ≤ _ := lo
        _ ≤ a^(p+1)*b^m + a^p*b^(m+1) := add_le_add ih2 (ih _)
        _ = a^p*b^m*(a+b) := by ring
        _ = a^(p+1)*b^(m+1) := by rw [share];ring

theorem rational_weights (p m : ℕ) : ((nums p m).card:ℝ)≤(8/5:ℝ)^p*(8/3:ℝ)^m :=
  count _ _ (by norm_num) (by norm_num) (by norm_num) p m
#print axioms admitted
#print axioms count
end CollatzConjecture.WalletPoleEntropy
