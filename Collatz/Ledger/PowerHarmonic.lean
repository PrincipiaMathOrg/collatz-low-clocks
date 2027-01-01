import Collatz.Ledger.PowerBoundaryInject

/-!
# Summable exceptional sets under affine maps

A positive slope makes each affine call injective in its free
parameter. Images and inverse images of summable sets are summable.
We include index zero by using a shifted denominator internally.
-/
namespace CollatzConjecture.PowerHarmonic
open PowerBoundaryQuartet (mark)
open PowerBoundaryReciprocal (reciprocal positive)
open ThreeHeightSixGateCertificates (Form value)
open scoped Classical
noncomputable section
set_option maxRecDepth 55000
set_option maxHeartbeats 48000000

def term (p : ℕ → Prop) (i : ℕ) : ℝ := (mark (p i):ℝ) / ((i:ℝ)+1)
def Thin (p : ℕ → Prop) := Summable (term p)
def Image (f : Form) (p : ℕ → Prop) (x : ℕ) := ∃ n, x=value f n ∧ p n

variable {p q : ℕ → Prop} {f : Form}

theorem nn (p : ℕ → Prop) (i : ℕ) : 0 ≤ term p i := by
  unfold term
  positivity

theorem yes {n : ℕ} (h : p n) : term p n=1/((n:ℝ)+1) := by
  simp [term,mark,h]

theorem no {n : ℕ} (h : ¬p n) : term p n=0 := by
  simp [term,mark,h]

theorem Thin.mono (s : Thin p) (le : ∀ n, q n → p n) : Thin q := by
  apply Summable.of_nonneg_of_le (nn q) _ s
  intro i
  by_cases h : q i
  · rw [yes h,yes (le i h)]
  rw [no h]
  exact nn ..

theorem Thin.union (a : Thin p) (b : Thin q) : Thin (fun n => p n ∨ q n) := by
  apply Summable.of_nonneg_of_le (nn _) _ (Summable.add a b)
  intro i
  change term _ i ≤ term p i + term q i
  by_cases h : p i ∨ q i
  · rw [yes (p:=fun n => p n ∨ q n) h]
    rcases h with h|h
    · rw [←yes h]
      exact le_add_of_nonneg_right (nn ..)
    rw [←yes h]
    exact le_add_of_nonneg_left (nn ..)
  rw [no (p:=fun n => p n ∨ q n) h]
  exact add_nonneg (nn ..) (nn ..)

theorem Thin.zero (h : ∀ n, 0<n → ¬p n) : Thin p := by
  unfold Thin
  rw [←summable_nat_add_iff 1]
  have e : (fun i : ℕ => term p (i+1))=0 := by
    funext n
    exact no (h _ (by omega))
  rw [e]
  exact summable_zero

theorem coeff (h : 0<f.slope) : Function.Injective (value f) := by
  intro i j e
  exact Nat.eq_of_mul_eq_mul_left h (Nat.add_left_cancel e)

theorem grows (h : 0<f.slope) (n : ℕ) : n ≤ value f n :=
  (Nat.le_mul_of_pos_left n h).trans (Nat.le_add_left ..)

theorem Thin.pull (s : Thin p) (h : 0<f.slope) : Thin (fun i => p (value f i)) := by
  have a := Summable.comp_injective s (coeff h)
  let c : ℝ := (f.constant:ℝ)+f.slope+1
  apply Summable.of_nonneg_of_le (nn _) _ (a.mul_left c)
  intro i
  change term _ i ≤ c * term p (value f i)
  by_cases b : p (value f i)
  · rw [yes (p:=fun j => p (value f j)) b,yes b]
    have q : (value f i:ℝ)+1 ≤ c*((i:ℝ)+1) := by
      unfold value c
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) f.constant) (Nat.cast_nonneg (α:=ℝ) i)]
    rw [←mul_div_assoc,mul_one]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    simpa using q
  rw [no (p:=fun j => p (value f j)) b,no b,mul_zero]

theorem Thin.push (s : Thin p) (h : 0<f.slope) : Thin (Image f p) := by
  have a:=coeff h
  have supp (x : ℕ) (e : x∉Set.range (value f)) : term (Image f p) x=0 := by
    apply no
    rintro ⟨n,rfl,_⟩
    exact e ⟨n,rfl⟩
  apply (a.summable_iff supp).mp
  apply Summable.of_nonneg_of_le (fun i => nn _ _) _ s
  intro i
  by_cases b : Image f p (value f i)
  · rw [yes b]
    obtain ⟨j,e,d⟩:=b
    have q := a e
    subst j
    rw [yes d]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact add_le_add_left (by exact_mod_cast (grows h i)) _
  rw [no b]
  exact nn ..

theorem thin_iff : Thin p ↔ Summable (reciprocal p) := by
  constructor
  · intro s
    apply Summable.of_nonneg_of_le (positive p) _ (Summable.mul_left (2:ℝ) s)
    intro i
    change reciprocal p i ≤ 2 * term p i
    by_cases h : p i
    · rw [yes h]
      simp only [reciprocal,mark,h,ite_true,Nat.cast_one]
      by_cases z : i=0
      · subst i
        norm_num
      have u : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
      rw [←mul_div_assoc,mul_one]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      linarith
    simp [reciprocal,mark,term,h]
  intro s
  unfold Thin
  rw [←summable_nat_add_iff 1]
  apply Summable.of_nonneg_of_le (fun i => nn _ _) _
    ((summable_nat_add_iff 1).mpr s)
  intro i
  unfold term reciprocal
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

#print axioms Thin.mono
#print axioms Thin.union
#print axioms Thin.zero
#print axioms Thin.pull
#print axioms Thin.push
#print axioms thin_iff
end
end CollatzConjecture.PowerHarmonic
